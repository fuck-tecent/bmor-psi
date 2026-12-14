import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part006
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007

/- Dec12MixedSieveWindow.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Sieve.Mixed

abbrev Classes := (p : ℕ) → Finset (ZMod p)

def hit (T : Finset ℕ) (F : Classes) (d : ℕ) : Prop :=
  ∀ p ∈ T, (d : ZMod p) ∈ F p

def admissible (P : Finset ℕ) (F : Classes) (d : ℕ) : Prop :=
  ∀ p ∈ P, (d : ZMod p) ∉ F p

def badSet (P : Finset ℕ) (F : Classes) (d : ℕ) :=
  P.filter fun p => (d : ZMod p) ∈ F p

private theorem intersection_eq_hit (D P T : Finset ℕ) (ht : T ⊆ P) (F : Classes) :
    Bonferroni.intersectionCount D (badSet P F) T = ((D.filter (hit T F)).card : ℝ) := by
  unfold Bonferroni.intersectionCount
  congr 2
  apply filter_congr
  intro d _
  exact ⟨fun h p hp => (mem_filter.mp (h hp)).2, fun h p hp => mem_filter.mpr ⟨ht hp,h p hp⟩⟩

private theorem count_good_eq (D P : Finset ℕ) (F : Classes) :
    Bonferroni.goodCount D P (badSet P F) = ((D.filter (admissible P F)).card : ℝ) := by
  unfold Bonferroni.goodCount
  congr 2
  apply filter_congr
  intro d _
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  exact ⟨fun h p hp hu => h p (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hp,hu⟩⟩), fun h p hp =>
    h p (mem_inter.mp hp).1 (mem_filter.mp (mem_inter.mp hp).2).2⟩

private theorem hit_periodic (T : Finset ℕ) (F : Classes) :
    Function.Periodic (hit T F) (∏ p ∈ T, p) := by
  intro d
  have h (p : ℕ) (hp : p ∈ T) : ((d+∏ r ∈ T,r : ℕ) : ZMod p) = (d : ZMod p) := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem (fun r : ℕ => r) hp), add_zero]
  apply propext
  constructor
  · intro e p hp
    simpa only [h p hp] using e p hp
  · intro e p hp
    simpa only [h p hp] using e p hp

private theorem hit_period_count (T : Finset ℕ) (hm : ∀ p ∈ T, p.Prime) (F : Classes) :
    Nat.count (hit T F) (∏ p ∈ T,p) = ∏ p ∈ T, (F p).card := by
  rw [Nat.count_eq_card_filter_range]
  have cop : (T : Set ℕ).Pairwise Nat.Coprime :=
    fun p hp q hq hpq => (Nat.coprime_primes (hm p hp) (hm q hq)).mpr hpq
  convert HalfGapWheelCRT.count_prescribed T F (fun p hp => (hm p hp).pos) cop using 2
  · ext d
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩

private theorem reference_intersection (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (ht : T ⊆ P) (F : Classes) :
    Bonferroni.intersectionCount (range (∏ p ∈ P, p)) (badSet P F) T =
      (∏ p ∈ P, (p : ℝ)) * ∏ p ∈ T, (((F p).card : ℝ) / p) := by
  rw [intersection_eq_hit _ _ _ ht]
  have htpos : 0 < ∏ p ∈ T, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (hP p (ht hp)).pos
  have hd : (∏ p ∈ T,p) ∣ (∏ p ∈ P,p) := prod_dvd_prod_of_subset T P id ht
  obtain ⟨k,hk⟩ := hd
  have hc := period_count (hit T F) (hit_periodic T F) 0 k
  simp only [zero_add, Nat.Ico_zero_eq_range, hit_period_count T (fun p hp => hP p (ht hp))] at hc
  have hmul : (∏ p ∈ P, (p : ℝ)) = (∏ p ∈ T, (p : ℝ)) * k := by
    simpa only [Nat.cast_prod, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ℝ)) hk
  rw [hk, Nat.mul_comm _ k, hc, Nat.cast_mul, Nat.cast_prod, hmul, prod_div_distrib]
  field_simp

private theorem window_intersection (P T : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (ht : T ⊆ P) (F : Classes) (hF : ∀ p ∈ P, (F p).card ≤ 3) (H : ℕ) :
    |Bonferroni.intersectionCount (Ioc H (H+H)) (badSet P F) T -
      H * ∏ p ∈ T, (((F p).card : ℝ) / p)| ≤ (3:ℝ)^T.card := by
  rw [intersection_eq_hit _ _ _ ht]
  have hT (p : ℕ) (h : p ∈ T) := hp p (ht h)
  have hpos : 0 < ∏ p ∈ T,p := prod_pos (fun p h => (hT p h).pos)
  have bound := periodic_window (hit T F) hpos (hit_periodic T F) H H
  rw [hit_period_count T hT, Nat.cast_prod, Nat.cast_prod] at bound
  rw [prod_div_distrib, ← mul_div_assoc]
  apply bound.trans
  calc
    _ ≤ ∏ _p ∈ T, (3:ℝ) := prod_le_prod₀ (fun _ _ => by positivity)
      (fun p h => by exact_mod_cast hF p (ht h))
    _ = _ := by simp

private theorem layers_eq (P : Finset ℕ) (f : Finset ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), Bonferroni.layer P f j =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), f T := by
  unfold Bonferroni.layer
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp

theorem window {z : ℕ} (hz : 5 ≤ z) (F : Classes)
    (hF : ∀ p ∈ primes z, (F p).card ≤ 3) (H k : ℕ) :
    |(((Ioc H (2*H)).filter (admissible (primes z) F)).card : ℝ) -
       (H : ℝ)/wheelModulus z * (Nat.count (admissible (primes z) F) (wheelModulus z) : ℝ)| ≤
      2 * (H : ℝ) * ((z : ℝ)+1)^6 / (2:ℝ)^k + (z : ℝ)^k * Real.exp 3 := by
  let P := primes z
  let W := wheelModulus z
  let θ : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (((F p).card : ℝ) / p)
  let e : Finset ℕ → ℝ := fun T => (3 : ℝ)^T.card
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hPI : P ⊆ Icc 1 z := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hW : 0 < W := prod_pos (fun p hp => (hP p hp).pos)
  have hcast : (W : ℝ) = ∏ p ∈ P, (p : ℝ) := by simp [W,wheelModulus,P]
  have he := Bonferroni.compare_window_period (Ioc H (H+H)) (range W) P
    (badSet P F) (badSet P F) k θ e (H := H) (W := (W : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast hW)
    (fun T ht _ => by rw [hcast]; exact reference_intersection P T hP ht F)
    (fun T ht _ => window_intersection P T hP ht F hF H)
  rw [count_good_eq, count_good_eq, ← Nat.count_eq_card_filter_range, layers_eq] at he
  have hk : Bonferroni.layer P θ k ≤ ((z : ℝ)+1)^6 / (2:ℝ)^k := by
    refine (sum_le_sum_of_subset_of_nonneg (t := P.powerset.filter (fun T => k ≤ T.card)) ?_ ?_).trans
      (tail_layers z k P (fun p => ((F p).card : ℝ)/p) hPI ?_)
    · intro T ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp ht).1, (mem_powersetCard.mp ht).2.ge⟩
    · intro _ _ _
      exact prod_nonneg fun _ _ => by positivity
    · intro p hp
      exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hF p hp) (by positivity)⟩
  rw [two_mul H, mul_div_assoc (2 * (H:ℝ))]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) (short_layers z k (by omega) P hPI))

end PrimeHalfGap.Wheel.Sieve.Mixed
end

/- Dec12MixedSieveDensity.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Sieve

noncomputable def mixedModel (w z m : ℕ) : ℝ :=
  localModel w m * ∏ p ∈ (Ioc w z).filter Nat.Prime,
    (1 - (if p ∣ m then 1 else 2 : ℝ) / (p:ℝ)) / (1 - 1 / (p:ℝ)) ^ 2

namespace Mixed

def forbidden (w m p : ℕ) : Finset (ZMod p) :=
  if p ≤ w then residues m p else {(m : ZMod p), -(m : ZMod p)}

theorem card_bound (w m p : ℕ) : (forbidden w m p).card ≤ 3 := by
  unfold forbidden
  split
  · exact nu_le_three _ _
  · exact le_trans card_le_two (by decide)

private theorem card_small {w p m : ℕ} (hp : p.Prime) (hle : p ≤ w) (hm : 6 ∣ m) :
    (forbidden w m p).card = if p ∣ m then 1 else 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [forbidden, ite_eq_left hle, residues_eq_forbidden]
  by_cases h : p ∣ m
  · rw [HalfGapEuler.forbidden_count_of_dvd h, ite_eq_left h]
  exact HalfGapEuler.forbidden_count p m (lt_of_not_ge (fun hle => h (small_prime_dvd hp hle hm)))

private theorem card_large {w p m : ℕ} (hp : p.Prime) (hle : w < p) (hw : 5 ≤ w) :
    (forbidden w m p).card = if p ∣ m then 1 else 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [forbidden, ite_eq_right (not_le.mpr hle)]
  by_cases h : p ∣ m
  · simp [h, (ZMod.natCast_eq_zero_iff _ _).2 h]
  have hm : (m : ZMod p) ≠ 0 := fun h0 => h ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have ht : (2 : ZMod p) ≠ 0 := by
    have : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun hh => this ((ZMod.natCast_eq_zero_iff 2 p).1 hh)
  have hdiff : (m : ZMod p) ≠ -(m : ZMod p) := by
    intro he
    have hz : (2 : ZMod p) * m = 0 := by linear_combination he
    exact hm ((mul_eq_zero.mp hz).resolve_left ht)
  simp [h,hdiff]

private theorem period (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (F : Classes) :
    Nat.count (admissible P F) (∏ p ∈ P,p) = ∏ p ∈ P, (p - (F p).card) := by
  let C : Classes := fun p => if hp : p=0 then ∅ else
    let _ : NeZero p := ⟨hp⟩
    (F p)ᶜ
  have hcop : (P : Set ℕ).Pairwise Nat.Coprime := fun p hp q hq hpq =>
    (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  rw [Nat.count_eq_card_filter_range]
  calc
    _ = ((range (∏ p ∈ P,p)).filter (fun d => ∀ p ∈ P, (d : ZMod p) ∈ C p)).card := by
      apply congrArg Finset.card
      apply filter_congr
      intro d _
      apply forall₂_congr
      intro p hp
      let _ : NeZero p := ⟨(hP p hp).ne_zero⟩
      simp only [C, dite_eq_right (hP p hp).ne_zero, mem_compl]
    _ = ∏ p ∈ P,(C p).card := HalfGapWheelCRT.count_prescribed _ _ (fun p hp => (hP p hp).pos) hcop
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      let _ : NeZero p := ⟨(hP p hp).ne_zero⟩
      simp only [C,dite_eq_right (hP p hp).ne_zero,card_compl,ZMod.card]

private theorem pair_normalization (p m : ℕ) (hp : 5 ≤ p) :
    ((1 - 1 / (p : ℝ))⁻¹)^2 * ((p - (if p ∣ m then 1 else 2) : ℕ) : ℝ) / p =
      (1 - (if p ∣ m then 1 else 2 : ℝ) / (p:ℝ)) / (1 - 1 / (p:ℝ)) ^ 2 := by
  have hpR : (5 : ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have hd : 1 - 1 / (p:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_iff₀ hpos).mpr (by linarith)))
  by_cases h : p ∣ m
  · simp only [ite_eq_left h, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp
  · simp only [ite_eq_right h, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    field_simp

set_option maxHeartbeats 500000 in
theorem density {w z m : ℕ} (hw : 5 ≤ w) (hwz : w ≤ z) (hm : 6 ∣ m) :
    normalizer w * normalizer z ^ 2 *
       (Nat.count (admissible (primes z) (forbidden w m)) (wheelModulus z) : ℝ) /
          wheelModulus z = mixedModel w z m := by
  let T := (Ioc w z).filter Nat.Prime
  let F := forbidden w m
  have hsplit : primes z = primes w ∪ T := by
    ext p
    simp only [primes,T,mem_union,mem_filter,mem_Icc,mem_Ioc]
    grind
  have hd : Disjoint (primes w) T := by
    apply disjoint_left.mpr
    intro p ha hb
    exact not_lt.mpr (mem_Icc.mp (mem_filter.mp ha).1).2 (mem_Ioc.mp (mem_filter.mp hb).1).1
  have hsmall : (∏ p ∈ primes w,(p - (F p).card)) =
      ∏ p ∈ primes w,(p - (if p ∣ m then 1 else 3)) :=
    prod_congr rfl (fun p hp => congrArg (p - ·)
      (card_small (mem_filter.mp hp).2 (mem_Icc.mp (mem_filter.mp hp).1).2 hm))
  have hlarge : (∏ p ∈ T,(p - (F p).card)) = ∏ p ∈ T,(p - (if p ∣ m then 1 else 2)) :=
    prod_congr rfl (fun p hp => congrArg (p - ·)
      (card_large (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).1 hw))
  let c := ∏ p ∈ T,(1-1/(p:ℝ))⁻¹
  have hnorm : normalizer z = normalizer w * c := by
    unfold normalizer
    rw [hsplit,prod_union hd]
  have htail : c^2 * ((∏ p ∈ T,(p - (if p ∣ m then 1 else 2)) : ℕ) : ℝ) / (∏ p ∈ T,p : ℕ) =
      ∏ p ∈ T,(1 - (if p ∣ m then 1 else 2 : ℝ) / (p:ℝ)) / (1 - 1 / (p:ℝ)) ^ 2 := by
    simp only [Nat.cast_prod,c]
    rw [← prod_pow, ← prod_mul_distrib, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    exact pair_normalization p m (by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
  have hbase : (normalizer w)^3 * ((∏ p ∈ primes w,(p - (if p ∣ m then 1 else 3)) : ℕ) : ℝ) /
      (∏ p ∈ primes w,p : ℕ) = localModel w m := normalized_count hw hm
  rw [wheelModulus,period (primes z) (fun _ hp => (mem_filter.mp hp).2) F,hnorm,hsplit,prod_union hd,prod_union hd,
    hsmall,hlarge,Nat.cast_mul,Nat.cast_mul,mixedModel,← hbase,← htail]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Mixed
end PrimeHalfGap.Wheel.Sieve
end

/- Dec12MixedSieve.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Sieve
namespace Mixed

private theorem not_forbidden {d m : ℕ} (hdm : d ≤ m) (w p : ℕ) :
    (d : ZMod p) ∉ forbidden w m p ↔
      (p ≤ w → ¬p ∣ d) ∧ (¬p ∣ m-d) ∧ (¬p ∣ m+d) := by
  have h₁ : (d : ZMod p) = m ↔ p ∣ m-d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hdm, sub_eq_zero, eq_comm]
  have h₂ : (d : ZMod p) = -(m : ZMod p) ↔ p ∣ m+d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]
  by_cases hp : p ≤ w <;> simp [forbidden, residues, hp, h₁, h₂, ZMod.natCast_eq_zero_iff, not_or]

private theorem weights_iff {w z m d : ℕ} (hwz : w ≤ z) (hdm : d ≤ m) :
    admissible (primes z) (forbidden w m) d ↔
      (∀ p ∈ primes w, ¬ p ∣ d) ∧ (∀ p ∈ primes z, ¬ p ∣ m - d) ∧ (∀ p ∈ primes z, ¬ p ∣ m + d) := by
  constructor
  · intro h
    refine ⟨?_, fun p hp => ((not_forbidden hdm w p).mp (h p hp)).2.1,
      fun p hp => ((not_forbidden hdm w p).mp (h p hp)).2.2⟩
    intro p hp
    have ha := mem_Icc.mp (mem_filter.mp hp).1
    have hpz : p ∈ primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.1,ha.2.trans hwz⟩,(mem_filter.mp hp).2⟩
    exact ((not_forbidden hdm w p).mp (h p hpz)).1 ha.2
  · rintro ⟨a,b,c⟩ p hp
    apply (not_forbidden hdm w p).mpr
    refine ⟨fun h => a p ?_, b p hp, c p hp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,h⟩,(mem_filter.mp hp).2⟩

theorem weighted {w z m H : ℕ} (hwz : w ≤ z) (hH : 2*H ≤ m) :
    triple (weight w) (weight z) (weight z) H m = normalizer w * normalizer z ^ 2 *
      (((Ioc H (2*H)).filter (admissible (primes z) (forbidden w m))).card : ℝ) := by
  unfold triple
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm := (mem_Ioc.mp hd).2.trans hH
  have h := weights_iff hwz hdm
  simp only [weight]
  by_cases h₀ : ∀ p ∈ primes w, ¬p ∣ d
  · by_cases h₁ : ∀ p ∈ primes z, ¬p ∣ m-d
    · by_cases h₂ : ∀ p ∈ primes z, ¬p ∣ m+d
      · rw [ite_eq_left (h.mpr ⟨h₀,h₁,h₂⟩), ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂]
        ring
      · simp [mt (fun e => (h.mp e).2.2) h₂, h₂]
    · simp [mt (fun e => (h.mp e).2.1) h₁, h₁]
  · simp [mt (fun e => (h.mp e).1) h₀, h₀]

end Mixed

theorem mixed_count_error {w z m H : ℕ} (hw : 5 ≤ w) (hwz : w ≤ z) (hm : 6 ∣ m)
    (hH : 2*H ≤ m) (k : ℕ) :
    |triple (weight w) (weight z) (weight z) H m - (H : ℝ)*mixedModel w z m| ≤
      normalizer w * normalizer z ^ 2 * (2 * (H : ℝ) * ((z : ℝ)+1)^6 / (2:ℝ)^k +
        (z : ℝ)^k * Real.exp 3) := by
  have h₀ := (normalizer_bounds (z:=w) (by omega)).1
  have hnn : 0 ≤ normalizer w * normalizer z ^ 2 := by positivity
  have he := Mixed.window (hw.trans hwz) (Mixed.forbidden w m) (fun p _ => Mixed.card_bound w m p) H k
  rw [Mixed.weighted hwz hH, ← Mixed.density hw hwz hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hnn)
  rw [← abs_of_nonneg hnn, ← abs_mul, abs_of_nonneg hnn]
  apply le_of_eq
  congr 1
  ring

end PrimeHalfGap.Wheel.Sieve
end
