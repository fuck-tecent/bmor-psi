import Conjectures.Goldbach.Ogp12ErdosDistinct.EkPowers
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkBerryEsseen

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Finset Filter
noncomputable section

def eligible (f : ℕ → ℕ) := ∀ n : ℕ, n.primeFactors.card ≤ f n ∧ f n ≤ n.primeFactorsList.length
def threshold (X : ℕ) (t : ℝ) := level X + t * √(level X)
def totalError (X : ℕ) := (3*cap*(4*slow X)+cap+9)/√(level X) + 4/level X
def empirical (h : ℤ) (X : ℕ) (f : ℕ → ℕ) (t : ℝ) :=
  (((sample h X).filter fun p => (f (shift h p):ℝ) ≤ threshold X t).card : ℝ) / (sample h X).card

variable {X c : ℕ} {h : ℤ} {D B : ℝ} {f : ℕ → ℕ}

lemma sample_range (hr : Regime X h) {p : ℕ} (hp : p ∈ sample h X) :
    0 < shift h p ∧ (shift h p : ℝ) ≤ (X:ℝ)^2 := by
  classical
  obtain ⟨hx,_,hn,_⟩ := mem_filter.mp hp
  have ht := (mem_Icc.mp hx).2
  have hl := (mem_Icc.mp hx).1
  unfold shift
  have hs := hr.shift_le
  have he : ((p:ℤ)+h).toNat ≤ X+X := by omega
  exact ⟨by omega,by exact_mod_cast (show ((p:ℤ)+h).toNat ≤ X^2 by nlinarith)⟩

lemma score_le {m : ℕ} (hm : 0 < m) (h : ℤ) (X : ℕ) : score (mainPrimes h X) m ≤ m.primeFactors.card := by
  apply card_le_card
  intro p hp
  obtain ⟨hq,hd⟩ := mem_filter.mp hp
  have hpr := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
  exact Nat.mem_primeFactors.mpr ⟨hpr,hd,hm.ne'⟩

lemma below_bound (b : ℝ) (m : ℕ) : 0 ≤ below b m ∧ below b m ≤ 1 := by
  unfold below; split <;> simp

lemma point_compare (hr : Regime X h) (hf : eligible f) {m : ℕ} (hm : 0 < m)
    (hmx : (m:ℝ) ≤ (X:ℝ)^2) (b : ℝ) :
    below b (f m) ≤ below b (score (mainPrimes h X) m) ∧
    below (b-margin h X) (score (mainPrimes h X) m) ≤ below b (f m) + frequent h X m + repeated X m := by
  have hrp : 0 ≤ repeated X m := sum_nonneg fun _ _ => by split <;> norm_num
  have hb := (below_bound b (f m)).1
  have hu := (below_bound (b-margin h X) (score (mainPrimes h X) m)).2
  constructor
  · have hle : (score (mainPrimes h X) m:ℝ) ≤ f m := Nat.cast_le.mpr ((score_le hm h X).trans (hf m).1)
    exact cut_mono b hle
  by_cases ha : depth (slow X) ≤ (present (midPrimes h X) m).card
  · rw [frequent,ite_eq_left ha]; linarith
  rw [frequent,ite_eq_right ha,add_zero]
  by_cases hd : ∀ d ∈ squares X, ¬ d^2 ∣ m
  · have he := (Nat.cast_le.mpr (hf m).2).trans (score_bounds hr hm hmx (not_le.mp ha) hd)
    refine le_trans ?_ (le_add_of_nonneg_right hrp)
    unfold below; split_ifs <;> linarith
  push Not at hd
  obtain ⟨d,hd,hdiv⟩ := hd
  have he : 1 ≤ repeated X m := by
    have ht := single_le_sum (f := fun d : ℕ => if d^2 ∣ m then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hd
    rwa [ite_eq_left hdiv] at ht
  linarith

lemma mass_sandwich (hr : Regime X h) (hd : 0 < D) (hf : eligible f) (b : ℝ) :
    mass h X D (fun m => below b (f m)) ≤ mass h X D (fun m => below b (score (mainPrimes h X) m)) ∧
    mass h X D (fun m => below (b-margin h X) (score (mainPrimes h X) m)) ≤
      mass h X D (fun m => below b (f m)) + mass h X D (frequent h X) + mass h X D (repeated X) := by
  rw [← mass_add,← mass_add]
  have he (p : ℕ) (hp : p ∈ sample h X) := point_compare hr hf (sample_range hr hp).1 (sample_range hr hp).2 b
  exact ⟨mass_mono hd fun p hp => (he p hp).1, mass_mono hd fun p hp => (he p hp).2⟩

lemma sample_ratio (hr : Regime X h) (he : errorSum h X D c ≤ exp (-200*level X)) :
    |(sample h X).card / D - 1| ≤ 1 / level X := by
  have hq : 1 ∈ mods X := mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hr.big.le (show (0:ℝ) ≤ 1/10 by norm_num))⟩
  have ht := (single_le_sum (f := fun q => |observed h X D q - law c q|)
    (fun _ _ => abs_nonneg _) hq).trans (risk hr he)
  simpa [observed,law_one] using ht

lemma normalize (hr : Regime X h) (he : errorSum h X D c ≤ exp (-200*level X)) (f : ℕ → ℕ) (t : ℝ) :
    |empirical h X f t - mass h X D (fun m => below (threshold X t) (f m))| ≤ 1 / level X := by
  let T := (sample h X).filter fun p => (f (shift h p) : ℝ) ≤ threshold X t
  have hm : mass h X D (fun m => below (threshold X t) (f m)) = T.card / D := by
    rw [mass,← mul_sum]
    unfold below
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,mul_comm]
  have hr' := sample_ratio hr he
  have hsn : 0 < ((sample h X).card : ℝ) := by
    have hl : 1 < level X := by linarith [hr.size,hr.one]
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz,zero_div,zero_sub,abs_neg,abs_one] at hr'
    exact not_le.mpr ((div_lt_one (by linarith : 0 < level X)).mpr hl) hr'
  have hv : (T.card:ℝ)/(sample h X).card ≤ 1 :=
    (div_le_one hsn).mpr (Nat.cast_le.mpr (card_filter_le ..))
  rw [hm]
  change |(T.card:ℝ)/(sample h X).card - T.card/D| ≤ _
  rw [abs_sub_comm,show (T.card:ℝ)/D - T.card/(sample h X).card =
    (T.card:ℝ)/(sample h X).card * ((sample h X).card/D-1) by
      rw [mul_sub,mul_one,← mul_div_assoc,div_mul_cancel₀ _ hsn.ne'],abs_mul,
    abs_of_nonneg (show 0 ≤ (T.card:ℝ)/(sample h X).card by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hr'

lemma small_normal (hr : Regime X h) (hd : 0 < D) (he : errorSum h X D c ≤ exp (-200*level X))
    (hw : good (mainPrimes h X) (law c))
    (ha : |mu (mainPrimes h X) (law c) - level X| ≤ 4 * slow X)
    (hv : squareSum (mainPrimes h X) (law c) ≤ 4 * slow X)
    (hm : mu (mainPrimes h X) (law c) ≤ 4 * level X) (t : ℝ) :
    |mass h X D (fun m => below (threshold X t) (score (mainPrimes h X) m)) - cdf t| ≤ totalError X := by
  have h₁ : slow X ≤ level X := by linarith [hr.one,hr.size]
  have hl := zero_le_one.trans hr.large
  have hs : 1 ≤ √(level X) := by linarith [hr.small,hr.one]
  have hp (p : ℕ) (hq : p ∈ mainPrimes h X) : p.Prime ∧ (p:ℝ) ≤ cutoff X (level X) := by
    have hh := (mem_band (by unfold cutoff; positivity)).mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hf (n : ℕ) : |below (threshold X t) n| ≤ 1 := by
    rw [abs_of_nonneg (below_bound _ _).1]; exact (below_bound _ _).2
  have hsieve := sieve_transfer hr hd he h₁ le_rfl hp hw hm hf
  have hg := bernoulli_normal hw hs (by rwa [sq_sqrt hl]) hv hr.small t
  rw [sq_sqrt hl] at hg
  unfold totalError; rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hsieve hg)

lemma combine (hr : Regime X h) (hf : eligible f) (hd : 0 < D)
    (he : errorSum h X D c ≤ exp (-200*level X))
    (hm : mass h X D (frequent h X) ≤ 5/level X)
    (hs : mass h X D (repeated X) ≤ (B+1)/level X) (hb : 0 ≤ B)
    (ha : ∀ t, |mass h X D (fun m => below (threshold X t) (score (mainPrimes h X) m)) - cdf t| ≤ totalError X)
    (t : ℝ) : |empirical h X f t - cdf t| ≤
      totalError X + margin h X / √(level X) + (B+7)/level X := by
  let s := √(level X)
  have hv : 0 < s := by unfold s; linarith [hr.small,hr.one]
  have hn : 0 ≤ margin h X := by unfold margin; linarith [hr.one,Nat.cast_nonneg (α:=ℝ) (base h)]
  have hl := zero_lt_one.trans_le hr.large
  have hδ := div_nonneg hn hv.le
  have ht := cdf_shift (sub_le_self t hδ)
  have ha' := ha (t-margin h X/s)
  have hshift : threshold X (t-margin h X/s) = threshold X t - margin h X := by
    change level X + (t-margin h X/s)*s = level X + t*s - margin h X
    rw [sub_mul,div_mul_cancel₀ _ hv.ne']; ring
  rw [hshift,abs_le] at ha'
  have hm' := mass_sandwich hr hd hf (threshold X t)
  have hg := abs_le.mp (ha t)
  have hnorm := abs_le.mp (normalize hr he f t)
  have hp : 0 ≤ (B+1)/level X := by positivity
  have hsum : (B+7)/level X = (B+1)/level X + 5/level X + 1/level X := by ring
  rw [abs_le,hsum]
  change 0 ≤ margin h X / √(level X) at hδ
  unfold s at ht ha'
  constructor <;> linarith [show 0 ≤ 5/level X by positivity]

def finalConstant (h : ℤ) (B : ℝ) := B + (base h:ℝ) + 13*cap + 4230

lemma finish_rate (hr : Regime X h) (hb : 0 ≤ B) :
    totalError X + margin h X / √(level X) + (B+7)/level X ≤
      finalConstant h B * (1+slow X)/√(level X) := by
  have hs := sqrt_pos.mpr (zero_lt_one.trans_le hr.large)
  have hv := Real.sqrt_le_self_iff.mpr (Or.inr hr.large)
  have he : 4/level X ≤ 4/√(level X) := div_le_div_of_nonneg_left (by norm_num) hs hv
  have he' : (B+7)/level X ≤ (B+7)/√(level X) := div_le_div_of_nonneg_left (by positivity) hs hv
  unfold totalError
  refine (add_le_add (add_le_add_left (add_le_add_right he _) _) he').trans ?_
  rw [← add_div,← add_div,← add_div,div_le_div_iff_of_pos_right hs]
  unfold finalConstant margin
  have hpos := zero_le_one.trans hr.one
  nlinarith [mul_nonneg hb hpos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (base h)) hpos,
    mul_nonneg cap_pos.le hpos,cap_pos]

theorem normal_sample (hfi : FiPrimesBound) (hf : eligible f) (h : ℤ) (hh : h ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |empirical h X f t - cdf t| ≤ C*(1+slow X)/√(level X) := by
  obtain ⟨B,hb,hmain⟩ := square_main
  refine ⟨finalConstant h B, by unfold finalConstant; have := cap_pos; positivity, ?_⟩
  filter_upwards [regime h,distribution hfi h,windows h hh] with X hr hd hw t
  obtain ⟨c,D,hd,hc,he⟩ := hd
  obtain ⟨hw₁,hw₂,ha,hv,hm,hn⟩ := hw c hc
  have hs := square_mass hr he (hmain h X c hr)
  have ht := frequent_mass hr hd he hw₂ hn
  have hg := small_normal hr hd he hw₁ ha hv hm
  exact (combine hr hf hd he ht hs hb hg t).trans (finish_rate hr hb)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
