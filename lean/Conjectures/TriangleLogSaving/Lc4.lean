import Mathlib

/-!
We place one representative for every prime index in the first 8/25 of the interval.
For a fixed modulus, the available representatives in each reduced residue class come
from primes and products of a prime from (X^(1/48), X^(1/4)] with a larger prime.
Here X is the left endpoint 2H. The reciprocal sum of the small factors exceeds
2.3, so even a lower bound of 0.31 for the prime interval coefficient gives more
than 1.01 after summing over all factors and including primes themselves.
The modulus can grow sufficiently slowly to preserve every fixed modulus in turn.
Only eight shifts have to be estimated separately.
-/

/- Index sets and prime intervals -/
noncomputable section
namespace PatchLC
open Filter Finset Real
open scoped Topology

def value (H x : ℕ) : ℕ := 2*H + 2*x + 1

def primes (H : ℕ) := (range H).filter fun x => (value H x).Prime

def eligible (H : ℕ) : Finset ℕ :=
  ((range H).filter fun x => ((4*H : ℕ) : ℝ)^(1/50:ℝ) < ((value H x).minFac : ℝ)) \
    (((range H).filter fun x => 4*H < (value H x).minFac^4) \ primes H)

def front (H : ℕ) := (eligible H).filter fun x => 25*x < 8*H

def localize (H q b : ℕ) (s : Finset ℕ) :=
  s.filter fun x => value H x ≡ b [MOD q]

def sample (X c : ℝ) (q b : ℕ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊c*X⌋₊).filter fun p => p.Prime ∧ p ≡ b [MOD q]

def small (X : ℝ) : Finset ℕ :=
  (Ioc ⌊X^(1/48:ℝ)⌋₊ ⌊X^(1/4:ℝ)⌋₊).filter Nat.Prime

lemma mem_sample {r q b : ℕ} {X c : ℝ} (hx : 0 ≤ X) (hc : 0 ≤ c) :
    r ∈ sample X c q b ↔ X < r ∧ (r:ℝ) ≤ c*X ∧ r.Prime ∧ r ≡ b [MOD q] := by
  simp only [sample, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (mul_nonneg hc hx),
    and_assoc]

lemma mem_small {r : ℕ} {X : ℝ} (hx : 0 ≤ X) : r ∈ small X ↔
    X^(1/48:ℝ) < r ∧ (r:ℝ) ≤ X^(1/4:ℝ) ∧ r.Prime := by
  simp only [small, mem_filter, mem_Ioc, Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _), and_assoc]

end PatchLC
end

/- Prime number theorem on scaled intervals in fixed residue classes -/
noncomputable section
namespace PatchLC
open Filter Finset Real
open scoped Topology

def upto (X : ℝ) (q b : ℕ) :=
  (Ioc 0 ⌊X⌋₊).filter fun p => p.Prime ∧ p ≡ b [MOD q]

lemma split_count {X c : ℝ} (hx : 0 ≤ X) (hc : 1 ≤ c) (q b : ℕ) :
    (upto (c*X) q b).card = (upto X q b).card + (sample X c q b).card := by
  have hd : Disjoint (upto X q b) (sample X c q b) := by
    simp only [upto, sample, disjoint_left, mem_filter, mem_Ioc]
    grind
  have he : upto (c*X) q b = upto X q b ∪ sample X c q b := by
    unfold upto sample
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _)
      (Nat.floor_le_floor (le_mul_of_one_le_left hx hc))]
  rw [he, card_union_of_disjoint hd]

lemma upto_lim {q b : ℕ} [NeZero q] (hb : b.Coprime q) :
    Tendsto (fun X => (↑(upto X q b).card : ℝ)*log X/X) atTop (𝓝 ((q.totient : ℝ)⁻¹)) :=
  Nat.tendsto_card_prime_modEq_mul_log_div_atTop hb

lemma sample_lim {q b : ℕ} [NeZero q] (hb : b.Coprime q) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun X => (↑(sample X c q b).card : ℝ)*log X/X) atTop
      (𝓝 ((c-1)/(q.totient:ℝ))) := by
  have hc' : 0 < c := by linarith
  have h : Tendsto (fun X : ℝ => c*X) atTop atTop :=
    tendsto_id.const_mul_atTop hc'
  have t : Tendsto (fun X : ℝ => 1-log c/log (c*X)) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp h))
  have w := (((upto_lim hb).comp h).mul t).const_mul c
  have y := w.sub (upto_lim hb)
  rw [show c * ((q.totient : ℝ)⁻¹ * (1-0)) - (q.totient : ℝ)⁻¹ =
    (c-1)/(q.totient:ℝ) by ring] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hp : 0 < X := by linarith
  have hl : log (c*X) ≠ 0 := (log_pos (one_lt_mul_of_lt_of_le hc hx.le)).ne'
  simp only [Function.comp_apply, split_count hp.le hc.le, Nat.cast_add]
  have hl' := log_mul hc'.ne' hp.ne'
  field_simp
  rw [hl']
  ring

lemma small_sample {q : ℕ} [NeZero q] :
    ∀ᶠ X : ℝ in atTop, ∀ b ∈ range q, Nat.Coprime b q →
      31/100 * X ≤ (↑(sample X (33/25) q b).card : ℝ)*q.totient*log X := by
  rw [eventually_all_finset]
  intro b _
  by_cases h : b.Coprime q
  · have hq : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hlt : 31/100/(q.totient:ℝ) < (33/25-1)/(q.totient:ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hq
    filter_upwards [eventually_gt_atTop (0:ℝ), (sample_lim (c:=33/25) h (by norm_num)).eventually
      (lt_mem_nhds hlt)] with X hx hX _
    change (31:ℝ)/100/q.totient < _ at hX
    rw [div_lt_div_iff₀ hq hx] at hX
    linarith
  · exact Eventually.of_forall fun _ hh => (h hh).elim

lemma full_sample {q b : ℕ} [NeZero q] (hb : b.Coprime q) :
    ∀ᶠ X : ℝ in atTop, (↑(sample X 2 q b).card : ℝ)*q.totient*log X ≤ 101/100 * X := by
  have hq : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hlt : (2-1)/(q.totient:ℝ) < 101/100/(q.totient:ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hq
  filter_upwards [eventually_gt_atTop (0:ℝ), (sample_lim (c:=2) hb (by norm_num)).eventually
    (gt_mem_nhds hlt)] with X hx hX
  change _ < (101:ℝ)/100/q.totient at hX
  rw [div_lt_div_iff₀ hx hq] at hX
  linarith

end PatchLC
end

/- A lower bound for the reciprocal sum by Abel summation -/
noncomputable section
namespace PatchLC
open Filter Finset Real MeasureTheory
open scoped Topology

def count (x : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then 1 else 0

lemma count_nat (x : ℝ) : count x = (↑(upto x 1 0).card:ℝ) := by
  have h : Icc 0 ⌊x⌋₊ = insert 0 (Ioc 0 ⌊x⌋₊) := by
    ext; simp
  rw [count, h, sum_insert (by simp)]
  simp [upto, sum_boole, Nat.modEq_one, Nat.not_prime_zero]

lemma count_range : ∀ᶠ t : ℝ in atTop, 1 < t ∧
    98/100 * t ≤ count t * log t ∧ count t ≤ t/20 := by
  have h : Tendsto (fun t => count t * log t / t) atTop (𝓝 1) := by
    simpa only [count_nat, Nat.totient_one, Nat.cast_one, inv_one] using
      upto_lim (q:=1) (b:=0) (by simp)
  filter_upwards [h.eventually (lt_mem_nhds (show (98:ℝ)/100 < 1 by norm_num)),
    h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    tendsto_log_atTop.eventually (eventually_gt_atTop 40),
    eventually_gt_atTop (1:ℝ)] with t hl hu ht hp
  have ht0 : 0 < t := by linarith
  have hl' := (lt_div_iff₀ ht0).mp hl
  have hu' := (div_lt_iff₀ ht0).mp hu
  refine ⟨hp, hl'.le, ?_⟩
  by_contra! h'
  nlinarith

lemma lower_abel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : ∀ t ∈ Set.Icc a b, 98/100 * t ≤ count t * log t)
    (he : count a ≤ a/20) :
    98/100 * (log (log b) - log (log a)) - 1/20 ≤
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹ := by
  have ha' : 0 < a := by linarith
  let c : ℕ → ℝ := fun p => if p.Prime then 1 else 0
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => x⁻¹) t :=
    fun t ht => differentiableAt_inv (ha'.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) volume := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    have : t ≠ 0 := (ha'.trans_le ht.1).ne'
    fun_prop (disch := positivity)
  have hi' : IntervalIntegrable (fun t : ℝ => -(t^2)⁻¹ * count t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    rw [deriv_inv'] at hi
    exact integrableOn_mul_sum_Icc c ha'.le hi
  have hj : IntervalIntegrable (fun t : ℝ => -(98/100) * (t⁻¹/log t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have : t ≠ 0 := (ha'.trans_le ht.1).ne'
    have : log t ≠ 0 := (log_pos (ha.trans_le ht.1)).ne'
    fun_prop
  have hineq := intervalIntegral.integral_mono_on hab hi' hj (by
    intro t ht
    have t0 := ha'.trans_le ht.1
    have htL := log_pos (ha.trans_le ht.1)
    have := hc t ht
    field_simp
    linarith)
  have hcomp : (∫ t in a..b, -(98/100) * (t⁻¹/log t)) =
      -(98/100) * log (log b) - -(98/100) * log (log a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => -(98/100)*log (log t)) ?_ hj
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ((hasDerivAt_log (ha'.trans_le ht.1).ne').log
      (log_pos (ha.trans_le ht.1)).ne').const_mul _
  have h := sum_mul_eq_sub_sub_integral_mul c ha'.le hab hd hi
  rw [deriv_inv', ← intervalIntegral.integral_of_le hab] at h
  have hh : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹) =
      b⁻¹ * count b - a⁻¹ * count a - ∫ t in a..b, -(t^2)⁻¹ * count t := by
    refine Eq.trans ?_ h
    simp [sum_filter, c]
  rw [hh]
  have hb : 0 ≤ b := ha'.le.trans hab
  have hc' : 0 ≤ count b := by rw [count_nat]; positivity
  have hu : a⁻¹ * count a ≤ 1/20 := by
    rw [inv_mul_le_iff₀ ha']
    linarith
  linarith [mul_nonneg (inv_nonneg.mpr hb) hc']

lemma reciprocal : ∀ᶠ X : ℝ in atTop, 23/10 ≤ ∑ p ∈ small X, (p:ℝ)⁻¹ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 count_range
  filter_upwards [(tendsto_rpow_atTop (y:=1/48) (by norm_num)).eventually
    (eventually_ge_atTop N), eventually_gt_atTop (1:ℝ)] with X hx hx1
  have hx0 : 0 < X := by linarith
  have hab : X^(1/48:ℝ) ≤ X^(1/4:ℝ) := rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  obtain ⟨ha,_,he⟩ := hN _ hx
  apply le_trans _ (lower_abel ha hab (fun t ht => (hN t (hx.trans ht.1)).2.1) he)
  rw [log_rpow hx0, log_rpow hx0, ← log_div (by have := log_pos hx1; positivity)
    (by have := log_pos hx1; positivity), show (1/4:ℝ)*log X / (1/48 * log X) = 3*2*2 by
      have := log_pos hx1; field_simp; ring,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  linarith [log_three_gt_d9, log_two_gt_d9]

end PatchLC
end

/- Encoding odd integers and separating products by their least prime factor -/
noncomputable section
namespace PatchLC
open Filter Finset Real
open scoped Topology

def X (H : ℕ) : ℝ := 2*(H:ℝ)
def decode (H n : ℕ) : ℕ := (n-(2*H+1))/2

lemma decode_inv {H n : ℕ} (hn : Odd n)
    (hl : X H < n) (hu : (n:ℝ) ≤ 2*X H) :
    decode H n ∈ range H ∧ value H (decode H n) = n := by
  unfold X at hl hu
  have hl' : 2*H < n := by exact_mod_cast hl
  have hu' : n ≤ 2*(2*H) := by exact_mod_cast hu
  obtain ⟨k,hk⟩ := hn
  unfold decode value
  rw [mem_range]
  omega

lemma primes_count {H q b : ℕ} (hh : 1 ≤ H) :
    (localize H q b (primes H)).card = (sample (X H) 2 q b).card := by
  have hx : 2 ≤ X H := by unfold X; exact_mod_cast show 2 ≤ 2*H by omega
  have hp {r : ℕ} (hr : r ∈ sample (X H) 2 q b) : Odd r := by
    obtain ⟨hr,_,h',_⟩ := (mem_sample (show 0 ≤ X H by linarith) (by norm_num)).mp hr
    exact h'.odd_of_ne_two (by intro h; rw [h] at hr; norm_num at hr; linarith)
  apply le_antisymm
  · apply card_le_card_of_injOn (value H)
    · intro x hx'
      simp only [mem_coe, localize, primes, mem_filter, mem_range] at hx'
      obtain ⟨⟨hr,hp'⟩,hm⟩ := hx'
      rw [mem_coe, mem_sample (show 0 ≤ X H by linarith) (by norm_num)]
      refine ⟨?_, ?_, hp', hm⟩
      · unfold X value
        exact_mod_cast show 2*H < 2*H + 2*x + 1 by omega
      · unfold X value
        exact_mod_cast show 2*H + 2*x + 1 ≤ 2*(2*H) by omega
    · intro x _ y _ h
      unfold value at h
      omega
  · have hdec {r : ℕ} (hr : r ∈ sample (X H) 2 q b) :
        decode H r ∈ range H ∧ value H (decode H r) = r := by
      obtain ⟨hl,hu,_⟩ := (mem_sample (show 0 ≤ X H by linarith) (by norm_num)).mp hr
      exact decode_inv (hp hr) hl hu
    apply card_le_card_of_injOn (decode H)
    · intro r hr
      obtain ⟨hm,he⟩ := hdec hr
      obtain ⟨_,_,hp',he'⟩ := (mem_sample (show 0 ≤ X H by linarith) (by norm_num)).mp hr
      simp [localize, primes, he, mem_range.mp hm, hp', he']
    · intro x hx' y hy e
      exact (hdec hx').2.symm.trans ((congrArg (value H) e).trans (hdec hy).2)

lemma mod_factor {q b p : ℕ} [NeZero q] (hp : p.Coprime q) (hb : b.Coprime q) :
    ∃ a ∈ range q, Nat.Coprime a q ∧ p*a ≡ b [MOD q] := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p q).mpr hp
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime b q).mpr hb
  let w : ZMod q := ↑(u⁻¹*v)
  refine ⟨w.val, mem_range.mpr w.val_lt, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact Units.isUnit _
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, ← hv]
    simp [w]

def tag (n : ℕ) := if n.Prime then 1 else n.minFac

def piece (H q b p : ℕ) :=
  (localize H q b (front H)).filter fun x => tag (value H x) = p

lemma mul_small {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hl : p ≤ r) :
    ¬ (p*r).Prime ∧ (p*r).minFac = p := by
  constructor
  · intro h
    have hd : p = p*r := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right _ _)
    nlinarith [hp.two_le, hr.two_le]
  · have h := Nat.minFac_prime (show p*r ≠ 1 by nlinarith [hp.two_le, hr.two_le])
    have le : (p*r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
    rcases h.dvd_mul.mp (Nat.minFac_dvd (p*r)) with h'|h'
    · exact (Nat.prime_dvd_prime_iff_eq h hp).mp h'
    · exact le_antisymm le (hl.trans_eq ((Nat.prime_dvd_prime_iff_eq h hr).mp h').symm)

end PatchLC
end

/- Placing primes and prime products in the allowed portion of the interval -/
noncomputable section
namespace PatchLC

open Filter Finset Real
open scoped Topology

lemma thresholds : ∀ᶠ Y : ℝ in atTop, 1 < Y ∧ 2 < Y^(1/48:ℝ) ∧
    (2*Y)^(1/50:ℝ) < Y^(1/48:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (y:=1/48) (by norm_num)).eventually (eventually_gt_atTop 2),
    (tendsto_rpow_atTop (y:=1/48-1/50) (by norm_num)).eventually
      (eventually_gt_atTop ((2:ℝ)^(1/50:ℝ)))] with Y hy hp he
  have hy' : 0 < Y := by linarith
  refine ⟨hy,hp,?_⟩
  rw [mul_rpow (by norm_num) hy'.le, ← lt_div_iff₀ (rpow_pos_of_pos hy' _), ← rpow_sub hy']
  exact he

lemma p_bounds {p : ℕ} {Y : ℝ} (hy : 1 < Y) (hp : p ∈ insert 1 (small Y)) :
    0 < (p:ℝ) ∧ (p:ℝ)^4 ≤ Y ∧ Y^(3/4:ℝ) ≤ Y/p ∧ (p:ℝ) ≤ Y^(3/4:ℝ) := by
  have hy' : 0 < Y := by linarith
  have h : 0 < (p:ℝ) ∧ (p:ℝ) ≤ Y^(1/4:ℝ) := by
    rcases mem_insert.mp hp with rfl|ht
    · simp only [Nat.cast_one]
      exact ⟨by norm_num, one_le_rpow hy.le (by norm_num)⟩
    · obtain ⟨_,h,hp'⟩ := (mem_small hy'.le).mp ht
      exact ⟨by exact_mod_cast hp'.pos, h⟩
  refine ⟨h.1, ?_, (le_div_iff₀ h.1).mpr ?_, h.2.trans
    (rpow_le_rpow_of_exponent_le hy.le (by norm_num))⟩
  · have t := pow_le_pow_left₀ h.1.le h.2 4
    rw [← rpow_mul_natCast hy'.le] at t
    norm_num at t
    exact t
  · apply le_trans (mul_le_mul_of_nonneg_left h.2 (rpow_nonneg hy'.le _))
    rw [← rpow_add hy', show (3/4:ℝ) + 1/4 = 1 by norm_num, rpow_one]

lemma piece_le {H q b p a : ℕ}
    (hx : 1 < X H) (hy : 2 < X H^(1/48:ℝ))
    (hz : (2*X H)^(1/50:ℝ) < X H^(1/48:ℝ))
    (hp : p ∈ insert 1 (small (X H))) (ha : p*a ≡ b [MOD q]) :
    (sample (X H/p) (33/25) q a).card ≤ (piece H q b p).card := by
  have hx' : 0 < X H := by linarith
  obtain ⟨hp0,hp4,hp3,hpl⟩ := p_bounds hx hp
  have hxlim := rpow_le_rpow_of_exponent_le hx.le (show (1/48:ℝ) ≤ 3/4 by norm_num)
  have hodd : Odd p := by
    rcases mem_insert.mp hp with rfl|hp'
    · exact odd_one
    obtain ⟨ht,_,h⟩ := (mem_small hx'.le).mp hp'
    exact h.odd_of_ne_two (by intro he; rw [he] at ht; norm_num at ht; linarith)
  have good {r : ℕ} (hr : r ∈ sample (X H/p) (33/25) q a) :
      value H (decode H (p*r)) = p*r ∧ decode H (p*r) ∈ piece H q b p := by
    obtain ⟨hl,hu,hr',hm⟩ := (mem_sample (div_nonneg hx'.le hp0.le) (by norm_num)).mp hr
    have ht : X H^(1/48:ℝ) < r := hxlim.trans_lt (hp3.trans_lt hl)
    have ho := hodd.mul (hr'.odd_of_ne_two (by intro he; rw [he] at ht; norm_num at ht; linarith))
    have u : (↑(p*r):ℝ) ≤ 33/25 * X H := by
      rw [Nat.cast_mul, mul_comm (p:ℝ)]
      rw [← mul_div_assoc, le_div_iff₀ hp0] at hu
      exact hu
    have l : X H < ↑(p*r) := by
      rw [Nat.cast_mul, mul_comm (p:ℝ)]
      exact (div_lt_iff₀ hp0).mp hl
    obtain ⟨hmem,he⟩ := decode_inv ho l (show (↑(p*r):ℝ) ≤ 2*X H by linarith)
    have hc : 25*decode H (p*r) < 8*H := by
      have hh : 25 * (p*r) ≤ 33 * (2*H) := by
        unfold X at u
        exact_mod_cast (show (25:ℝ) * ↑(p*r) ≤ 33 * (2*(H:ℝ)) by linarith)
      unfold value at he
      omega
    have hk : p*r ≡ b [MOD q] := (hm.mul_left p).trans ha
    have hf : ((4*H:ℕ):ℝ) = 2*X H := by unfold X; push_cast; ring
    refine ⟨he, ?_⟩
    simp only [piece, localize, front, mem_filter, he, hc, hk, and_true]
    rw [eligible, Finset.mem_sdiff, Finset.mem_sdiff, primes]
    simp only [mem_filter, he, hmem, hf, true_and]
    rcases mem_insert.mp hp with rfl|hp'
    · simpa [hr', tag] using hz.trans ht
    · obtain ⟨hs,_,hp'⟩ := (mem_small hx'.le).mp hp'
      have hpr : p ≤ r := by exact_mod_cast hpl.trans (hp3.trans hl.le)
      obtain ⟨hpr',hem⟩ := mul_small hp' hr' hpr
      have hu' : p^4 ≤ 4*H := by
        have : (p:ℝ)^4 ≤ ((4*H:ℕ):ℝ) := by rw [hf]; linarith
        exact_mod_cast this
      simpa [hpr', hem, tag, not_lt.mpr hu'] using hz.trans hs
  apply card_le_card_of_injOn (fun r => decode H (p*r)) (fun _ hr => (good hr).2)
  intro i hi j hj h
  have e := (good hi).1.symm.trans ((congrArg (value H) h).trans (good hj).1)
  exact Nat.eq_of_mul_eq_mul_left (by exact_mod_cast hp0) e

end PatchLC
end

/- Comparison of the available supply to the full prime count -/
noncomputable section
namespace PatchLC

open Filter Finset Real
open scoped Topology

lemma x_large : Tendsto X atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)

lemma piece_sum (H q b : ℕ) (s : Finset ℕ) :
    (∑ p ∈ s, (piece H q b p).card) ≤ (localize H q b (front H)).card := by
  have hd : (↑s : Set ℕ).PairwiseDisjoint (piece H q b) := by
    intro p _ r _ h
    apply disjoint_left.mpr
    intro x hp hr
    exact h ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hr).2)
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun p _ => filter_subset _ _)

lemma local_bound {q b : ℕ} [NeZero q] (hb : b.Coprime q) :
    ∀ᶠ H : ℕ in atTop, (localize H q b (primes H)).card ≤
      (localize H q b (front H)).card := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (small_sample (q:=q))
  filter_upwards [x_large.eventually thresholds, x_large.eventually (full_sample hb),
    x_large.eventually reciprocal, eventually_ge_atTop 1,
    x_large.eventually ((tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually
      (eventually_ge_atTop R)),
    x_large.eventually ((tendsto_rpow_atTop (y:=1/48) (by norm_num)).eventually
      (eventually_gt_atTop (q:ℝ)))] with H h0 hu hw hh hR' hq
  obtain ⟨hx,hy,hz⟩ := h0
  have hx' : 0 < X H := by linarith
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hl := log_pos hx
  let s := insert 1 (small (X H))
  have hlow (p : ℕ) (hp : p ∈ s) : 31/100 * X H * (p:ℝ)⁻¹ ≤
      (↑(piece H q b p).card:ℝ) * q.totient * log (X H) := by
    have hpc : p.Coprime q := by
      rcases mem_insert.mp hp with rfl | ht
      · exact Nat.coprime_one_left q
      obtain ⟨hp',_,hpr⟩ := (mem_small hx'.le).mp ht
      exact hpr.coprime_iff_not_dvd.mpr fun hd =>
        (not_le.mpr (hq.trans hp')) (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd)
    obtain ⟨a,ha,ha',ha''⟩ := mod_factor hpc hb
    obtain ⟨hp0,_,hlt,_⟩ := p_bounds hx hp
    have hp1 : 1 ≤ (p:ℝ) := by
      exact_mod_cast show 1 ≤ p from (Nat.cast_pos.mp hp0)
    have t := hR _ (hR'.trans hlt) a ha ha'
    have he : (↑(sample (X H/p) (33/25) q a).card:ℝ) ≤ (piece H q b p).card :=
      by exact_mod_cast piece_le hx hy hz hp ha''
    rw [← mul_div_assoc, div_eq_mul_inv] at t
    refine t.trans ?_
    have hpos := div_pos hx' hp0
    have hl' := log_le_log hpos (div_le_self hx'.le hp1)
    exact (mul_le_mul_of_nonneg_left hl' (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ht.le) hl.le)
  have hsum := sum_le_sum hlow
  rw [← mul_sum, ← sum_mul, ← sum_mul, ← Nat.cast_sum] at hsum
  have hrec : (33:ℝ)/10 ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := by
    have hn : 1 ∉ small (X H) := by simp [small, Nat.not_prime_one]
    unfold s
    rw [sum_insert hn, Nat.cast_one, inv_one]
    linarith
  rw [primes_count hh]
  apply le_trans _ (piece_sum H q b s)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ ht
  apply le_of_mul_le_mul_right _ hl
  have hc := mul_le_mul_of_nonneg_left hrec (show 0 ≤ 31/100 * X H by positivity)
  linarith

end PatchLC
end

/- Prime densities and limiting proportions -/
noncomputable section
namespace PatchLC

open Filter Finset Real
open scoped Topology

lemma class_capacity (q : ℕ) [NeZero q] :
    ∀ᶠ H : ℕ in atTop, ∀ b ∈ range q, (localize H q b (primes H)).card ≤
      (localize H q b (front H)).card := by
  rw [eventually_all_finset]
  intro b _
  by_cases hb : b.Coprime q
  · exact local_bound hb
  filter_upwards [eventually_gt_atTop q] with H hH
  have he : localize H q b (primes H) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hp,hm⟩ := mem_filter.mp hx
    have h := (mem_filter.mp hp).2
    apply hb
    rw [Nat.coprime_iff_gcd_eq_one, ← hm.gcd_eq]
    exact h.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt (show q < value H x by unfold value; omega)) (Nat.le_of_dvd (NeZero.pos q) hd)
  simp [he]

lemma cls_lim {q b : ℕ} [NeZero q] (hb : b.Coprime q) :
    Tendsto (fun H => (↑(localize H q b (primes H)).card:ℝ)*log (X H)/X H)
      atTop (𝓝 (1/(q.totient:ℝ))) := by
  have h := (sample_lim hb (c:=2) (by norm_num)).comp x_large
  norm_num at h
  rw [one_div]
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [primes_count hH]
  rfl

lemma total_lim : Tendsto (fun H => (↑(primes H).card:ℝ)*log (X H)/X H)
    atTop (𝓝 1) := by
  simpa [localize, Nat.modEq_one] using cls_lim (q:=1) (b:=0) (by simp)

lemma prime_density : ∀ᶠ H : ℕ in atTop,
    0 < (primes H).card ∧ 4000 * (primes H).card ≤ H := by
  filter_upwards [eventually_ge_atTop 1, total_lim.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    total_lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    (tendsto_log_atTop.comp x_large).eventually (eventually_gt_atTop 16000)] with H hH hl hu ht
  have hX : 0 < X H := by unfold X; positivity
  constructor
  · by_contra! h
    have h' := Nat.eq_zero_of_le_zero h
    simp [h'] at hl
  · change 16000 < log (X H) at ht
    have hu' := (div_lt_iff₀ hX).mp hu
    have h' := mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α:=ℝ) (primes H).card)
    unfold X at hu' h'
    exact_mod_cast (show 4000 * (↑(primes H).card:ℝ) ≤ (H:ℝ) by linarith)

lemma frac_lim {q b : ℕ} [NeZero q] (hb : b.Coprime q) :
    Tendsto (fun H => (↑(localize H q b (primes H)).card:ℝ)/(primes H).card)
      atTop (𝓝 (1/(q.totient:ℝ))) := by
  have h := (cls_lim hb).div total_lim one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [x_large.eventually (eventually_gt_atTop 1),prime_density] with H hH hP
  have hX := log_pos hH
  have hX' : 0 < X H := by linarith
  have hp := hP.1
  simp only [Pi.div_apply]
  field_simp

lemma all_fractions (Q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ q ∈ Icc 3 Q, ∀ b < q, Nat.Coprime b q →
      |(↑(localize H q b (primes H)).card:ℝ)/(primes H).card - 1/(q.totient:ℝ)| < ε := by
  rw [eventually_all_finset]
  intro q hq
  have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  simp_rw [← mem_range]
  rw [eventually_all_finset]
  intro b _
  by_cases hb : b.Coprime q
  · filter_upwards [(Metric.tendsto_nhds.mp (frac_lim hb)) ε he] with H hH _
    rwa [Real.dist_eq] at hH
  · exact Eventually.of_forall fun _ h => (hb h).elim

end PatchLC
end

/- Matching within each residue class and choosing growing moduli -/
noncomputable section
namespace PatchLC
open Filter Finset

lemma fin_inject {s t : Finset ℕ} (h : s.card ≤ t.card) :
    ∃ f : ℕ → ℕ, Set.MapsTo f (↑s) (↑t) ∧ Set.InjOn f (↑s) := by
  obtain ⟨g : s ↪ t⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card s ≤ Fintype.card t by simpa)
  refine ⟨fun i => if h : i ∈ s then (g ⟨i,h⟩ : ℕ) else 0, ?_, ?_⟩
  · intro i hi
    simp only [mem_coe] at hi
    simp only [dite_eq_left hi]
    exact (g ⟨i,hi⟩).property
  · intro i hi j hj h
    simp only [mem_coe] at hi hj
    simp only [dite_eq_left hi, dite_eq_left hj] at h
    exact congrArg Subtype.val (g.injective (Subtype.ext h))

lemma transfer {H q : ℕ} [NeZero q]
    (h : ∀ b ∈ range q, (localize H q b (primes H)).card ≤
      (localize H q b (front H)).card) :
    ∃ s ⊆ front H, s.card = (primes H).card ∧
      ∀ d, d ∣ q → ∀ b, (localize H d b s).card = (localize H d b (primes H)).card := by
  have hh : ∀ b : ℕ, ∃ f : ℕ → ℕ, b ∈ range q →
      Set.MapsTo f (↑(localize H q b (primes H))) (↑(localize H q b (front H))) ∧
      Set.InjOn f (↑(localize H q b (primes H))) := by
    intro b
    by_cases hb : b ∈ range q
    · obtain ⟨f,hf⟩ := fin_inject (h b hb)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun h' => (hb h').elim⟩
  choose f hf using hh
  let a x := value H x % q
  let g x := f (a x) x
  have ha (x : ℕ) : a x ∈ range q := mem_range.mpr (Nat.mod_lt _ (NeZero.pos q))
  have hm (x : ℕ) (hx : x ∈ primes H) : x ∈ localize H q (a x) (primes H) :=
    mem_filter.mpr ⟨hx, (Nat.mod_modEq _ _).symm⟩
  have hg (x : ℕ) (hx : x ∈ primes H) :
      g x ∈ front H ∧ value H (g x) ≡ value H x [MOD q] := by
    obtain ⟨hs,he⟩ := mem_filter.mp ((hf (a x) (ha x)).1 (hm x hx))
    exact ⟨hs,he.trans (Nat.mod_modEq _ _)⟩
  have hi : Set.InjOn g ↑(primes H) := by
    intro x hx y hy he
    have e : a x = a y := ((hg x hx).2.symm.trans
      (by rw [he]; exact (hg y hy).2))
    unfold g at he
    rw [← e] at he
    apply (hf (a x) (ha x)).2 (hm x hx) _ he
    rw [e]
    exact hm y hy
  refine ⟨(primes H).image g, image_subset_iff.mpr (fun i hi => (hg i hi).1),
    card_image_of_injOn hi, ?_⟩
  intro d hd b
  unfold localize
  rw [filter_image, card_image_of_injOn (hi.mono (coe_subset.mpr (filter_subset _ _)))]
  congr 1
  apply filter_congr
  intro x hx
  have e := (hg x hx).2.of_dvd hd
  exact ⟨fun h' => e.symm.trans h', fun h' => e.trans h'⟩

def fits (H Q : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ front H ∧ s.card = (primes H).card ∧
  ∀ d, 1 ≤ d → d ≤ Q → ∀ b, (localize H d b s).card = (localize H d b (primes H)).card

lemma diagonal (h : ∀ Q, ∀ᶠ H in atTop, ∃ s, fits H Q s) :
    ∃ Y : ℕ → Finset ℕ, ∀ Q, ∀ᶠ H in atTop, fits H Q (Y H) := by
  classical
  let P (H Q : ℕ) := ∃ s, fits H Q s
  let K (H : ℕ) := Nat.findGreatest (P H) H
  let Y (H : ℕ) := if h : P H (K H) then Classical.choose h else ∅
  refine ⟨Y, ?_⟩
  intro Q
  filter_upwards [h Q, eventually_ge_atTop Q] with H hH hQ
  have hp : P H (K H) := Nat.findGreatest_spec hQ hH
  have hk : Q ≤ K H := Nat.le_findGreatest hQ hH
  unfold Y
  rw [dite_eq_left hp]
  obtain ⟨hs,hc,he⟩ := Classical.choose_spec hp
  exact ⟨hs,hc,fun d hd hd' => he d hd (hd'.trans hk)⟩

end PatchLC
end

/- Bounds for the translates -/
noncomputable section
namespace PatchLC
open Filter Finset

def shifts (M : ℕ) := (range M).image (fun i => 2^i : ℕ → ℕ)

def cover (M : ℕ) (s : Finset ℕ) :=
  (s.biUnion fun x => (shifts M).image (fun d => x+d)) ∩ range (2^M)

lemma cover_le (M : ℕ) (s : Finset ℕ) (hs : s ⊆ front (2^M)) :
    (cover M s).card ≤ 83*2^M / 256 + 1 + 8*s.card := by
  let f (k : ℕ) := s.image fun x => x+2^(M-1-k)
  have hinc : cover M s ⊆ range (83*2^M / 256 + 1) ∪ (range 8).biUnion f := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    rw [mem_range] at hi
    by_cases h : i + 8 ≤ M
    · apply mem_union_left
      have hle : (2:ℕ)^i * 256 ≤ 2^M := by
        have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
        rw [pow_add] at hh
        exact hh
      have ht := (mem_filter.mp (hs hx)).2
      rw [mem_range]
      omega
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨M-1-i, mem_range.mpr (by omega), ?_⟩
      exact mem_image.mpr ⟨x,hx,by rw [show M-1-(M-1-i) = i by omega]⟩
  have hsum := card_biUnion_le_card_mul (range 8) f s.card (fun _ _ => card_image_le)
  apply (card_le_card hinc).trans
  apply (card_union_le _ _).trans
  rw [card_range] at hsum ⊢
  exact Nat.add_le_add_left hsum _

lemma cover_small (M : ℕ) (s : Finset ℕ) (hs : s ⊆ front (2^M))
    (hc : 4000*s.card ≤ 2^M) (hp : 0 < s.card) :
    (↑(cover M s).card:ℝ)/(↑(2^M:ℕ):ℝ) ≤ 24/73 := by
  have hle := cover_le M s hs
  have he : (cover M s).card * 73 ≤ 24 * 2^M := by omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast he

end PatchLC
end

namespace PatchLC
open Filter Finset

lemma profiles : ∃ Y : ℕ → Finset ℕ, ∀ Q, ∀ᶠ H in atTop, fits H Q (Y H) := by
  apply diagonal
  intro Q
  have : NeZero (Nat.factorial Q) := ⟨(Nat.factorial_pos Q).ne'⟩
  filter_upwards [class_capacity (Nat.factorial Q)] with H hH
  obtain ⟨s,hs,hc,he⟩ := transfer hH
  exact ⟨s,hs,hc,fun d hd hQ => he d (Nat.dvd_factorial hd hQ)⟩

end PatchLC

open PatchLC Filter
theorem Conjectures.TriangleLogSaving.Lc4 : (open scoped Classical in
∃ Y : ℕ → Finset ℕ, ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let P := G.filter fun x => (n x).Prime
let R := G.filter fun x => N < (n x).minFac^4
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun B : Finset ℕ => (B.biUnion fun x => D.image (fun d => x+d)) ∩ G
let a : ℝ := 1/50
let C := (G.filter fun x => (N:ℝ)^a < ((n x).minFac:ℝ)) \ (R \ P)
Y M ⊆ C ∧ 0 < P.card ∧ 0 < (Y M).card ∧
|((Y M).card:ℝ)/P.card-1| < ε ∧ ((T (Y M)).card:ℝ)/H ≤ 24/73+ε ∧
∀ q ∈ Finset.Icc 3 Q, Odd q → ∀ b < q, Nat.Coprime b q →
 |(((Y M).filter fun x => n x % q = b).card:ℝ)/(Y M).card - 1/(q.totient:ℝ)| < ε) := by
  classical
  obtain ⟨Y,hY⟩ := profiles
  refine ⟨fun M => Y (2^M), ?_⟩
  intro Q ε he
  have hpow : Tendsto (fun M : ℕ => (2:ℕ)^M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℕ)).and
      (hpow.eventually ((hY Q).and (prime_density.and (all_fractions Q he)))))
  refine ⟨m₀,(hm m₀ le_rfl).1,?_⟩
  intro M hM
  obtain ⟨⟨hs,hc,hfit⟩,⟨hp,hden⟩,hfrac⟩ := (hm M hM).2
  dsimp only
  rw [show 4*2^M/2 = 2*2^M by omega]
  have posY : 0 < (Y (2^M)).card := by rw [hc]; exact hp
  refine ⟨hs.trans (Finset.filter_subset _ _),hp,posY,?_,?_,?_⟩
  · change |((Y (2^M)).card:ℝ)/(primes (2^M)).card-1| < ε
    rw [hc, div_self (by positivity : (↑(primes (2^M)).card:ℝ) ≠ 0), sub_self, abs_zero]
    exact he
  · exact (cover_small M _ hs (hc.symm ▸ hden) posY).trans (le_add_of_nonneg_right he.le)
  · intro q hq _ b hb hu
    have hq' := Finset.mem_Icc.mp hq
    have hl := hfit q (by omega) hq'.2 b
    have h := hfrac q hq b hb hu
    rw [← hl, ← hc] at h
    have hf : localize (2^M) q b (Y (2^M)) =
        (Y (2^M)).filter (fun x => value (2^M) x % q = b) := by
      ext x
      simp only [localize, Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hb]
    rw [hf] at h
    exact h
