import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LossDensity
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseRosser
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GridCert
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLabels
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBinCore
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Marks
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GridFee

/- AllocDefs -/
section

/-! Exponent profiles for the two distinguished primes and the remaining
Rosser factors. The labels of the two distinguished primes are increasing,
and the labels of the smaller factors are decreasing. -/

namespace BB.Alloc
open WangS1.Split

def Bad (s t x y : ℝ) : Prop :=
  t < 0.1901 ∧ 0.2469 < s + 1.5*y ∧ 0.59495 - s - t - x - 3*y < 0.1901 - s

structure Profile {α : Type*} (v : α → ℝ) (s t : α) (xs : List α) : Prop where
  lo : 0.155 ≤ v s
  st : v s ≤ v t
  hi : v t ≤ 0.19532
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 0.09001
  mono : Antitone (term v xs)
  cube : ∀ i : ℕ, i < xs.length → Even (i+1) →
    acc v xs i + 3 * term v xs i ≤ 0.59495 - v s - v t
  pass : 2 ≤ xs.length → ¬ Bad (v s) (v t) (term v xs 0) (term v xs 1)

end BB.Alloc

end

/- FeePriceDefs -/
section

/-! The stopping test depends on both marked labels and on the two
largest sieve labels. It preserves multiplicity at repeated labels. -/

namespace BB.Fee

def pass (s t : ℝ) (A : Multiset ℝ) : Prop :=
  ∀ x y : ℝ, y ≤ x → A = {x,y} → ¬ Alloc.Bad s t x y

end BB.Fee

end

/- FeePrice -/
section

/-! Adapted from the accepted 4304 solution in
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LossPrice, Apache-2.0.
The larger gap interval still keeps the reverse sieve parameter below three.
A uniform bound for the normalized loss charged to a stopped prime set.
The slack in the level allows the nonintegral cut to be rounded down.
A residual prime is strictly smaller than the last stopped prime. -/

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section
namespace BB.Fee
open Wang2 Wang2.Cut

private lemma rest_bounds {M m N : ℕ} {y t θ : ℝ} (hN : 1 < (N:ℝ))
    (hM : 0 < M) (he : (N:ℝ)^y = M) (hm : (N:ℝ)^t = m)
    (hθ : y + 2*t ≤ θ) :
    let d := (⌊(N:ℝ)^θ⌋₊ - 1) / M
    (∀ p : ℕ, p < m → p^2 ≤ d) ∧ (d:ℝ) ≤ (N:ℝ)^(θ - y) := by
  have hn : 0 < (N:ℝ) := by linarith
  have hs : M * m^2 ≤ ⌊(N:ℝ)^θ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_pow, ← hm, ← he, ← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    push_cast
    linarith
  intro d
  constructor
  · intro p hp
    apply (Nat.le_div_iff_mul_le hM).mpr
    have hpm := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)) hM
    rw [Nat.mul_comm (m^2)] at hpm
    omega
  rw [Real.rpow_sub hn, he]
  apply (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr
  have hd : d * M ≤ ⌊(N:ℝ)^θ⌋₊ :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact (show (d:ℝ) * M ≤ (⌊(N:ℝ)^θ⌋₊:ℝ) by exact_mod_cast hd).trans
    (Nat.floor_le (by positivity))

private lemma price_rate {s t Δ : ℝ}
    (ht : 0.01 ≤ t) (hΔ : 0 ≤ Δ) (hd : Δ ≤ 0.6*t)
    (he : s*t = 2*t + Δ + 1/10^8) :
    2 ≤ s ∧ s ≤ 3 ∧ 0 ≤ (3.563 * Real.log (s-1) + 0.007) / s ∧
      (1.125 / t) * ((3.563 * Real.log (s-1) + 0.007) / s) ≤
      (4.009 * (Δ/t) + 0.008) / (2*t) := by
  have ht' : 0 < t := by linarith
  have h₂ : 2 ≤ s := le_of_mul_le_mul_right (by linarith) ht'
  have h₃ : s ≤ 3 := le_of_mul_le_mul_right (by linarith) ht'
  have hs : 0 < s := by linarith
  have hl : 0 ≤ Real.log (s-1) := Real.log_nonneg (by linarith)
  have hu : Real.log (s-1) ≤ Δ/t + 0.000001 := by
    apply (Real.log_le_sub_one_of_pos (by linarith : 0 < s-1)).trans
    rw [← sub_le_iff_le_add, le_div_iff₀ ht']
    linarith
  refine ⟨h₂,h₃,by positivity,?_⟩
  calc
    _ ≤ (1.125 / t) * ((3.563 * Real.log (s-1) + 0.007) / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂)
        (by positivity)
    _ = (1.125 * (3.563 * Real.log (s-1) + 0.007)) / (2*t) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith only [hu, div_nonneg hΔ ht'.le]) (by positivity)

theorem lost_price_wide :
    ∀ᶠ N : ℕ in atTop, ∀ {η z θ : ℝ} {F : Finset ℕ},
      η ≤ 1/10^10 → z ≤ 1 → θ ≤ 0.582 →
      F ⊆ band η z N → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log N
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log N) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ 0.6*t →
      lost (band η z N) ⌊(N:ℝ)^θ⌋₊ F * densityLimit z ≤
        rosserDensityProduct (band η z N) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev η z θ F hη hz hθ hf hF t Δ ht hΔ hd
  let P := band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := (θ - y + 1/10^8) / t
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hy : 0 ≤ y := sum_nonneg (fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hN').le)
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))
  have hv : s*t = θ - y + 1/10^8 := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨h₂,h₃,hb,hprice⟩ := price_rate ht hΔ hd
    (show s*t = 2*t + Δ + 1/10^8 by linarith)
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    rw [show s*t-1/10^8 = θ - y by linarith]
    exact hdL
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (by linarith) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

end BB.Fee
end

end

/- FeePriceStop -/
section

/-! A rejected multiset has exactly two entries, possibly carrying the
same dyadic label. The price uses the true logarithms of their primes.
The logarithm calculation follows the accepted 4304 solution in
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutStopCore, Apache-2.0. -/

open Finset Filter WangSieve Dyadic2k.RI Wang2 Wang2.Cut
open scoped Classical
noncomputable section
namespace BB.Fee

variable {F : Finset ℕ} {s t u v η d : ℝ} {k N : ℕ}

theorem rejected_pair (h : ¬ Sort.allow k (pass u v) F) :
    ∃ p q, F = {p,q} ∧ q < p ∧ Alloc.Bad u v (Sort.bin k p) (Sort.bin k q) := by
  unfold Sort.allow pass at h
  push Not at h
  obtain ⟨x,y,hle,he,hb⟩ := h
  have hc := congrArg Multiset.card he
  rw [Multiset.card_map, Multiset.card_pair] at hc
  obtain ⟨p,q,hpq,hf⟩ := card_eq_two.mp (show F.card = 2 from hc)
  have ordered : ∃ p q, F = {p,q} ∧ q < p := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨q,p,hf.trans (pair_comm _ _),h⟩
    · exact ⟨p,q,hf,h⟩
  obtain ⟨r,l,rfl,hlr⟩ := ordered
  have hm (a : ℝ) : a = x ∨ a = y ↔ Sort.bin k r = a ∨ Sort.bin k l = a := by
    have hh := Multiset.mem_map (b := a) (s := ({r,l}:Finset ℕ).val) (f := Sort.bin k)
    rw [he] at hh
    simpa [← Finset.mem_def] using hh
  have hmono : Sort.bin k l ≤ Sort.bin k r := JointTenth.Sort.bin_mono k hlr.le
  have ex : Sort.bin k r = x := by
    apply le_antisymm
    · rcases (hm _).mpr (.inl rfl) with e | e <;> linarith
    · rcases (hm x).mp (.inl rfl) with e | e <;> linarith
  have ey : Sort.bin k l = y := by
    apply le_antisymm
    · rcases (hm y).mp (.inr rfl) with e | e <;> linarith
    · rcases (hm _).mpr (.inr rfl) with e | e <;> linarith
  exact ⟨r,l,rfl,hlr,by rw [ex,ey]; exact hb⟩

private theorem legal_gap {a : Finset ℕ → Prop} {P : Finset ℕ} (hN : 2 ≤ N)
    (hp : ∀ p ∈ P, p.Prime) (hsub : F ⊆ P)
    (hf : First a ⌊(N:ℝ)^d⌋₊ F) :
    0 ≤ d - (∑ p ∈ F, Real.log p / Real.log N) -
      2 * (Real.log (F.min' hf.nonempty) / Real.log N) := by
  let q := F.min' hf.nonempty
  have hF : ∀ p ∈ F, p.Prime := fun _ h => hp _ (hsub h)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (hF q (F.min'_mem _)).pos
  have hL : 1 < (N:ℝ) := by exact_mod_cast hN
  have hle := (hf.rest_bound hF (q^2)).mp (hf.min_sq hF)
  have hm : (∏ p ∈ F, (p:ℝ)) * (q:ℝ)^2 ≤ (N:ℝ)^d := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    simpa [Nat.cast_prod, id] using (Nat.cast_le (α := ℝ)).mpr hle.le
  have hu : ∀ i ∈ F, 0 < (i:ℝ) := fun i hi => by exact_mod_cast (hF i hi).pos
  have h := Real.log_le_log (mul_pos (prod_pos hu) (pow_pos hq _)) hm
  rw [Real.log_mul (prod_pos hu).ne' (by positivity), Real.log_pow,
    Real.log_prod (fun i hi => (hu i hi).ne'), Real.log_rpow (by linarith : (0:ℝ)<N)] at h
  push_cast at h
  rw [← sum_div, ← mul_div_assoc, sub_sub, ← add_div, sub_nonneg, div_le_iff₀ (Real.log_pos hL)]
  exact h

def rawFee (N : ℕ) (η d : ℝ) (F : Finset ℕ) : ℝ :=
  lost (band η (9/100) N) ⌊(N:ℝ)^d⌋₊ F * densityLimit (9/100) /
    rosserDensityProduct (band η (9/100) N)

def stops (k N : ℕ) (η u v : ℝ) : Finset (Finset ℕ) :=
  (band η (9/100) N).powerset.filter
    (First (Sort.allow k (pass u v)) ⌊(N:ℝ)^(0.59490-u-v)⌋₊)

theorem product_pos (η : ℝ) (N : ℕ) :
    0 < rosserDensityProduct (band η (9/100) N) := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h2 : (2:ℝ) < p := by exact_mod_cast (band_gt hp).2
  rw [div_lt_iff₀ (by linarith)]
  linarith

private theorem labels {x y X Y : ℝ} (hs : 0.155 ≤ s) (hst : s ≤ t)
    (hu : s ≤ u) (hu' : u ≤ s + 1/10^6)
    (hv : t ≤ v) (hv' : v ≤ t + 1/10^6)
    (hx : |x-X| ≤ 1/10^6) (hy : |y-Y| ≤ 1/10^6)
    (h : Alloc.Bad u v x y) :
    t ≤ 0.1901 ∧ 0.59490-u-v ≤ 0.594955-s-t ∧ 0.59490-u-v ≤ 0.582 ∧
    0.01 ≤ Y ∧ 0.246895 < s + 1.5*Y ∧ 0.404845-t-3*Y ≤ X ∧
    0.59490-u-v-X-3*Y ≤ 0.190105-s ∧ 0.59490-u-v-X-3*Y ≤ 0.6*Y := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅⟩ := abs_le.mp hx
  obtain ⟨h₆,h₇⟩ := abs_le.mp hy
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem pair_min {p q : ℕ} (hl : q < p) (hF : ({p,q} : Finset ℕ).Nonempty) :
    ({p,q} : Finset ℕ).min' hF = q := by
  refine le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ _ ?_)
  simp [hl.le]

private theorem pair_rate :
    ∀ᶠ N : ℕ in atTop, ∀ {η d : ℝ} {p q : ℕ},
      η ≤ 1/10^10 → d ≤ 0.582 → {p,q} ⊆ band η (9/100) N → q < p →
      let y := Real.log q / Real.log N
      let Δ := d - Real.log p / Real.log N - 3*y
      0.01 ≤ y → 0 ≤ Δ → Δ ≤ 0.6*y →
      rawFee N η d {p,q} ≤ phiWeight p * phiWeight q * price y Δ := by
  filter_upwards [lost_price_wide] with N hp η d p q hη hd hf hl y Δ hy hΔ hΔ'
  have hne : p ≠ q := hl.ne'
  have hnp : p ∉ ({q} : Finset ℕ) := by simpa using hne
  have hF : ({p,q} : Finset ℕ).Nonempty := ⟨q,by simp⟩
  have hm := pair_min hl hF
  have h := hp hη (by norm_num : (9:ℝ)/100 ≤ 1) hd hf hF
  dsimp only at h
  rw [hm, sum_insert hnp, sum_singleton, prod_insert hnp, prod_singleton,
    show d - (Real.log p / Real.log N + Real.log q / Real.log N) -
      2*(Real.log q / Real.log N) = Δ by dsimp [Δ,y]; ring] at h
  unfold rawFee
  rw [div_le_iff₀ (product_pos η N), mul_comm _ (rosserDensityProduct _)]
  refine (h hy hΔ hΔ').trans (mul_le_mul_of_nonneg_left ?_ (product_pos η N).le)
  have hw := mul_nonneg (phiWeight_bounds (band_gt (hf (show p ∈ ({p,q}:Finset ℕ) by simp))).2).1
    (phiWeight_bounds (band_gt (hf (show q ∈ ({p,q}:Finset ℕ) by simp))).2).1
  have hy' : 0 < y := by linarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by linarith only [div_nonneg hΔ hy'.le] : 4.009*(Δ/y)+0.008 ≤ 4.01*(Δ/y)+0.009)
    (by positivity)) hw

theorem stopped_bad :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η s t u v : ℝ}, η ≤ 1/10^10 → 0.155 ≤ s → s ≤ t →
        s ≤ u → u ≤ s+1/10^6 → t ≤ v → v ≤ t+1/10^6 →
        ∀ F ∈ stops k N η u v,
          Bad s t (0.59490-u-v) (band η (9/100) N)
            (fun p : ℕ => Real.log p / Real.log N) phiWeight
            (rawFee N η (0.59490-u-v)) F := by
  obtain ⟨N₀, hfee⟩ := eventually_atTop.mp pair_rate
  filter_upwards [eventually_ge_atTop (2*N₀), eventually_ge_atTop (10^6)]
    with k hk₀ hk N hN hl hu η s t u v hη hs hst hu₁ hu₂ hv₁ hv₂ F hF
  have hk' : 0 < k := by omega
  have hn : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  obtain ⟨hsub,hfirst⟩ := mem_filter.mp hF
  replace hsub := mem_powerset.mp hsub
  obtain ⟨p,q,rfl,hpq,hb⟩ := rejected_pair hfirst.bad
  have hp := hsub (show p ∈ ({p,q}:Finset ℕ) by simp)
  have hq := hsub (show q ∈ ({p,q}:Finset ℕ) by simp)
  have hc (i : ℕ) (hi : i ∈ band η (9/100) N) :
      |Sort.bin k i - Real.log i / Real.log N| ≤ 1/10^6 :=
    (Tail.bin_close_band hk' hN hl hu (by norm_num) hi).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  obtain ⟨ht,hd,hd',hy,hs',hx,hΔ₁,hΔ₂⟩ := labels hs hst hu₁ hu₂ hv₁ hv₂ (hc p hp) (hc q hq) hb
  have hpq' : Real.log q / Real.log N ≤ Real.log p / Real.log N :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (band_gt hq).1.pos) (by exact_mod_cast hpq.le))
      (Real.log_natCast_nonneg _)
  have hgap := legal_gap hN (fun _ h => (band_gt h).1) hsub hfirst
  rw [pair_min hpq, sum_insert (by simpa using hpq.ne' : p ∉ ({q} : Finset ℕ)),
    sum_singleton] at hgap
  have hΔ : 0 ≤ 0.59490-u-v-Real.log p/Real.log N-3*(Real.log q/Real.log N) := by
    linarith only [hgap]
  exact ⟨hsub, card_pair hpq.ne', hs, hst, ht, hd, p, q, rfl, hy, hpq', hs', hx,
    hΔ, hΔ₁, hfee N hn hη hd' hsub hpq hy hΔ hΔ₂⟩

end BB.Fee
end

end

/- FeePriceSum -/
section

/-! Convert the loss at one marked pair into the fees of exactly the
stopped sets, and sum over pairs in increasing order. -/

open Finset Filter WangSieve WangS4 Dyadic2k.RI Wang2 Wang2.Cut
open scoped Classical
noncomputable section
namespace BB.Fee

def lossTerm (k N : ℕ) (η u v : ℝ) : ℝ :=
  let P := band η (9/100) N
  let D := ⌊(N:ℝ)^(0.59490-u-v)⌋₊
  oddTotientMass D (rosserArithmeticWeight P D false) -
    oddTotientMass D (Sort.outer (pass u v) false k D P)

theorem loss_eq (k N : ℕ) (η u v : ℝ) :
    lossTerm k N η u v * densityLimit (9/100) / rosserDensityProduct (band η (9/100) N) =
      ∑ F ∈ stops k N η u v, rawFee N η (0.59490-u-v) F := by
  let P := band η (9/100) N
  let D := ⌊(N:ℝ)^(0.59490-u-v)⌋₊
  have eq : lossTerm k N η u v = ∑ F ∈ stops k N η u v, lost P D F :=
    mass_eq (Sort.allow k (pass u v)) P D (fun _ hp => band_info hp)
  rw [eq, sum_mul, sum_div]
  rfl

private theorem mark_sub (N : ℕ) :
    marks N (31/200) (25/128) ⊆ band 0 (25/128) N := by
  intro p hp
  obtain ⟨_,hp,ho,hn,_,hu⟩ := mem_marks.mp hp
  exact band_mem.mpr ⟨hp,ho,hn,by rw [Real.rpow_zero]; exact_mod_cast hp.one_lt,hu.le⟩

private theorem mark_lo {N p : ℕ} (hN : 2 ≤ N) (hp : p ∈ marks N (31/200) (25/128)) :
    0.155 ≤ Real.log p / Real.log N := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  rw [le_div_iff₀ (Real.log_pos hN'), show (0.155:ℝ) = 31/200 by norm_num,
    ← Real.log_rpow hn]
  exact Real.log_le_log (by positivity) (mem_marks.mp hp).2.2.2.2.1

private theorem distributions :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      Distribution (marks N (31/200) (25/128))
        (fun p : ℕ => Real.log p / Real.log N) phiWeight ∧
      Distribution (band η (9/100) N)
        (fun p : ℕ => Real.log p / Real.log N) phiWeight := by
  filter_upwards [Tail.measure_band] with N hm η
  have h₁ := hm le_rfl (mark_sub N)
  have h₂ := hm le_rfl (Subset.rfl : band η (9/100) N ⊆ _)
  exact ⟨⟨h₁.nn,h₁.moment⟩, ⟨h₂.nn,h₂.moment⟩⟩

theorem marks_total :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ η : ℝ, η ≤ 1/10^10 → ∀ t : ℕ → ℝ,
        (∀ p ∈ marks N (31/200) (25/128),
          Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6) →
        (∑ p ∈ marks N (31/200) (25/128),
          ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
            phiWeight p * phiWeight q * ∑ F ∈ stops k N η (t p) (t q),
              rawFee N η (0.59490-t p-t q) F) ≤ 0.00505 := by
  obtain ⟨N₀,hd⟩ := eventually_atTop.mp distributions
  filter_upwards [stopped_bad, eventually_ge_atTop (2*N₀)] with k hbad hk N hN hl hu η hη t ht
  have hn : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  obtain ⟨hm,hp⟩ := hd N hn η
  refine total (d := fun p q => 0.59490-t p-t q)
    (Fs := fun p q => stops k N η (t p) (t q))
    (f := fun p q => rawFee N η (0.59490-t p-t q))
    (Q := fun p => (marks N (31/200) (25/128)).filter (p < ·))
    hm hp (fun _ _ => filter_subset _ _) ?_
  intro p hp' q hq
  obtain ⟨hq',hpq⟩ := mem_filter.mp hq
  have hst : Real.log p / Real.log N ≤ Real.log q / Real.log N :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (mem_marks.mp hp').2.1.pos) (by exact_mod_cast hpq.le))
      (Real.log_natCast_nonneg _)
  exact hbad N hN hl hu hη (mark_lo hN hp') hst (ht p hp').1 (ht p hp').2
    (ht q hq').1 (ht q hq').2

theorem pruned_mass :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ η : ℝ, η ≤ 1/10^10 → ∀ t : ℕ → ℝ,
        (∀ p ∈ marks N (31/200) (25/128),
          Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6) →
        (∑ p ∈ marks N (31/200) (25/128),
          ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
            phiWeight p * phiWeight q * lossTerm k N η (t p) (t q)) ≤
          0.00505 / densityLimit (9/100) * rosserDensityProduct (band η (9/100) N) := by
  filter_upwards [marks_total] with k h N hN hl hu η hη t ht
  have he := h N hN hl hu η hη t ht
  have hD : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  simp_rw [← loss_eq, ← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  exact (div_le_iff₀ (product_pos η N)).mp he

end BB.Fee
end

end
