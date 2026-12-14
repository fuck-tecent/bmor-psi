import Mathlib
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserSource
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Shift

-- The first interval calculation follows RoughFifthSieve.firstFactor_pos
-- from Conjectures.Goldbach.RoughFifthMass at a smaller sieve ratio.

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

def ps (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def m (c s : ℤ) (p : ℕ) := (c+s*(p:ℤ)).toNat
def band (Y C : ℕ) := (Icc 2 Y).filter fun r => Nat.Prime r ∧ ¬ r ∣ C ∧
      r^24 ≤ Y ∧ Y ≤ r^42
def primes (Y C r : ℕ) := (Icc 2 Y).filter fun l => Nat.Prime l ∧ ¬ l ∣ r*C ∧ l^50 < Y^11
def surv (Y X : ℕ) (c s : ℤ) (r : ℕ) := (ps X).filter fun p =>
    r ∣ m c s p ∧ ∀ l ∈ primes Y c.natAbs r, ¬ l ∣ m c s p
def good (Y X : ℕ) (c s : ℤ) := (ps X).filter fun p => ∃ r q : ℕ, Nat.Prime r ∧ ¬ r ∣ c.natAbs ∧
      r^24 ≤ Y ∧ Y ≤ r^42 ∧ m c s p = r*q ∧ r^20 ≤ q ∧ Squarefree q ∧
      1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 4 ∧
      ∀ l ∈ q.primeFactors, Y^11 ≤ l^50
def bad (Y : ℕ) := (Icc 1 (2*Y)).filter fun n => ∃ l : ℕ, Y ≤ l^42 ∧ l^2 ∣ n
def ds (Y C r : ℕ) := (Icc 1 Y).filter fun d => d^20 ≤ Y^9 ∧ Squarefree d ∧ Nat.Coprime d (r*C)
def err (Y X : ℕ) (c s : ℤ) (r d : ℕ) := (∑ p ∈ (ps X).filter (fun p => r*d ∣ m c s p), Real.log p)
      - (X : ℝ) / Nat.totient (r*d)
end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

def level (Y : ℕ) := ⌈(Y:ℝ)^(1111/2500:ℝ)⌉₊

theorem level_top : Tendsto level atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1111/2500)).comp
    tendsto_natCast_atTop_atTop)

theorem level_bounds :
    ∀ᶠ Y : ℕ in atTop, 1 < level Y ∧ level Y ≤ Y ∧ level Y ^ 20 ≤ Y^9 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/1250)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [level_top.eventually_gt_atTop 1, ht.eventually_ge_atTop 2,
    eventually_gt_atTop 1] with Y hd ht hy
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hp : (0:ℝ) < Y := by linarith
  refine ⟨hd,Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le h1 (by norm_num)),?_⟩
  have hD : (level Y:ℝ) ≤ (Y:ℝ)^(9/20:ℝ) := by
    calc
      _ ≤ (Y:ℝ)^(1111/2500:ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Y:ℝ)^(1111/2500:ℝ))).le
      _ ≤ (Y:ℝ)^(1111/2500:ℝ) * 2 := by linarith [Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1111/2500)]
      _ ≤ (Y:ℝ)^(1111/2500:ℝ) * (Y:ℝ)^(7/1250:ℝ) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have h := pow_le_pow_left₀ (by positivity) hD 20
  rw [← Real.rpow_mul_natCast hp.le] at h
  norm_num at h
  exact_mod_cast h

theorem prime_info {Y r p : ℕ} {c : ℤ} (hc : Even c) (hp : p ∈ primes Y c.natAbs r) :
    p.Prime ∧ 2 < p ∧ p ≤ Y := by
  obtain ⟨hI,hp,hn,_⟩ := mem_filter.mp hp
  have h2 : 2 ∣ c.natAbs := by
    exact even_iff_two_dvd.mp hc.natAbs
  exact ⟨hp,lt_of_le_of_ne (mem_Icc.mp hI).1 (fun h => hn (h ▸ dvd_mul_of_dvd_right h2 r)),
    (mem_Icc.mp hI).2⟩

theorem prime_cut {Y C r p : ℕ} (hp : p ∈ primes Y C r) :
    p < ⌈(level Y : ℝ) ^ (1 / (101/50:ℝ))⌉₊ := by
  have hh := (mem_filter.mp hp).2.2.2
  apply Nat.lt_ceil.mpr
  have h : (p:ℝ) < (Y:ℝ)^(11/50:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 50 (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Y)]
    norm_num
    exact_mod_cast hh
  have h' := Real.rpow_le_rpow (by positivity) (Nat.le_ceil ((Y:ℝ)^(1111/2500:ℝ)))
    (by norm_num : (0:ℝ) ≤ 1/(101/50))
  rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ Y)] at h'
  apply h.trans_le
  convert h' using 1 <;> norm_num [level]

theorem prime_level {Y C r p : ℕ} (hd : 1 < level Y) (hp : p ∈ primes Y C r) :
    p < level Y :=
  (prime_cut hp).trans_le (Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le
    (by exact_mod_cast hd.le) (by norm_num)))

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

def tailSum : ℝ := ∑' l : ℕ, 1 / (l:ℝ)^(3/2:ℝ)

theorem bad_bound (Y : ℕ) (hy : 0 < Y) :
    ((bad Y).card : ℝ) * (Y:ℝ)^(1/84:ℝ) ≤ 2 * Y * tailSum := by
  let L := (Icc 1 (2*Y)).filter fun l => Y ≤ l^42
  let T := fun l : ℕ => (range (2*Y+1)).filter fun k => k ≠ 0 ∧ l^2 ∣ k
  have sub : bad Y ⊆ L.biUnion T := by
    intro n hn
    obtain ⟨hv, l, hl, hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hv
    have hp : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hl; omega)
    have hle := Nat.le_of_dvd (show 0 < n by omega) (dvd_trans (dvd_pow_self l (by decide : 2 ≠ 0)) hd)
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hle.trans hn2⟩,hl⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩⟩
  have hcard : ((bad Y).card : ℝ) ≤ ∑ l ∈ L, ((T l).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ (∑ l ∈ L, ((T l).card:ℝ)) * (Y:ℝ)^(1/84:ℝ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 * Y * ∑ l ∈ L, 1 / (l:ℝ)^(3/2:ℝ) := by
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hl1,hle⟩ := mem_filter.mp hl
      have lp : (0:ℝ) < l := by exact_mod_cast (mem_Icc.mp hl1).1
      have t : (T l).card = 2*Y / l^2 := Nat.card_multiples' _ _
      have hpow : (Y:ℝ)^(1/84:ℝ) ≤ (l:ℝ)^(1/2:ℝ) := by
        have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ Y)
          (show (Y:ℝ) ≤ (l:ℝ)^42 by exact_mod_cast hle) (by norm_num : (0:ℝ) ≤ 1/84)
        rw [← Real.rpow_natCast_mul lp.le] at h
        norm_num at h
        exact h
      rw [t]
      refine (mul_le_mul (Nat.cast_div_le (α:=ℝ)) hpow (by positivity) (by positivity)).trans ?_
      push_cast
      have h : (l:ℝ)^(1/2:ℝ) * (l:ℝ)^(3/2:ℝ) = (l:ℝ)^2 := by
        rw [← Real.rpow_add lp]; norm_num
      field_simp
      exact h.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum _ (fun i _ => by positivity)
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))) (by positivity)

theorem bad_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ((bad Y).card : ℝ) * Real.log Y ^ 2 ≤ ε * Y := by
  have ht : 0 ≤ tailSum := tsum_nonneg (fun i => by positivity)
  have hl := (isLittleO_log_rpow_rpow_atTop 2
    (show (0:ℝ)<1/84 by norm_num)).bound (show 0 < ε / (2*tailSum+1) by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl, eventually_gt_atTop 1]
    with Y h hy
  have p : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have v : Real.log Y ^ 2 ≤ ε / (2*tailSum+1) * (Y:ℝ)^(1/84:ℝ) := by
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg p.le _)] using h
  calc
    _ ≤ ((bad Y).card : ℝ) * (ε / (2*tailSum+1) * (Y:ℝ)^(1/84:ℝ)) :=
      mul_le_mul_of_nonneg_left v (by positivity)
    _ = ((bad Y).card : ℝ) * (Y:ℝ)^(1/84:ℝ) * (ε / (2*tailSum+1)) := by ring
    _ ≤ 2*Y*tailSum * (ε / (2*tailSum+1)) :=
      mul_le_mul_of_nonneg_right (bad_bound Y (by omega)) (by positivity)
    _ ≤ _ := by field_simp; nlinarith
end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

lemma roughLength {Y q : ℕ} (hY : 1 < Y) (hq : 1 < q) (hle : q ≤ Y)
    (hrough : ∀ l ∈ q.primeFactors, Y^11 ≤ l^50) :
    1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 4 := by
  refine ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil q).mpr hq), ?_⟩
  have bound : ∀ L : List ℕ, (∀ l ∈ L, Y^11 ≤ l^50) → (Y^11)^L.length ≤ L.prod^50 := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      intro h
      rw [List.length_cons, pow_succ, List.prod_cons, mul_pow, mul_comm (l^50)]
      exact Nat.mul_le_mul (ih fun t ht => h t (List.mem_cons_of_mem _ ht)) (h l (by simp))
  have hm := bound q.primeFactorsList fun l hl => hrough l (by
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (by omega)).mp hl
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
  rw [Nat.prod_primeFactorsList (by omega), ← pow_mul] at hm
  by_contra h
  exact (Nat.pow_lt_pow_right hY (show 50 < 11*q.primeFactorsList.length by omega)).not_ge
    (hm.trans (Nat.pow_le_pow_left hle 50))

lemma mulSize {Y r q : ℕ} (hr : r.Prime) (hrY : r^24 ≤ Y)
    (hlo : Y ≤ 3*(r*q)) (hhi : r*q ≤ 2*Y) : r^20 ≤ q ∧ 1 < q ∧ q ≤ Y := by
  have h : r^20 ≤ q := by
    apply Nat.le_of_mul_le_mul_left (c := 3*r) _ (by have := hr.two_le; omega)
    calc
      3*r*r^20 ≤ r^3*r*r^20 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ ((show 3 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hr.two_le 3)))
      _ = r^24 := by rw [← pow_succ, ← pow_add]
      _ ≤ 3*r*q := by rw [mul_assoc]; exact hrY.trans hlo
  refine ⟨h, ?_, Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right q hr.two_le).trans hhi) (by decide)⟩
  exact hr.one_lt.trans_le ((show r ≤ r^20 from Nat.le_self_pow (by decide) r).trans h)

lemma bandDisjoint {Y X : ℕ} {c s : ℤ} (_hY : 100 ≤ Y) :
    (↑(band Y c.natAbs) : Set ℕ).PairwiseDisjoint (surv Y X c s) := by
  intro r hr l hl hne
  have hpr := (mem_filter.mp (show r ∈ band Y c.natAbs from hr)).2.1
  obtain ⟨hI, hpl, hcl, hb, _⟩ := mem_filter.mp (show l ∈ band Y c.natAbs from hl)
  refine Finset.disjoint_left.mpr fun p hp hp' => ?_
  apply (mem_filter.mp hp).2.2 l _ (mem_filter.mp hp').2.1
  refine mem_filter.mpr ⟨hI,hpl,?_,?_⟩
  · intro hd
    exact (hpl.dvd_mul.mp hd).elim
      (fun e => hne ((Nat.prime_dvd_prime_iff_eq hpl hpr).mp e).symm) hcl
  · calc
      l^50 < l^(24*3) := Nat.pow_lt_pow_right hpl.one_lt (by decide)
      _ ≤ Y^11 := by rw [pow_mul]; exact (Nat.pow_le_pow_left hb 3).trans (Nat.pow_le_pow_right (by omega) (by decide))

lemma roughOfSurv {Y X r p q : ℕ} {c s : ℤ} (hY : 100 ≤ Y) (hX : Y ≤ 5*X)
    (hs : s = 1 ∨ s = -1) (hr : r ∈ band Y c.natAbs) (hp : p ∈ surv Y X c s r)
    (hm : m c s p = r*q) (hq : 1 < q) (hqY : q ≤ Y)
    (hn : ∀ l : ℕ, Y ≤ l^42 → ¬ l^2 ∣ m c s p) :
    ∀ l ∈ q.primeFactors, Y^11 ≤ l^50 := by
  obtain ⟨_,hpr,_,_,h42⟩ := mem_filter.mp hr
  obtain ⟨hps,_,hsieve⟩ := mem_filter.mp hp
  obtain ⟨hi,hpp⟩ := mem_filter.mp hps
  have hXp := (mem_Ioc.mp hi).1
  intro l hl
  obtain ⟨hpl,hd,_⟩ := Nat.mem_primeFactors.mp hl
  have hd' : l ∣ m c s p := by rw [hm]; exact dvd_mul_of_dvd_right hd r
  by_cases hc : l ∣ c.natAbs
  · have ht : (m c s p : ℤ) = c+s*(p:ℤ) := by
      have hpos : 0 < m c s p := by rw [hm]; exact Nat.mul_pos hpr.pos (by omega)
      unfold m at hpos ⊢
      omega
    have hdt := Int.natCast_dvd_natCast.mpr hd'
    rw [ht] at hdt
    have hu : (l:ℤ) ∣ s*(p:ℤ) := (dvd_add_right (Int.natCast_dvd.mpr hc)).mp hdt
    have hdp : l ∣ p := by apply Int.natCast_dvd_natCast.mp; rcases hs with rfl|rfl <;> simpa using hu
    have he := (Nat.prime_dvd_prime_iff_eq hpl hpp).mp hdp
    subst l
    have hz : Y ≤ p^2 := by
      rw [sq]
      exact (show Y ≤ 5*p by omega).trans (Nat.mul_le_mul_right p (by omega))
    exact (Nat.pow_le_pow_left hz 11).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hpp.pos (by decide))
  have hnr : ¬ l ∣ r := by
    intro hdv
    have he := (Nat.prime_dvd_prime_iff_eq hpl hpr).mp hdv
    subst l
    apply hn r h42
    rw [hm, sq]
    exact mul_dvd_mul (dvd_refl r) hd
  by_contra! ht
  exact hsieve l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpl.two_le,(Nat.le_of_dvd (by omega) hd).trans hqY⟩,
    hpl,fun h => (hpl.dvd_mul.mp h).elim hnr hc,ht⟩) hd'

theorem cleanup {Y X : ℕ} {c s : ℤ} (hY : 100 ≤ Y) (hX : Y ≤ 5*X) (h2X : 2*X ≤ Y)
    (hs : s = 1 ∨ s = -1) (hm : ∀ p ∈ Ioc X (2*X), Y ≤ 3*m c s p ∧ m c s p ≤ 2*Y) :
    (∑ r ∈ band Y c.natAbs, (surv Y X c s r).card) ≤ (good Y X c s).card + (bad Y).card := by
  let U := (band Y c.natAbs).biUnion (surv Y X c s)
  have hps : ∀ p ∈ U, p ∈ ps X := by
    intro p hp
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ht).1
  have hi : Set.InjOn (m c s) U := by
    intro p hp p' hp' heq
    have h₁ := (hm p (mem_filter.mp (hps p hp)).1).1
    have h₂ := (hm p' (mem_filter.mp (hps p' hp')).1).1
    unfold m at h₁ h₂ heq
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_mul] at h₁ h₂ heq <;> omega
  have hsub : U.image (m c s) ⊆ (good Y X c s).image (m c s) ∪ bad Y := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hpp := hps p hp
    obtain ⟨hlo,hhi⟩ := hm p (mem_filter.mp hpp).1
    by_cases hb : m c s p ∈ bad Y
    · exact mem_union_right _ hb
    have hn : ∀ l : ℕ, Y ≤ l^42 → ¬ l^2 ∣ m c s p :=
      fun l hl hd => hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hhi⟩,l,hl,hd⟩)
    obtain ⟨r,hr,hsur⟩ := mem_biUnion.mp hp
    obtain ⟨_,hpr,hcr,h24,h42⟩ := mem_filter.mp hr
    obtain ⟨q,hq⟩ := (mem_filter.mp hsur).2.1
    rw [hq] at hlo hhi
    obtain ⟨hma,hq1,hqY⟩ := mulSize hpr h24 hlo hhi
    have hrough := roughOfSurv hY hX hs hr hsur hq hq1 hqY hn
    obtain ⟨h1,h4⟩ := roughLength (by omega : 1 < Y) hq1 hqY hrough
    apply mem_union_left
    apply mem_image_of_mem
    refine mem_filter.mpr ⟨hpp,r,q,hpr,hcr,h24,h42,hq,hma,?_,h1,h4,hrough⟩
    refine Nat.squarefree_iff_prime_squarefree.mpr fun l hpl hd => ?_
    have hdl := (dvd_mul_right l l).trans hd
    have ht := hrough l (Nat.mem_primeFactors.mpr ⟨hpl,hdl,by omega⟩)
    have h42' : Y ≤ l^42 := by
      by_contra! hsmall
      have hpow := Nat.pow_le_pow_left hsmall.le 11
      rw [← pow_mul] at hpow
      exact (Nat.pow_lt_pow_right hpl.one_lt (show 50 < 42*11 by decide)).not_ge (hpow.trans ht)
    apply hn l h42'
    rw [hq,sq]
    exact dvd_mul_of_dvd_right hd r
  calc
    _ = U.card := (card_biUnion (bandDisjoint hY)).symm
    _ = (U.image (m c s)).card := (card_image_of_injOn hi).symm
    _ ≤ _ := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _))

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

lemma modulusBound {Y C r d : ℕ} (hr : r ∈ band Y C) (hd : d ∈ ds Y C r) :
    r*d ≤ ⌊(Y:ℝ)^(59/120:ℝ)⌋₊ := by
  have hr24 := (mem_filter.mp hr).2.2.2.1
  have hd20 := (mem_filter.mp hd).2.1
  have hz : (r*d)^120 ≤ Y^59 := by
    calc
      _ = (r^24)^5 * (d^20)^6 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ Y^5 * (Y^9)^6 := Nat.mul_le_mul (Nat.pow_le_pow_left hr24 _) (Nat.pow_le_pow_left hd20 _)
      _ = Y^59 := by rw [← pow_mul, ← pow_add]
  apply Nat.le_floor
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (120:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Y)]
  norm_num
  exact_mod_cast hz

lemma multiCard {Y C n : ℕ} (hy : 1 < Y) (hn : n ∈ Icc 1 ⌊(Y:ℝ)^(59/120:ℝ)⌋₊) :
    ((band Y C).filter (· ∣ n)).card ≤ 42 := by
  obtain ⟨hn0,hny⟩ := mem_Icc.mp hn
  have hle : n ≤ Y := by
    have h1 : (1:ℝ) ≤ Y := by exact_mod_cast hy.le
    exact Nat.cast_le.mp ((Nat.cast_le.mpr hny).trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_self_of_one_le h1 (by norm_num))))
  let S := (band Y C).filter (· ∣ n)
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp ht).2.1,hd,by omega⟩
  have hprod : (∏ p ∈ S, p) ≤ Y := by
    have hd := (prod_dvd_prod_of_subset S n.primeFactors (fun t => t) hsub).trans
      (Nat.prod_primeFactors_dvd n)
    exact (Nat.le_of_dvd hn0 hd).trans hle
  apply (Nat.pow_le_pow_iff_right hy).mp
  calc
    Y^S.card = ∏ _p ∈ S, Y := (prod_const _).symm
    _ ≤ ∏ p ∈ S, p^42 := prod_le_prod fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.2.2
    _ = (∏ p ∈ S, p)^42 := prod_pow _ _ _
    _ ≤ Y^42 := Nat.pow_le_pow_left hprod _

theorem multi {Y C : ℕ} (hy : 1 < Y) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ r ∈ band Y C, ∑ d ∈ ds Y C r, f (r*d)) ≤ 42 * ∑ n ∈ Icc 1 ⌊(Y:ℝ)^(59/120:ℝ)⌋₊, f n := by
  let T := Icc 1 ⌊(Y:ℝ)^(59/120:ℝ)⌋₊
  calc
    _ ≤ ∑ r ∈ band Y C, ∑ n ∈ T, if r ∣ n then f n else 0 := by
      refine sum_le_sum fun r hr => ?_
      have hr0 := (mem_filter.mp hr).2.1.pos
      have hsub : (ds Y C r).image (r * ·) ⊆ T.filter (r ∣ ·) := by
        intro n hn
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
        have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr0 hd0,modulusBound hr hd⟩,dvd_mul_right r d⟩
      rw [← sum_filter]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun n _ _ => hf n))
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr0 h)]
    _ = ∑ n ∈ T, ∑ r ∈ (band Y C).filter (· ∣ n), f n := by
      rw [sum_comm]
      exact sum_congr rfl fun n _ => (sum_filter (fun r => r ∣ n) (fun _ => f n)).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiCard (C := C) hy hn) (hf n)

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter Dyadic2k.RI
open scoped Classical

private theorem weight_support {Y r C D : ℕ}
    (hP : ∀ p ∈ primes Y C r, p.Prime ∧ Odd p)
    (hD : D^20 ≤ Y^9) (hDY : D ≤ Y) {d : ℕ}
    (hd : rosserArithmeticWeight (primes Y C r) D false d ≠ 0) :
    d ∈ ds Y C r ∧ d ∈ oddModuli D := by
  let P := primes Y C r
  obtain ⟨hdiv, hodd, hlt, hsub⟩ := rosserArithmeticWeight_support _ _ _ hP hd
  have hdpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdiv).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdiv).2)
  have hsq : Squarefree (∏ p ∈ P, p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at h
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hlt.le.trans hDY⟩,
    (Nat.pow_le_pow_left hlt.le 20).trans hD,
    hsq.squarefree_of_dvd (Nat.mem_divisors.mp hdiv).1, ?_⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hlt.le⟩, hodd⟩⟩
  apply Nat.coprime_of_dvd
  intro p hp hpd
  exact (mem_filter.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp,hpd,hdpos.ne'⟩))).2.2.1

private theorem sieve_prime_bound {Y r C D n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ primes Y C r, p.Prime ∧ Odd p)
    (hD : D^20 ≤ Y^9) (hDY : D ≤ Y)
    (hDP : ∀ p ∈ primes Y C r, p < D) (hD1 : 1 < D)
    {v : ℝ} (hv : 0 ≤ v) :
    (∑ d ∈ ds Y C r, if r*d ∣ n then rosserArithmeticWeight (primes Y C r) D false d * v else 0)
      ≤ if r ∣ n ∧ ∀ l ∈ primes Y C r, ¬ l ∣ n then v else 0 := by
  let P := primes Y C r
  let w := rosserArithmeticWeight P D false
  by_cases hr : r ∣ n
  · have heq : (∑ d ∈ ds Y C r, if r*d ∣ n then w d * v else 0) =
        ∑ d ∈ n.divisors, w d * v := by
      apply sum_congr_of_eq_on_inter
      · intro d _ hnot
        exact ite_eq_right (fun h => hnot (Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd h, hn⟩))
      · intro d _ hnot
        have hw : w d = 0 := by
          by_contra h
          exact hnot (weight_support hP hD hDY h).1
        rw [hw, zero_mul]
      · intro d hd hdn
        have hcop : r.Coprime d := ((mem_filter.mp hd).2.2.2.of_dvd_right (dvd_mul_right r C)).symm
        exact ite_eq_left (hcop.mul_dvd_of_dvd_of_dvd hr (Nat.mem_divisors.mp hdn).1)
    have hb := (rosser_divisor_sum_sandwich P D hn (fun p hp => (hP p hp).1) hDP hD1).1
    change (∑ d ∈ ds Y C r, if r*d ∣ n then w d * v else 0) ≤ _
    rw [heq, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right hb hv).trans ?_
    simp only [sieveSetIndicator, P, hr, true_and, ite_mul, one_mul, zero_mul, le_refl]
  · have hnot (d : ℕ) : ¬ r*d ∣ n := fun h => hr (dvd_of_mul_right_dvd h)
    simp [hnot, hr]

theorem sift {Y X r D : ℕ} {c s : ℤ} (hr : r ∈ band Y c.natAbs) (hc : Even c)
    (hD : D^20 ≤ Y^9) (hDY : D ≤ Y) (hDP : ∀ p ∈ primes Y c.natAbs r, p < D)
    (hm : ∀ p ∈ ps X, 0 < m c s p) (hD1 : 1 < D) :
    ((X:ℝ) / ((r:ℝ)-1)) * oddTotientMass D (rosserArithmeticWeight (primes Y c.natAbs r) D false) ≤
      (∑ p ∈ surv Y X c s r, Real.log p) + ∑ d ∈ ds Y c.natAbs r, |err Y X c s r d| := by
  let P := primes Y c.natAbs r
  let w := rosserArithmeticWeight P D false
  have hrp : r.Prime := (mem_filter.mp hr).2.1
  have hP : ∀ p ∈ P, p.Prime ∧ Odd p := by
    intro p hp
    obtain ⟨hp', hnd, _⟩ := (mem_filter.mp hp).2
    refine ⟨hp', hp'.odd_of_ne_two ?_⟩
    rintro rfl
    apply hnd
    apply dvd_mul_of_dvd_right
    exact Int.natCast_dvd.mp (by simpa using even_iff_two_dvd.mp hc)
  have heq : ((X:ℝ) / ((r:ℝ)-1)) * oddTotientMass D w =
      ∑ d ∈ ds Y c.natAbs r, w d * ((X:ℝ) / Nat.totient (r*d)) := by
    unfold oddTotientMass
    rw [mul_sum]
    apply sum_congr_of_eq_on_inter
    · intro d _ hnot
      have hw : w d = 0 := by
        by_contra h
        exact hnot (weight_support hP hD hDY h).1
      rw [hw, zero_div, mul_zero]
    · intro d _ hnot
      have hw : w d = 0 := by
        by_contra h
        exact hnot (weight_support hP hD hDY h).2
      rw [hw, zero_mul]
    · intro d _ hd
      have hcop : r.Coprime d :=
        ((mem_filter.mp hd).2.2.2.of_dvd_right (dvd_mul_right r c.natAbs)).symm
      rw [Nat.totient_mul hcop, Nat.totient_prime hrp, Nat.cast_mul, Nat.cast_sub hrp.one_le,
        Nat.cast_one, div_mul_div_comm, ← mul_div_assoc, mul_comm (X:ℝ)]
  let A (d : ℕ) := ∑ p ∈ (ps X).filter (fun p => r*d ∣ m c s p), Real.log p
  have hs : (∑ d ∈ ds Y c.natAbs r, w d * A d) ≤ ∑ p ∈ surv Y X c s r, Real.log p := by
    simp only [A, surv, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_le_sum fun p hp => sieve_prime_bound (hm p hp).ne' hP hD hDY hDP hD1 ?_
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  rw [heq]
  refine le_trans ?_ (add_le_add_left hs _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have hb : |w d * err Y X c s r d| ≤ |err Y X c s r d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (rosserArithmeticWeight_abs_le_one P D false d)
  have h := (neg_le_abs (w d * err Y X c s r d)).trans hb
  change -(w d * (A d - (X:ℝ) / Nat.totient (r*d))) ≤ _ at h
  rw [mul_sub, neg_sub] at h
  exact (sub_le_iff_le_add'.mp h)

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

theorem productLower : ∃ b : ℝ, 0 < b ∧ ∀ᶠ Y : ℕ in atTop, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ Y) → b / Real.log Y ≤ ∏ p ∈ P, (1 - 1 / ((p:ℝ)-1)) := by
  obtain ⟨K,hK,h⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  have hk : 0 < K := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  let B := 2 / log 2 * (1 + K / log 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with Y hY P hP
  have hy : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy2 : (Y : ℝ) < (Y : ℝ)^2 := by nlinarith
  have hL : 0 < log (Y : ℝ) := log_pos (by linarith)
  have hprod : 0 < ∏ p ∈ P, (1 - 1 / ((p : ℝ)-1)) := by
    refine prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (hP p hp).2.1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hI := h P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) 2 ((Y : ℝ)^2) le_rfl
    (hy.trans hy2.le) (fun p hp => ⟨by exact_mod_cast (hP p hp).2.1.le,
      lt_of_le_of_lt (by exact_mod_cast (hP p hp).2.2) hy2⟩)
  rw [prod_inv_distrib, Real.log_pow] at hI
  rw [div_eq_mul_inv, ← mul_inv, ← inv_le_comm₀ hprod (mul_pos hB hL)]
  exact hI.trans_eq (by unfold B; push_cast; ring)

private lemma band_omit_card {Y C : ℕ} (hY : 2 ≤ Y) (hC : 0 < C) (hCY : C ≤ 2*Y)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ Y ≤ p^42) : (T.filter (· ∣ C)).card ≤ 84 := by
  let S := T.filter (· ∣ C)
  have hsub : S ⊆ C.primeFactors := by
    intro p hp
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hT p ht).1,hd,hC.ne'⟩
  have hprod : (∏ p ∈ S, p) ≤ Y^2 := by
    have hd := (prod_dvd_prod_of_subset S C.primeFactors (fun n => n) hsub).trans
      (Nat.prod_primeFactors_dvd C)
    exact (Nat.le_of_dvd hC hd).trans (hCY.trans (by nlinarith))
  apply (Nat.pow_le_pow_iff_right (show 1 < Y from hY)).mp
  calc
    Y^S.card = ∏ _p ∈ S, Y := (prod_const _).symm
    _ ≤ ∏ p ∈ S, p^42 := prod_le_prod fun p hp => (hT p (mem_filter.mp hp).1).2
    _ = (∏ p ∈ S, p)^42 := prod_pow _ _ _
    _ ≤ (Y^2)^42 := Nat.pow_le_pow_left hprod _
    _ = Y^84 := (pow_mul Y 2 42).symm

private lemma band_reciprocal {Y C : ℕ} (hY : 2 ≤ Y) (hC : 0 < C) (hCY : C ≤ 2*Y)
    {x z : ℝ} (hx : 2 ≤ x) (hxz : x ≤ z) (hxY : x^42 = Y) (hzY : z^24 = Y) :
    primeReciprocalSum ⌊z⌋₊ - primeReciprocalSum ⌊x⌋₊ ≤
      84 / x + ∑ r ∈ band Y C, 1 / ((r:ℝ)-1) := by
  let T := primesUpTo ⌊z⌋₊ \ primesUpTo ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := hx0.trans_le hxz
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ x < p ∧ Y ≤ p^42 ∧ p^24 ≤ Y := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hp1,hp2⟩ := mem_primesUpTo.mp hm
    have hxp : x < p := Nat.lt_of_floor_lt (lt_of_not_ge fun h => hn (mem_primesUpTo.mpr ⟨hp1,h⟩))
    have hpz : (p : ℝ) ≤ z := (Nat.cast_le.mpr hp2).trans (Nat.floor_le hz0.le)
    refine ⟨hp1,hxp,?_,?_⟩
    · have h := pow_le_pow_left₀ hx0.le hxp.le 42
      rw [hxY] at h
      exact_mod_cast h
    · have h := pow_le_pow_left₀ (by positivity) hpz 24
      rw [hzY] at h
      exact_mod_cast h
  have hs : primesUpTo ⌊x⌋₊ ⊆ primesUpTo ⌊z⌋₊ := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨h1,h2.trans (Nat.floor_mono hxz)⟩
  have hm : primeReciprocalSum ⌊z⌋₊ - primeReciprocalSum ⌊x⌋₊ = ∑ p ∈ T, 1/(p:ℝ) :=
    (eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) hs)).symm
  rw [hm, ← sum_filter_add_sum_filter_not T (fun p => p ∣ C)]
  apply add_le_add
  · have hc := band_omit_card hY hC hCY T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.2.1⟩)
    calc
      _ ≤ ∑ _p ∈ T.filter (· ∣ C), 1/x := sum_le_sum fun p hp =>
        one_div_le_one_div_of_le hx0 (hT p (mem_filter.mp hp).1).2.1.le
      _ = ((T.filter (· ∣ C)).card:ℝ) / x := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) hx0.le
  · have hb : T.filter (fun p => ¬ p ∣ C) ⊆ band Y C := by
      intro p hp
      obtain ⟨ht,hd⟩ := mem_filter.mp hp
      obtain ⟨hpr,_,h42,h24⟩ := hT p ht
      have hpy : p ≤ Y := (Nat.le_self_pow (by decide : 24 ≠ 0) p).trans h24
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hpy⟩,hpr,hd,h24,h42⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / ((p:ℝ)-1)) hb ?_)
    · refine sum_le_sum fun p hp => ?_
      have hpp := (hT p (mem_filter.mp hp).1).2.1
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · intro p hp _
      have hpp : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      exact div_nonneg zero_le_one (by linarith)

theorem density : ∃ a : ℝ, 0 < a ∧ ∀ᶠ Y : ℕ in atTop, ∀ C : ℕ, 0 < C → C ≤ 2*Y →
    a ≤ ∑ r ∈ band Y C, 1 / ((r:ℝ)-1) := by
  obtain ⟨K,hK,hM⟩ := mertensSecond
  let a := (log (1/24) - log (1/42)) / 4
  have ha : 0 < a := div_pos (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))) (by norm_num)
  have ht : Tendsto (fun Y : ℕ => (Y:ℝ)^(1/42:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/42)).comp tendsto_natCast_atTop_atTop
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (84/a)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (K/a))] with Y hY hx h84 hA C hC hCY
  let x := (Y:ℝ)^(1/42:ℝ)
  let z := (Y:ℝ)^(1/24:ℝ)
  change 2 ≤ x at hx
  change 84/a ≤ x at h84
  change K/a ≤ log x at hA
  have hy : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y from hY)
  have hy0 : (0:ℝ) < Y := by linarith
  have hxz : x ≤ z := Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num)
  have hz : 2 ≤ z := hx.trans hxz
  have hx0 : 0 < x := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  have hxY : x ^ 42 = Y := by
    unfold x
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
  have hzY : z ^ 24 = Y := by
    unfold z
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
  have h84' : 84 / x ≤ a := (div_le_iff₀ hx0).mpr (by linarith only [(div_le_iff₀ ha).mp h84])
  have hKx : K / log x ≤ a := (div_le_iff₀ hlx).mpr (by linarith only [(div_le_iff₀ ha).mp hA])
  have hKz : K / log z ≤ a :=
    (div_le_div_of_nonneg_left hK.le hlx (Real.log_le_log hx0 hxz)).trans hKx
  have hdiff : log (log z) - log (log x) = 4*a := by
    unfold z x a
    rw [Real.log_rpow hy0, Real.log_rpow hy0, Real.log_mul (by norm_num) (log_pos hy).ne',
      Real.log_mul (by norm_num) (log_pos hy).ne']
    ring
  linarith only [hdiff, hKx, hKz, h84', band_reciprocal hY hC hCY hx hxz hxY hzY,
    (abs_le.mp (hM x hx)).2, (abs_le.mp (hM z hz)).1]

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter Dyadic2k.RI
open scoped Classical
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

theorem factor_pos : 0 < suzukiContinuousLowerFactor (101 / 50) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  have hA : 0 < suzukiLowerSieveAmplitude := by
    unfold suzukiLowerSieveAmplitude
    have h : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 :=
      tsum_nonneg suzuki_oddLayer_at_three_nonneg
    linarith
  have hL : 0 < Real.log ((101 : ℝ) / 50 - 1) := Real.log_pos (by norm_num)
  positivity

theorem sieve_mass : ∃ b : ℝ, 0 < b ∧ ∀ᶠ Y : ℕ in atTop, ∀ c : ℤ, Even c →
    ∀ r : ℕ, b / Real.log Y ≤
      oddTotientMass (level Y) (rosserArithmeticWeight (primes Y c.natAbs r) (level Y) false) := by
  obtain ⟨b,hb,hP⟩ := productLower
  let u := suzukiContinuousLowerFactor (101 / 50)
  have hu : 0 < u := factor_pos
  refine ⟨b*(u/2),by positivity,?_⟩
  filter_upwards [hP,level_top.eventually (rosser_lower_density
      (by norm_num : (2:ℝ) ≤ 101/50) (half_pos hu))] with Y hp hR c hc r
  let P := primes Y c.natAbs r
  have hi : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p ≤ Y := fun _ h => prime_info hc h
  have h := hR P (fun p h => ⟨(hi p h).1,(hi p h).2.1⟩) (fun _ h => prime_cut h)
  have hprod : b / Real.log Y ≤ rosserDensityProduct P := hp P hi
  calc
    _ = b / Real.log Y * (u/2) := by ring
    _ ≤ rosserDensityProduct P * (u/2) := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = rosserDensityProduct P * (u-u/2) := by ring
    _ ≤ _ := h
end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter
open scoped Classical

def cutoff (Y : ℕ) := ⌊(Y:ℝ)^(59/120:ℝ)⌋₊
def gap (Y : ℕ) := Chebyshev.psi Y - Chebyshev.theta Y

theorem primepower : ∀ᶠ Y : ℕ in atTop,
    (cutoff Y:ℝ) * gap Y ≤ Y / (Real.log Y)^2 := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/120)).bound
      (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hg, eventually_gt_atTop 1] with Y h hY
  have h1 : (1:ℝ) < Y := by exact_mod_cast hY
  have hp : (0:ℝ) < Y := by linarith
  have hl := Real.log_pos h1
  have hs : (Real.log Y)^3 ≤ 1/2 * (Y:ℝ)^(1/120:ℝ) := by
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] using h
  have hc : (cutoff Y:ℝ) ≤ (Y:ℝ)^(59/120:ℝ) := Nat.floor_le (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < (Real.log Y)^2)).mpr
  calc
    _ ≤ (Y:ℝ)^(59/120:ℝ) * (2 * Real.sqrt Y * Real.log Y) * (Real.log Y)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc (Chebyshev.psi_sub_theta_le h1.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by positivity)) (by positivity)
    _ = 2 * ((Y:ℝ)^(59/120:ℝ) * (Y:ℝ)^(1/2:ℝ)) * (Real.log Y)^3 := by
      rw [← Real.sqrt_eq_rpow]; ring
    _ ≤ 2 * ((Y:ℝ)^(59/120:ℝ) * (Y:ℝ)^(1/2:ℝ)) * (1/2 * (Y:ℝ)^(1/120:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Y:ℝ)^(59/120:ℝ) * (Y:ℝ)^(1/2:ℝ) * (Y:ℝ)^(1/120:ℝ) := by ring
    _ = _ := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num

theorem bvscale : ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, Y ≤ 5*x → x ≤ Y →
    cutoff Y ≤ ⌊(x:ℝ)^(119/240:ℝ)⌋₊ ∧
    (x:ℝ) * (Real.log x)^(-(2:ℝ)) ≤ 4 * Y / Real.log Y ^ 2 := by
  have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/240)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((5:ℝ)^(59/120:ℝ))
  filter_upwards [h, eventually_ge_atTop 5] with x hx hx5 Y hy hxy
  have hx5' : (5:ℝ) ≤ x := by exact_mod_cast hx5
  have hp : (0:ℝ) < x := by linarith
  have hxY : (x:ℝ) ≤ Y := by exact_mod_cast hxy
  have hY : (Y:ℝ) ≤ 5*x := by exact_mod_cast hy
  constructor
  · apply Nat.floor_mono
    calc
      _ ≤ (5*(x:ℝ))^(59/120:ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ = (5:ℝ)^(59/120:ℝ) * (x:ℝ)^(59/120:ℝ) := Real.mul_rpow (by norm_num) hp.le
      _ ≤ (x:ℝ)^(1/240:ℝ) * (x:ℝ)^(59/120:ℝ) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have ly : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogs : Real.log Y ≤ 2 * Real.log x := by
    have hsq : (Y:ℝ) ≤ (x:ℝ)^2 := by nlinarith
    simpa using (Real.log_le_log (show (0:ℝ) < Y by linarith) hsq).trans_eq
      (Real.log_pow (x:ℝ) 2)
  rw [Real.rpow_neg lx.le, Real.rpow_ofNat, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Y:ℝ)*(2*Real.log x)^2 := mul_le_mul hxY (pow_le_pow_left₀ ly.le hlogs 2)
      (sq_nonneg _) (by positivity)
    _ = _ := by ring
end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter GoldbachRoughFifth OAI.LargePrimeGaps
open scoped Classical

def cost (Y X n : ℕ) : ℝ :=
  (endpointError (2*X:ℕ) n : ℝ) + (endpointError X n : ℝ) + gap Y

theorem cost_nonneg (Y X n : ℕ) : 0 ≤ cost Y X n := add_nonneg (add_nonneg (endpointError _ _).coe_nonneg (endpointError _ _).coe_nonneg)
    (sub_nonneg.mpr (Chebyshev.theta_le_psi _))

theorem err_le {Y X r d : ℕ} {c s : ℤ} (hy : 1 < Y) (h2 : 2*X ≤ Y)
    (hs : s = 1 ∨ s = -1) (hm : ∀ p ∈ Ioc X (2*X), Y ≤ 3*m c s p ∧ m c s p ≤ 2*Y)
    (hr : r ∈ band Y c.natAbs) (hd : d ∈ ds Y c.natAbs r) :
    |err Y X c s r d| ≤ cost Y X (r*d) := by
  obtain ⟨_,hrp,hrc,_⟩ := mem_filter.mp hr
  obtain ⟨hdI,_,_,hdc⟩ := mem_filter.mp hd
  have hd1 : 0 < d := (mem_Icc.mp hdI).1
  have hq := Nat.mul_pos hrp.pos hd1
  have hc : Nat.Coprime c.natAbs (r*d) :=
    (hrp.coprime_iff_not_dvd.mpr hrc).symm.mul_right
      (hdc.coprime_dvd_right (dvd_mul_left _ _)).symm
  obtain ⟨u,hu,hm'⟩ := Rough.shift Y X (by omega) c s hs (fun p hp => (hm p hp).1) (r*d) hq hc
  have eq : (∑ p ∈ (ps X).filter (fun p => r*d ∣ m c s p), Real.log p) =
      bvAPMass bvPrimeWeight X (2*X) (r*d) u := by
    unfold bvAPMass bvPrimeWeight ps m
    simp only [sum_filter]
    refine sum_congr rfl fun p hp => ?_
    simp only [hm' p hp]
    split_ifs <;> rfl
  have hcp : (u % (r*d)).Coprime (r*d) := by
    unfold Nat.Coprime at *
    rwa [← Nat.gcd_rec, Nat.gcd_comm]
  have bound (x : ℕ) :
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x (r*d) u - (x:ℝ)/(r*d).totient| ≤
        (endpointError x (r*d) : ℝ) :=
    endpointClassError_le x (Nat.mod_lt u hq) hcp
  have h := bvAPMass_prime_error_from_prefix (show X ≤ 2*X by omega) h2 (r*d) u
    (fun x => (x:ℝ)/(r*d).totient)
  have hsub : (((2*X:ℕ):ℝ)/(r*d).totient - (X:ℝ)/(r*d).totient) = (X:ℝ)/(r*d).totient := by
    push_cast; ring
  rw [hsub] at h
  rw [err,eq]
  exact h.trans (add_le_add (add_le_add (bound _) (bound _)) le_rfl)

theorem distribution :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
      ∀ c s : ℤ, (s = 1 ∨ s = -1) →
      (∀ p ∈ Ioc X (2*X), Y ≤ 3*m c s p ∧ m c s p ≤ 2*Y) →
      (∑ r ∈ band Y c.natAbs, ∑ d ∈ ds Y c.natAbs r, |err Y X c s r d|) ≤
        C*Y / Real.log Y ^ 2 := by
  obtain ⟨M,hM,hB⟩ := roughFifthBVSubHalf (119/240) 2 (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hB).and bvscale)
  refine ⟨42*(8*M+1),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (5*T),primepower]
    with Y hy hY hpp X hX h2 c s hs hm
  have endpt (x : ℕ) (ht : T ≤ x) (hxy : Y ≤ 5*x) (hyx : x ≤ Y) :
      (∑ n ∈ Icc 1 (cutoff Y), (endpointError x n:ℝ)) ≤ M * (4 * Y / Real.log Y ^ 2) := by
    obtain ⟨hb,hl⟩ := hT x ht
    obtain ⟨hcut,hsc⟩ := hl Y hxy hyx
    have hle := sum_le_sum_of_subset_of_nonneg (f:=fun n => (endpointError x n:ℝ))
      (Icc_subset_Icc_right (a:=1) hcut) (fun n _ _ => (endpointError _ _).coe_nonneg)
    refine (hle.trans hb).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsc hM.le
  have hsum := multi (C:=c.natAbs) hy (cost Y X) (cost_nonneg Y X)
  have hle : (∑ r ∈ band Y c.natAbs, ∑ d ∈ ds Y c.natAbs r, |err Y X c s r d|) ≤
      42 * ∑ n ∈ Icc 1 (cutoff Y), cost Y X n :=
    (sum_le_sum (fun _ hr => sum_le_sum (fun _ hd => err_le hy h2 hs hm hr hd))).trans hsum
  simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (endpt (2*X) (by omega) (by omega) h2) (endpt X (by omega) hX (by omega)))
    hpp) (by norm_num : (0:ℝ) ≤ 42)).trans_eq ?_)
  ring

end
end MShift

namespace MShift
noncomputable section
open Finset Real Filter Dyadic2k.RI
open scoped Classical

theorem total {Y X : ℕ} {c s : ℤ} {a b C : ℝ} (hy : 100 ≤ Y) (hX : Y ≤ 5*X)
    (h2 : 2*X ≤ Y) (hc : Even c) (hs : s = 1 ∨ s = -1)
    (hm : ∀ p ∈ Ioc X (2*X), Y ≤ 3*m c s p ∧ m c s p ≤ 2*Y)
    (hb : 0 < b) (hd : 1 < level Y ∧ level Y ≤ Y ∧ level Y ^ 20 ≤ Y^9)
    (hden : a ≤ ∑ r ∈ band Y c.natAbs, 1 / ((r:ℝ)-1))
    (hsieve : ∀ r : ℕ, b / Real.log Y ≤
      oddTotientMass (level Y) (rosserArithmeticWeight (primes Y c.natAbs r) (level Y) false))
    (herr : (∑ r ∈ band Y c.natAbs, ∑ d ∈ ds Y c.natAbs r, |err Y X c s r d|) ≤
      C*Y / Real.log Y ^ 2) :
    (X:ℝ)*b*a ≤ ((good Y X c s).card + (bad Y).card : ℝ) * Real.log Y ^ 2 + C*Y/Real.log Y := by
  have hl : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hp : ∀ p ∈ ps X, 0 < m c s p := by
    intro p h
    have := (hm p (mem_filter.mp h).1).1
    omega
  have hrow (r : ℕ) (hr : r ∈ band Y c.natAbs) :
      ((X:ℝ)*b/Real.log Y) * (1 / ((r:ℝ)-1)) ≤
        (surv Y X c s r).card * Real.log Y + ∑ d ∈ ds Y c.natAbs r, |err Y X c s r d| := by
    have hst := sift hr hc hd.2.2 hd.2.1 (fun _ h => prime_level hd.1 h) hp hd.1
    have hr' : (1:ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.1.one_lt
    have hlog : (∑ p ∈ surv Y X c s r, Real.log p) ≤ (surv Y X c s r).card * Real.log Y := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hv
      obtain ⟨hi,hpr⟩ := mem_filter.mp (mem_filter.mp hv).1
      exact Real.log_le_log (by exact_mod_cast hpr.pos)
        (by exact_mod_cast (mem_Ioc.mp hi).2.trans h2)
    calc
      _ = ((X:ℝ)/((r:ℝ)-1)) * (b/Real.log Y) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsieve r)
        (div_nonneg (by positivity) (sub_nonneg.mpr hr'.le) : 0 ≤ (X:ℝ)/((r:ℝ)-1))).trans
        (hst.trans (add_le_add hlog le_rfl))
  have hcl : (∑ r ∈ band Y c.natAbs, ((surv Y X c s r).card:ℝ)) ≤
      ((good Y X c s).card + (bad Y).card : ℝ) := by
    exact_mod_cast cleanup hy hX h2 hs hm
  have hsum := sum_le_sum hrow
  rw [← mul_sum, sum_add_distrib, ← sum_mul] at hsum
  have hall := ((mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ (X:ℝ)*b/Real.log Y)).trans
    hsum).trans (add_le_add (mul_le_mul_of_nonneg_right hcl hl.le) herr)
  calc
    _ = ((X:ℝ)*b/Real.log Y * a) * Real.log Y := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hall hl.le).trans_eq (by
      rw [add_mul, mul_assoc, ← sq, div_mul_eq_mul_div]
      congr 1
      field_simp)

theorem complete :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
    ∀ c s : ℤ, c ≠ 0 → Even c → c.natAbs ≤ 2*Y → (s = 1 ∨ s = -1) →
      (∀ p ∈ Ioc X (2*X), Y ≤ 3*m c s p ∧ m c s p ≤ 2*Y) →
      κ * Y ≤ ((good Y X c s).card:ℝ) * Real.log Y ^ 2 := by
  obtain ⟨a,ha,hden⟩ := density
  obtain ⟨b,hb,hsv⟩ := sieve_mass
  obtain ⟨C,hC,hdis⟩ := distribution
  let κ := b*a/15
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,eventually_atTop.mp ?_⟩
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/κ)
  filter_upwards [hden,hsv,hdis,level_bounds,bad_small κ hk,ht,eventually_ge_atTop 100]
    with Y hd hv he hl hbad hlog hy X hx h2 c s hc hce hcy hs hm
  have h0 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have h := total hy hx h2 hce hs hm hb hl (hd _ h0 hcy) (hv c hce) (he X hx h2 c s hs hm)
  have hL : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hcost : C*Y/Real.log Y ≤ κ * Y := by
    apply (div_le_iff₀ hL).mpr
    have hc' : C ≤ Real.log Y * κ := (div_le_iff₀ hk).mp hlog
    exact (mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ Y)).trans_eq (by ring)
  have hmain : 3 * (κ * Y) ≤ X*b*a := by
    have hxy : (Y:ℝ) ≤ 5*X := by exact_mod_cast hx
    unfold κ
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_pos hb ha).le]
  linarith only [hmain,h,hbad,hcost]
end
end MShift

theorem Conjectures.Goldbach.MovingShiftSimpleBandRoughCofactor : (by
  classical
  exact
    ∃ κ : ℝ, 0 < κ ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,

    ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
    ∀ c s : ℤ, c ≠ 0 → Even c → c.natAbs ≤ 2*Y → (s = 1 ∨ s = -1) →
    let I := Finset.Ioc X (2*X)
    let m := fun p : ℕ => (c+s*(p:ℤ)).toNat
    (∀ p ∈ I, Y ≤ 3*m p ∧ m p ≤ 2*Y) →
    let P := I.filter Nat.Prime

    let S := P.filter fun p => ∃ r q : ℕ, Nat.Prime r ∧ ¬ r ∣ c.natAbs ∧
      r^24 ≤ Y ∧ Y ≤ r^42 ∧ m p = r*q ∧ r^20 ≤ q ∧ Squarefree q ∧
      1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 4 ∧
      ∀ l ∈ q.primeFactors, Y^11 ≤ l^50
    κ * Y ≤ (S.card : ℝ) * Real.log Y ^ 2) := by
  exact MShift.complete
