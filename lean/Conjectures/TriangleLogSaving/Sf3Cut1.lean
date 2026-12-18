import Mathlib

/- Split the squarefree count using the maximal r with r squared dividing n.
Then separate the finite and infinite parts of the Mobius series at s=2. -/
namespace CutMob
noncomputable section
open Finset ArithmeticFunction

def mu (n : ℕ) : ℝ := (moebius n:ℝ)

def f (n : ℕ) : ℝ := if 1 ≤ n then mu n / (n:ℝ)^2 else 0

lemma sum_mu : HasSum f (6/Real.pi^2) := by
  let s := ((2:ℕ):ℂ)
  have hs : 1 < s.re := by norm_num [s]
  have hf : (fun n => (f n:ℂ)) = LSeries.term (fun n => (moebius n:ℂ)) s := by
    funext n
    by_cases hn : n = 0
    · simp [hn,f,LSeries.term]
    · simp only [f,mu,show 1 ≤ n by omega,ite_true,LSeries.term_of_ne_zero hn,s,
        Complex.cpow_natCast]
      push_cast
      rfl
  have h1 : LSeries 1 s = ((Real.pi^2 / 6:ℝ):ℂ) := by
    refine HasSum.tsum_eq (Complex.hasSum_ofReal.mpr hasSum_zeta_two |>.congr_fun ?_)
    intro n
    by_cases hn : n = 0
    · simp [hn,LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn,s,Complex.cpow_natCast,Pi.one_apply]
      push_cast
      rfl
  have hm := LSeries_one_mul_Lseries_moebius hs
  rw [h1] at hm
  have hs' : Summable (LSeries.term (fun n => (moebius n:ℂ)) s) :=
    LSeriesSummable_moebius_iff.mpr hs
  apply Complex.hasSum_ofReal.mp
  rw [hf]
  have he : LSeries (fun n => (moebius n:ℂ)) s = ((6 / Real.pi^2:ℝ):ℂ) := by
    apply mul_left_cancel₀ (by exact_mod_cast (show Real.pi^2 / 6 ≠ 0 by positivity) :
      ((Real.pi^2 / 6:ℝ):ℂ) ≠ 0)
    rw [hm,← Complex.ofReal_mul, div_mul_div_comm]
    have hπ := Real.pi_pos
    field_simp
    simp
  exact he ▸ hs'.hasSum

lemma tail (B : ℕ) : (∑ r ∈ Icc 1 B, mu r / (r:ℝ)^2) +
    (∑' r : ℕ, if B < r then mu r / (r:ℝ)^2 else 0) = 6 / Real.pi^2 := by
  let p (r : ℕ) := if r ∈ Icc 1 B then f r else 0
  have he : HasSum p (∑ r ∈ Icc 1 B, mu r / (r:ℝ)^2) := by
    have heq : (∑ r ∈ Icc 1 B, mu r / (r:ℝ)^2) = ∑ r ∈ Icc 1 B, p r := by
      apply sum_congr rfl
      intro i hi
      simp only [p,hi,ite_true,f,(mem_Icc.mp hi).1]
    rw [heq]
    exact hasSum_sum_of_ne_finset_zero (fun _ hr => ite_eq_right hr)
  have ht := (sum_mu.sub he).tsum_eq
  have heq : (fun r => f r - p r) = fun r => if B < r then mu r / (r:ℝ)^2 else 0 := by
    funext r
    unfold p f
    simp only [mem_Icc]
    split_ifs <;> first | omega | ring
  change (∑' r, (f r - p r)) = _ at ht
  rw [heq] at ht
  rw [ht]
  ring

end
end CutMob

namespace CutMob
open Finset ArithmeticFunction

private lemma sq_lcm {n r s : ℕ} (hn : 0 < n) (hr : r^2 ∣ n) (hs : s^2 ∣ n) :
    Nat.lcm r s ^ 2 ∣ n := by
  have hr' : r ≠ 0 := by intro h;simp [h,hn.ne'] at hr
  have hs' : s ≠ 0 := by intro h;simp [h,hn.ne'] at hs
  have hm := Nat.lcm_pos (Nat.pos_of_ne_zero hr') (Nat.pos_of_ne_zero hs')
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm.ne') hn.ne',Nat.factorization_pow,
    Nat.factorization_lcm hr' hs']
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr') hn.ne',Nat.factorization_pow] at hr
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hs') hn.ne',Nat.factorization_pow] at hs
  intro p
  specialize hr p
  specialize hs p
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.sup_apply] at hr hs ⊢
  rcases le_total (r.factorization p) (s.factorization p) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma mob_sq {n B : ℕ} (hn : 0 < n)
    (hB : ∀ r : ℕ, r^2 ∣ n → r ≤ B) :
    (moebius n:ℝ)^2 =
      ∑ r ∈ Icc 1 B, (moebius r:ℝ) * (if r^2 ∣ n then 1 else 0) := by
  let U := (Icc 1 B).filter (fun r => r^2 ∣ n)
  have hu (r : ℕ) : r ∈ U ↔ r^2 ∣ n := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    have hr : r ≠ 0 := by intro hr;simp [hr,hn.ne'] at h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr,hB _ h⟩,h⟩
  have hu1 : U.Nonempty := ⟨1,(hu 1).mpr (by simp)⟩
  let M := U.max' hu1
  have hm : M^2 ∣ n := (hu M).mp (max'_mem U hu1)
  have hm' : M ≠ 0 := by intro h;simp [h, hn.ne'] at hm
  have hd : U = M.divisors := by
    ext r
    rw [hu,Nat.mem_divisors,and_iff_left hm']
    refine ⟨fun hr => ?_, fun hr => (pow_dvd_pow_of_dvd hr 2).trans hm⟩
    have hl : Nat.lcm r M ≤ M :=
      le_max' U _ ((hu _).mpr (sq_lcm hn hr hm))
    have hh : M ≤ Nat.lcm r M :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by
        intro h
        have hg := sq_lcm hn hr hm
        simp [h,hn.ne'] at hg)) (Nat.dvd_lcm_right r M)
    have h := Nat.dvd_lcm_left r M
    rwa [le_antisymm hl hh] at h
  have he : Squarefree n ↔ M = 1 := by
    refine ⟨fun h => Nat.isUnit_iff.mp (h M (by simpa only [sq] using hm)),?_⟩
    intro h k hk
    have hmem := (hu k).mpr (by simpa only [sq] using hk)
    rw [hd,h] at hmem
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp hmem).1)
  have hsum : (∑ i ∈ M.divisors, moebius i) = if M = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  calc
    _ = (((moebius n)^2:ℤ):ℝ) := by push_cast;rfl
    _ = (((∑ i ∈ M.divisors, moebius i):ℤ):ℝ) := by simp only [moebius_sq,he,hsum]
    _ = _ := by
      rw [← hd,Int.cast_sum]
      simp only [U,sum_filter,mul_ite,mul_one,mul_zero]
end CutMob

namespace CutMob
noncomputable section
open Finset

private lemma count_le (X : ℝ) (hX : 0 ≤ X) (r : ℕ) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, if r^2 ∣ n then (1:ℝ) else 0) =
    (⌊X / (r:ℝ)^2⌋ : ℝ) := by
  have hset : (Ioc 0 ⌊X⌋₊).filter (fun n => r^2 ∣ n) =
      (range ⌊X⌋₊.succ).filter (fun n => n ≠ 0 ∧ r^2 ∣ n) := by
    ext n
    simp only [mem_filter,mem_Ioc,mem_range]
    omega
  rw [sum_boole,hset,Nat.card_multiples',← Nat.floor_div_natCast,Nat.cast_pow,
    ← Int.floor_toNat,← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]

private lemma count_between (x u : ℝ) (hx : 0 ≤ x) (hu : 0 < u) (r : ℕ) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, if r^2 ∣ n then (1:ℝ) else 0) =
      (⌊(x+u) / (r:ℝ)^2⌋ : ℝ) - (⌊x / (r:ℝ)^2⌋ : ℝ) := by
  rw [← count_le (x+u) (by linarith),← count_le x hx, eq_sub_iff_add_eq, add_comm]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono (by linarith))

def cnt (x u : ℝ) (r : ℕ) :=
    mu r * ((⌊(x+u) / (r:ℝ)^2⌋ : ℝ) - (⌊x / (r:ℝ)^2⌋ : ℝ))

lemma count (x u : ℝ) (hx : 0 ≤ x) (hu : 0 < u) (B : ℕ)
    (hB : ⌊Real.sqrt (x+u)⌋₊ ≤ B) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, mu n ^ 2) = ∑ r ∈ Icc 1 B, cnt x u r := by
  have hsum (n : ℕ) (hn : n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊) :
      mu n ^ 2 = ∑ r ∈ Icc 1 B, mu r * (if r^2 ∣ n then 1 else 0) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hp : 0 < n := by omega
    apply mob_sq hp
    intro r hr
    apply le_trans _ hB
    apply Nat.le_floor
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hle : (r:ℝ)^2 ≤ (⌊x+u⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_of_dvd hp hr).trans h2
    exact hle.trans (Nat.floor_le (by positivity))
  rw [sum_congr rfl hsum,sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← mul_sum,count_between x u hx hu,cnt]
end
end CutMob

namespace CutMob
noncomputable section
open Finset

lemma finish (x u : ℝ) (hx : 0 ≤ x) (hu : 0 < u) (B : ℕ) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, mu n ^ 2) - 6*u/Real.pi^2 -
    (∑ r ∈ Icc 1 B, mu r * ((⌊(x+u)/(r:ℝ)^2⌋:ℝ)-(⌊x/(r:ℝ)^2⌋:ℝ)-u/(r:ℝ)^2)) =
    (∑ r ∈ Ioc B ⌊Real.sqrt (x+u)⌋₊, cnt x u r) -
      u * (∑' r : ℕ, if B < r then mu r / (r:ℝ)^2 else 0) := by
  let N := ⌊Real.sqrt (x+u)⌋₊
  have hloc : (∑ r ∈ Icc 1 B, mu r * ((⌊(x+u)/(r:ℝ)^2⌋:ℝ)-(⌊x/(r:ℝ)^2⌋:ℝ)-u/(r:ℝ)^2)) =
      (∑ r ∈ Icc 1 B, cnt x u r) - u * ∑ r ∈ Icc 1 B, mu r / (r:ℝ)^2 := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    unfold cnt
    ring
  have hC : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, mu n ^ 2) =
      (∑ r ∈ Icc 1 B, cnt x u r) + ∑ r ∈ Ioc B N, cnt x u r := by
    rcases le_total B N with h|h
    · have heq (L : ℕ) : Icc 1 L = Ioc 0 L := by
        ext r
        simp only [mem_Icc,mem_Ioc]
        omega
      rw [count x u hx hu N le_rfl,heq,heq, sum_Ioc_consecutive _ (Nat.zero_le B) h]
    · rw [count x u hx hu B h,Ioc_eq_empty_of_le h,sum_empty,add_zero]
  rw [hloc,hC,show 6*u / Real.pi^2 = u * (6 / Real.pi^2) by ring, ← tail B]
  ring

end
end CutMob

theorem Conjectures.TriangleLogSaving.Sf3Cut1 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r : ℝ)
let S : ℝ → ℝ → ℝ → ℝ := fun R x u =>
  ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, μ r *
    ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)
∀ (x u R : ℝ), 0 ≤ x → 0 < u → 1 ≤ R →
  Summable (fun r : ℕ => if 1 ≤ r then μ r / (r : ℝ) ^ 2 else 0) ∧
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (μ n) ^ 2) =
    ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (x + u)⌋₊, μ r *
      ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ)) ∧
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (μ n) ^ 2) - 6 * u / Real.pi ^ 2 - S R x u =
    (∑ r ∈ Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊Real.sqrt (x + u)⌋₊, μ r *
      ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ))) -
    u * (∑' r : ℕ, if ⌊Real.sqrt R⌋₊ < r then μ r / (r : ℝ) ^ 2 else 0)) := by
  intro μ S x u R hx hu _
  refine ⟨CutMob.sum_mu.summable, CutMob.count x u hx hu _ le_rfl, ?_⟩
  exact CutMob.finish x u hx hu ⌊Real.sqrt R⌋₊
