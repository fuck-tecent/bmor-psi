import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFinish
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuCombine
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

section PsDefsScope

/- Fixed even shifts. Mesh and singular factor conventions adapted from
   Goldbach-Proofs contributors (Apache-2.0), WuChen, revision
   179912877bbcea1146409ff2eb00f3fa9d2e7521. -/
noncomputable section
namespace PS
open Finset WangSieve Dyadic2k.RI
open WuChen (hits)
open ArithmeticFunction (vonMangoldt)
open scoped Classical

def a : ℝ := 249850 / 1000000
def b : ℝ := 169898 / 1000000
def D : ℝ := 624625 / 1000000
def h : ℝ := 1 / 20000
def ξ : ℝ := 9994 / 10000
def ix (n : ℕ) : ℕ := 50*(n+1)-1
def cut (N : ℕ) := ⌊(N : ℝ)^(99999/100000 : ℝ)⌋₊
def dom (N : ℕ) := Ioc (cut N) N
def Special (k N : ℕ) : Prop := ∃ l : ℕ, l.Prime ∧ N = 2*k*l
def term (N m : ℕ) : ℝ :=
  sieveSetIndicator (primeSet b N) m * (1 - hits (band b a N) m / 2)
def signed (k N : ℕ) : ℝ := ∑ n ∈ dom N, vonMangoldt n * term N (n - 2*k)
def weighted (k N : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ dom N, vonMangoldt n * divisorSum w (n - 2*k)
def closePairs (k n N : ℕ) : ℝ :=
  ∑ m ∈ dom N, vonMangoldt m * sieveSetIndicator (primeSet h N) (m-2*k) *
    (∑ i ∈ WuChen.Mesh.cells n h a,
      hits (band (WuChen.Mesh.bot n i) (WuChen.Mesh.top n i) N) (m-2*k) *
       (hits (band (WuChen.Mesh.bot n i) (WuChen.Mesh.top n i) N) (m-2*k) - 1))
def pairs (k N : ℕ) := (Icc 2 N).filter (fun p => p.Prime ∧ (p+2*k).Prime)
def boxSide (s N i : ℕ) : Finset ℕ :=
  (Icc 2 N).filter (fun p => p.Prime ∧ (N:ℝ)^b < p ∧ (i < s → (p:ℝ) ≤ (N:ℝ)^a))
def pool (r s N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun i : Fin r => boxSide s N i.val)).filter (fun v => ∏ i, v i ≤ N)
def switched (r s k N : ℕ) : Finset (Fin r → ℕ) :=
  (pool r s N).filter fun v => Nat.Prime ((∏ i, v i) + 2*k)
def correction (k N : ℕ) : ℝ :=
  ((switched 4 3 k N).card:ℝ) / 12 + ((switched 5 0 k N).card:ℝ) / 80
def eligible (k N m : ℕ) : Prop :=
  m ≤ N ∧ Nat.Prime (m+2*k) ∧ m.Coprime N ∧ Squarefree m ∧ (N:ℝ)^(4*a) < m
end PS
end

end PsDefsScope

section PsCountScope

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, tazocin, WuCombine.lean,
revision 179912877bbcea1146409ff2eb00f3fa9d2e7521. The complementary
variable is now n - 2*k. We translate the large-square exceptions and
remove multiples of the auxiliary prime before charging positive deficits.
-/

noncomputable section
namespace PS

open Finset Filter WangSieve Dyadic2k.RI
open WuChen (hits)
open WuChen.Combine (discarded)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

namespace Count

private def t : ℝ := 99999/100000

private def bad (N l : ℕ) : Finset ℕ :=
  discarded t N ∪ (discarded t N).image (fun i => N-i) ∪
    (discarded t N).image (fun i => l*i)

private lemma bad_card (N l : ℕ) :
    ((bad N l).card : ℝ) ≤ 3 * (discarded t N).card := by
  have hu : (bad N l).card ≤ (discarded t N).card + (discarded t N).card +
      (discarded t N).card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  have hr := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hr
  linarith only [hr]

private lemma small {N i : ℕ} (hi : i ≤ cut N) : i ∈ discarded t N :=
  mem_union_left _ (mem_union_left _ (mem_range.mpr (Nat.lt_succ_iff.mpr hi)))

private lemma hits_six {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hl : m < N) :
    hits (band b a N) m ≤ 6 := by
  let S := (band b a N).filter (fun q => q ∣ m)
  have hs : S ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨hq', hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(band_mem.mp hq').1, hd, hm.ne'⟩
  have hd : S.prod id ∣ m :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hu : (N : ℝ) ^ (b * (S.card : ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg N), ← prod_const]
    refine le_trans (prod_le_prod₀ (g := fun q : ℕ => (q : ℝ)) (fun _ _ => by positivity)
      (fun _ hq => (band_mem.mp (mem_filter.mp hq).1).2.2.2.1.le)) ?_
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd hm hd).trans hl.le)
  change (S.card : ℝ) ≤ 6
  by_contra! hc
  have hn : 6 < S.card := by exact_mod_cast hc
  have hr : (7 : ℝ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt hn
  have hpow : (1 : ℝ) < b * (S.card : ℝ) := by unfold b; linarith only [hr]
  exact (not_lt_of_ge hu) ((Real.rpow_one (N : ℝ)).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt h1 hpow))

private lemma term_lower {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hl : m < N) :
    -2 ≤ term N m := by
  have hh := hits_six hN hm hl
  unfold term sieveSetIndicator
  split
  · rw [one_mul]
    linarith only [hh]
  rw [zero_mul]
  norm_num

private lemma coprime {k N l m : ℕ} (hcut : 2*k ≤ cut N)
    (hl : l.Prime) (he : N = 2*k*l) (hm : m ≤ N) (hpos : 0 < m)
    (hp : (m+2*k).Prime) (hb : m ∉ bad N l) : m.Coprime N := by
  have h₁ : m.Coprime (2*k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd := Nat.gcd_dvd_right m (2*k)
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_add (Nat.gcd_dvd_left _ _) hd) with h | h
    · exact h
    rw [h] at hd
    have hle := Nat.le_of_dvd (show 0 < 2*k by
      have : 0 < N := hpos.trans_le hm
      rw [he] at this
      exact Nat.pos_of_mul_pos_right this) hd
    omega
  have h₂ : ¬ l ∣ m := by
    rintro ⟨i, hi⟩
    have hi' : i ≤ 2*k := by
      apply Nat.le_of_mul_le_mul_left _ hl.pos
      rw [← hi, mul_comm, ← he]
      exact hm
    exact hb (mem_union_right _ (mem_image.mpr ⟨i, small (hi'.trans hcut), hi.symm⟩))
  rw [he, Nat.coprime_mul_iff_right]
  exact ⟨h₁, (hl.coprime_iff_not_dvd.mpr h₂).symm⟩

private lemma squarefree {N m l : ℕ} (hN : 1 < N) (he : 2 ∣ N)
    (hm : m ≤ N) (hpos : 0 < m) (hc : m.Coprime N) (hb : m ∉ bad N l)
    (hs : ∀ q ∈ primeSet b N, ¬q ∣ m) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdiv
  have hd := dvd_trans (dvd_mul_right q q) hdiv
  have hnd : ¬ q ∣ N := fun h => hq.not_dvd_one (by
    simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hd h)
  have ho := hq.odd_of_ne_two (fun h => hnd (h.symm ▸ he))
  have hlarge : (N : ℝ)^b < q :=
    lt_of_not_ge fun h => hs q (primeSet_mem.mpr ⟨hq, ho, hnd, h⟩) hd
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hsq : N-m ∈ ChenMass.squareCost N := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr ⟨q, ?_, ?_⟩⟩
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [b] : (1:ℝ)/10 ≤ b)).trans
        hlarge.le
    · simpa only [Nat.sub_sub_self hm, sq] using hdiv
  exact hb (mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨N-m, mem_union_right _ hsq, Nat.sub_sub_self hm⟩)))

private def deficit (N m : ℕ) : ℝ := (if m.Prime then (1:ℝ) else 0) - term N m

private def fee (k N m : ℕ) : ℝ :=
  if eligible k N m ∧ 0 < deficit N m then deficit N m else 0

private lemma fee_nonneg (k N m : ℕ) : 0 ≤ fee k N m := by
  unfold fee
  split
  next h => exact h.2.le
  exact le_rfl

private lemma fee_covers {k N l m : ℕ} (hN : 1 < N) (hcut : 2*k ≤ cut N)
    (hl : l.Prime) (he : N = 2*k*l) (hm : m ≤ N) (hpos : 0 < m)
    (hp : (m+2*k).Prime) (hb : m ∉ bad N l) : deficit N m ≤ fee k N m := by
  by_cases hd : 0 < deficit N m
  · have hc := coprime hcut hl he hm hpos hp hb
    have hsq : Squarefree m := by
      by_cases hp' : m.Prime
      · exact hp'.squarefree
      refine squarefree hN (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 k) l)
        hm hpos hc hb ?_
      intro q hq hqm
      have hfail : ¬ ∀ p ∈ primeSet b N, ¬ p ∣ m := fun hh => hh q hq hqm
      simp only [deficit, ite_eq_right hp', term, sieveSetIndicator, ite_eq_right hfail, zero_mul,
        sub_zero, lt_self_iff_false] at hd
    have hlarge : (N : ℝ)^t < m := by
      refine lt_of_not_ge fun h => hb (mem_union_left _ (mem_union_left _ (small ?_)))
      exact (Nat.le_floor_iff (by positivity)).mpr h
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
    have he' : eligible k N m := ⟨hm, hp, hc, hsq, (Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num [a,t] : 4*a ≤ t)).trans_lt hlarge⟩
    rw [fee, ite_eq_left ⟨he',hd⟩]
  exact (le_of_not_gt hd).trans (fee_nonneg k N m)

private def charge (k N l n : ℕ) : ℝ :=
  Real.log N * (fee k N (n-2*k) + if n-2*k ∈ bad N l then 3 else 0)
    + 2 * (if ¬n.Prime then vonMangoldt n else 0)

private lemma pointwise {k N l n : ℕ} (hk : 1 ≤ k) (hN : 1 < N) (hcut : 2*k ≤ cut N)
    (hl : l.Prime) (he : N = 2*k*l) (hn : n ∈ dom N) :
    (if n.Prime ∧ (n-2*k).Prime then t * Real.log N else 0) ≤
      vonMangoldt n * term N (n-2*k) + charge k N l n := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
  have hpos : 0 < n-2*k := by omega
  have hlt : n-2*k < N := by omega
  have hlower := mul_le_mul_of_nonneg_left (term_lower hN hpos hlt)
    (vonMangoldt_nonneg (n := n))
  have hlog := Real.log_natCast_nonneg N
  have hf := fee_nonneg k N (n-2*k)
  unfold charge
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp] at hlower ⊢
    rw [ite_eq_right (not_not.mpr hp)]
    have hlogn := Real.log_natCast_nonneg n
    have hlog' := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (Nat.cast_le (α := ℝ) |>.mpr hhi)
    have hbase : t * Real.log N ≤ Real.log n := by
      have h0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [← Real.log_rpow h0]
      have hlarge : (N : ℝ)^t < n :=
        lt_of_not_ge (fun h => hlo.not_ge ((Nat.le_floor_iff (by positivity)).mpr h))
      exact Real.log_le_log (by positivity) hlarge.le
    have hmax : (if n.Prime ∧ (n-2*k).Prime then t * Real.log N else 0) ≤
        Real.log n * (if (n-2*k).Prime then (1:ℝ) else 0) := by
      by_cases hm : (n-2*k).Prime
      · rw [ite_eq_left ⟨hp,hm⟩, ite_eq_left hm, mul_one]
        exact hbase
      rw [ite_eq_right (show ¬(n.Prime ∧ (n-2*k).Prime) from fun h => hm h.2),
        ite_eq_right hm, mul_zero]
    refine hmax.trans ?_
    by_cases hb : n-2*k ∈ bad N l
    · rw [ite_eq_left hb]
      have hu : (if (n-2*k).Prime then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
      linarith only [mul_le_mul_of_nonneg_left hu hlogn, hlower, hlog', mul_nonneg hlog hf]
    rw [ite_eq_right hb]
    have hp' : (n-2*k+2*k).Prime := by rw [Nat.sub_add_cancel (by omega)]; exact hp
    have hpaid := fee_covers hN hcut hl he hlt.le hpos hp' hb
    unfold deficit at hpaid
    linarith only [mul_le_mul_of_nonneg_left hpaid hlogn, mul_le_mul_of_nonneg_right hlog' hf]
  rw [ite_eq_right (show ¬(n.Prime ∧ (n-2*k).Prime) from fun h => hp h.1), ite_eq_left hp]
  have hcharge : 0 ≤ Real.log N * (fee k N (n-2*k) + if n-2*k ∈ bad N l then 3 else 0) := by
    split <;> positivity
  linarith only [hlower,hcharge]

private lemma inj {k N : ℕ} (hcut : 2*k ≤ cut N) :
    Set.InjOn (fun n : ℕ => n-2*k) ↑(dom N) := by
  intro n hn m hm he
  have hn' := (mem_Ioc.mp hn).1
  have hm' := (mem_Ioc.mp hm).1
  dsimp at he
  omega

private lemma sum_fee {k N : ℕ} (hcut : 2*k ≤ cut N)
    (hpen : ∀ s : Finset ℕ, (∀ m ∈ s, eligible k N m) →
      (∑ m ∈ s, ((if m.Prime then (1:ℝ) else 0) - term N m)) ≤ correction k N) :
    (∑ n ∈ dom N, fee k N (n-2*k)) ≤ correction k N := by
  rw [← sum_image (inj hcut)]
  unfold fee
  rw [← sum_filter]
  exact hpen _ (fun _ h => (mem_filter.mp h).2.1)

private theorem nonprime_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ dom N, if ¬n.Prime then vonMangoldt n else 0) ≤
      2 * Real.sqrt N * Real.log N := by
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · intro n hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₂⟩, hp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

private lemma sum_charge {k N : ℕ} (l : ℕ) (hN : 1 < N) (hcut : 2*k ≤ cut N)
    (hpen : ∀ s : Finset ℕ, (∀ m ∈ s, eligible k N m) →
      (∑ m ∈ s, ((if m.Prime then (1:ℝ) else 0) - term N m)) ≤ correction k N) :
    (∑ n ∈ dom N, charge k N l n) ≤ Real.log N *
      (correction k N + (9 * (discarded t N).card + 4 * Real.sqrt N)) := by
  have hbad : (∑ n ∈ dom N, if n-2*k ∈ bad N l then (3 : ℝ) else 0) ≤
      9 * (discarded t N).card := by
    rw [← sum_image (f := fun m => if m ∈ bad N l then (3 : ℝ) else 0) (inj hcut),
      ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine le_trans (b := 3 * ((bad N l).card : ℝ)) ?_ (by linarith only [bad_card N l])
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by norm_num)
    exact fun _ h => (mem_filter.mp h).2
  have hs := mul_le_mul_of_nonneg_left (add_le_add (sum_fee hcut hpen) hbad)
    (Real.log_natCast_nonneg N)
  have h2 := nonprime_sum (by omega : 0 < N)
  unfold charge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  linarith only [hs,h2]

private theorem weighted_compare {k N l : ℕ} (hk : 1 ≤ k) (hN : 1 < N)
    (hcut : 2*k ≤ cut N) (hl : l.Prime) (he : N = 2*k*l)
    (hpen : ∀ s : Finset ℕ, (∀ m ∈ s, eligible k N m) →
      (∑ m ∈ s, ((if m.Prime then (1:ℝ) else 0) - term N m)) ≤ correction k N) :
    ((pairs k (N-2*k)).card : ℝ) * (t * Real.log N) ≤
      signed k N + Real.log N *
        (correction k N + 4 * (3 * (discarded t N).card + 6 * Real.sqrt N)) := by
  let S := (dom N).filter (fun n => n.Prime ∧ (n-2*k).Prime)
  have hsum : (S.card : ℝ) * (t * Real.log N) ≤ signed k N + ∑ n ∈ dom N, charge k N l n := by
    unfold S signed
    rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    exact sum_le_sum fun _ hn => pointwise hk hN hcut hl he hn
  have hcard : ((pairs k (N-2*k)).card : ℝ) ≤ (S.card : ℝ) + (discarded t N).card := by
    have hs : pairs k (N-2*k) ⊆ S.image (fun n => n-2*k) ∪ discarded t N := by
      intro m hm
      obtain ⟨hx,hp,hq⟩ := mem_filter.mp hm
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      by_cases ha : m+2*k ≤ cut N
      · exact mem_union_right _ (small (by omega))
      have hh : m+2*k-2*k = m := by omega
      refine mem_union_left _ (mem_image.mpr ⟨m+2*k, ?_, hh⟩)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hq, hh.symm ▸ hp⟩
    exact_mod_cast (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl))
  have hlog := Real.log_natCast_nonneg N
  have hc := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num [t] : 0 ≤ t) hlog)
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hlog (by norm_num [t] : t ≤ 1))
    (Nat.cast_nonneg (α := ℝ) (discarded t N).card)
  linarith only [hc, hu, hsum, sum_charge l hN hcut hpen,
    mul_nonneg hlog (Real.sqrt_nonneg N),
    mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) (discarded t N).card)]

end Count

open PS.Count in
theorem count_bound (k : ℕ) (hk : 1 ≤ k)
    (hpen : ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, (∀ m ∈ s, eligible k N m) →
      (∑ m ∈ s, ((if m.Prime then (1:ℝ) else 0) - term N m)) ≤ correction k N)
    (hmain : ∀ᶠ N : ℕ in atTop, Special k N → signed k N ≤ 6.294 * base N)
    (hsw : ∀ᶠ N : ℕ in atTop, Special k N → correction k N ≤ 0.1116 * H N) :
    ∀ᶠ N : ℕ in atTop, Special k N → ((pairs k (N-2*k)).card : ℝ) ≤ 6.4059 * H N := by
  let ε := (t * 6.4059 - (6.294 + 0.1116)) / 4
  have hε : 0 < ε := by norm_num [ε,t]
  have ht0 : 0 < t := by norm_num [t]
  have hr := (tendsto_rpow_atTop ht0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hloss := WuChen.Combine.loss_small (by norm_num [t] : 19/20 ≤ t)
    (by norm_num [t] : t < 1) hε
  filter_upwards [hpen, hmain, hsw, hloss, hr.eventually_ge_atTop ((2*k:ℕ) : ℝ),
    eventually_gt_atTop 1] with N hp hm hs hL h2 hN hspec
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hcut : 2*k ≤ cut N := (Nat.le_floor_iff (by positivity)).mpr h2
  specialize hm hspec
  specialize hs hspec
  obtain ⟨l,hl,he⟩ := hspec
  rw [base_eq hN] at hm
  apply le_of_mul_le_mul_right _ (mul_pos ht0 hlog)
  refine (weighted_compare hk hN hcut hl he hp).trans ?_
  refine (add_le_add hm (mul_le_mul_of_nonneg_left
    (add_le_add hs (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4))) hlog.le)).trans ?_
  unfold ε
  exact le_of_eq (by ring)

end PS
end

end PsCountScope

section PsEdgeScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin, WuMesh.lean,
179912877bbcea1146409ff2eb00f3fa9d2e7521. Restrict the mesh to indices
whose scales are multiples of one million for the shifted endpoints.
-/
noncomputable section
namespace PS
open Filter WuChen.Mesh

private theorem million_edge (n j : ℕ) : Edge (ix n) ((j:ℝ) / 1000000) := by
  refine ⟨j*(n+1),?_⟩
  unfold top step scale
  rw [show ix n + 1 = 50*(n+1) by unfold ix; omega]
  push_cast
  field_simp
  ring

theorem edge_h (n : ℕ) : Edge (ix n) h := by
  convert million_edge n 50 using 1
  norm_num [h]

theorem edge_a (n : ℕ) : Edge (ix n) a := by
  simpa only [a,Nat.cast_ofNat] using million_edge n 249850

theorem edge_b (n : ℕ) : Edge (ix n) b := by
  simpa only [b,Nat.cast_ofNat] using million_edge n 169898

theorem ix_tendsto : Tendsto ix atTop atTop :=
  tendsto_atTop_mono (f := fun i : ℕ => i)
    (fun i => by change i ≤ ix i; unfold ix; omega) tendsto_id

end PS
end

end PsEdgeScope

section PsFinishScope

/-!
The comparison with finite Euler products and the prime-counting
normalization adapt WuFinish.lean and WuPoolFinalPrime.lean,
Goldbach-Proofs contributors, tazocin, revision
179912877bbcea1146409ff2eb00f3fa9d2e7521, Apache-2.0.
Here the auxiliary endpoint is a multiple of the fixed shift by one
large prime. We compare the two endpoint sizes and remove this one
extra prime from the divisor correction.
-/
noncomputable section
open Finset Filter
open WuChen (finiteTwin finiteDiv finiteDiv_one finiteTwin_nonneg)
open scoped Classical
namespace PS
namespace Endpoint

private theorem prime_near :
    ∀ᶠ y : ℝ in atTop, ∃ l : ℕ, l.Prime ∧ y < l ∧ (l:ℝ) ≤ 1.000004 * y := by
  have hden : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    exact (div_pos (zero_lt_one.trans hy) (Real.log_pos hy)).ne'
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  have ht : Tendsto (fun y : ℝ => 1.000004*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hlim.eventually_lt_const (by norm_num : (1:ℝ) < 1.000001),
    ht.eventually (hlim.eventually_const_lt (by norm_num : (0.999999:ℝ) < 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (1000000 * Real.log 1.000004)]
    with y hy h₁ h₂ hlog
  have hy₀ := zero_lt_one.trans hy
  have ht₁ : 1 < 1.000004*y := by linarith only [hy]
  have hl := Real.log_pos hy
  have hl' := Real.log_pos ht₁
  have hcmp : (Nat.primeCounting ⌊y⌋₊ : ℝ) <
      (Nat.primeCounting ⌊1.000004*y⌋₊ : ℝ) := by
    refine ((div_lt_iff₀ (div_pos hy₀ hl)).mp h₁).trans ?_
    refine lt_trans ?_ ((lt_div_iff₀ (div_pos (zero_lt_one.trans ht₁) hl')).mp h₂)
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hl hl']
    rw [Real.log_mul (by norm_num) hy₀.ne']
    linarith only [mul_le_mul_of_nonneg_right hlog hy₀.le, mul_pos hy₀ hl]
  have hcard : (Nat.primesLE ⌊y⌋₊).card < (Nat.primesLE ⌊1.000004*y⌋₊).card := by
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_lt.mp hcmp
  obtain ⟨l,hl₁,hl₂⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hl₁
  refine ⟨l,hp,lt_of_not_ge (fun h => hl₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hp⟩)),?_⟩
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

private theorem choose_endpoint {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ x : ℝ in atTop, ∃ l : ℕ, l.Prime ∧ 2*k < l ∧ 200002 ≤ l ∧
      x + (2*k:ℕ) ≤ ((2*k*l:ℕ):ℝ) ∧ ((2*k*l:ℕ):ℝ) ≤ 1.000005*x := by
  let d : ℝ := ((2*k:ℕ):ℝ)
  have hd : 0 < d := by
    unfold d
    exact_mod_cast (show 0 < 2*k by omega)
  have ht : Tendsto (fun x : ℝ => (x+d)/d) atTop atTop :=
    (tendsto_atTop_add_const_right atTop d tendsto_id).atTop_div_const hd
  filter_upwards [ht.eventually prime_near,ht.eventually_ge_atTop d,
    ht.eventually_ge_atTop 200002,eventually_ge_atTop (10000000*d)]
    with x hp hkx hlx hx
  obtain ⟨l,hl,h₁,h₂⟩ := hp
  have h₃ : d < l := hkx.trans_lt h₁
  have h₄ : (200002:ℝ) ≤ l := hlx.trans h₁.le
  refine ⟨l,hl,Nat.cast_lt.mp h₃,by exact_mod_cast h₄,?_,?_⟩
  · rw [Nat.cast_mul (2*k) l, mul_comm ((2*k:ℕ):ℝ) (l:ℝ)]
    exact ((div_lt_iff₀ hd).mp h₁).le
  · rw [Nat.cast_mul (2*k) l, mul_comm ((2*k:ℕ):ℝ) (l:ℝ)]
    have hu := mul_le_mul_of_nonneg_right h₂ hd.le
    rw [mul_assoc, div_mul_cancel₀ _ hd.ne'] at hu
    exact hu.trans (by linarith only [hx,hd])

private theorem factors {k l : ℕ} (hk : 1 ≤ k) (hl : l.Prime)
    (hlk : 2*k < l) (hl' : 200002 ≤ l) :
    WangSieve.divisorFactor (2*k*l) ≤ finiteDiv k (2*k) * 1.000005 := by
  have hd : 0 < 2*k := by omega
  have hN := Nat.mul_pos hd hl.pos
  have h₁ := Nat.le_mul_of_pos_right (2*k) hl.pos
  have h₂ := Nat.le_mul_of_pos_left l hd
  let T := (Icc 3 (2*k)).filter (fun p : ℕ => p.Prime ∧ p ∣ k)
  have he : (Icc 3 (2*k*l)).filter (fun p : ℕ => p.Prime ∧ p ∣ 2*k*l) =
      insert l T := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hpr,hpn⟩ := mem_filter.mp hp
      have hp₃ := (mem_Icc.mp hp).1
      rcases hpr.dvd_mul.mp hpn with h | h
      · have hpk : p ∣ k := (hpr.dvd_mul.mp h).resolve_left
          (fun h₂' => by have := Nat.le_of_dvd (by decide : 0 < 2) h₂'; omega)
        exact mem_insert_of_mem (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp₃,Nat.le_of_dvd hd h⟩,hpr,hpk⟩)
      · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr hl).mp h))
    · intro hp
      rcases mem_insert.mp hp with rfl | h
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₂⟩,hl,dvd_mul_left _ _⟩
      · obtain ⟨h,hpr,hpk⟩ := mem_filter.mp h
        obtain ⟨hp₃,hpu⟩ := mem_Icc.mp h
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₃,hpu.trans h₁⟩,hpr,
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk _) _⟩
  have hnot : l ∉ T := fun h => hlk.not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  have hratio : ((l:ℝ)-1) / ((l:ℝ)-2) ≤ 1.000005 := by
    have hh : (200002:ℝ) ≤ l := by exact_mod_cast hl'
    rw [div_le_iff₀ (by linarith)]
    linarith only [hh]
  rw [WuChen.divisorFactor_eq hN,finiteDiv,he,prod_insert hnot,mul_comm]
  exact mul_le_mul_of_nonneg_left hratio (zero_le_one.trans (finiteDiv_one k (2*k)))

private theorem compare {x ε : ℝ} {k N : ℕ} (hx : 4 ≤ x) (hε : 0 < ε)
    (hL : x ≤ N) (hU : (N:ℝ) ≤ 1.000005*x)
    (hd : WangSieve.divisorFactor N ≤ finiteDiv k (2*k) * 1.000005) (P : ℕ) :
    6.4059 * WangSieve.H N ≤
      (3203 / 1000 + ε) * 2 * finiteTwin P * finiteDiv k (2*k) * x / (Real.log x)^2 := by
  have ht := finiteTwin_nonneg P
  have hv := zero_le_one.trans (finiteDiv_one k (2*k))
  have hx₀ : 0 < x := by linarith only [hx]
  have hlog := Real.log_pos (by linarith only [hx] : 1 < x)
  have hm : 6.4059 * 1.000005 * 1.000005 ≤ (3203 / 1000 + ε)*2 := by
    linarith only [hε]
  have hs : WangSieve.sing N ≤ finiteTwin P * (finiteDiv k (2*k) * 1.000005) :=
    mul_le_mul (WuChen.universal_le_finite P) hd
      (zero_le_one.trans (WangSieve.divisorFactor_one N)) ht
  unfold WangSieve.H
  rw [← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (pow_le_pow_left₀ hlog.le (Real.log_le_log hx₀ hL) _)
  calc
    _ ≤ 6.4059 * (finiteTwin P * (finiteDiv k (2*k) * 1.000005) * (1.000005*x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs hU (Nat.cast_nonneg _) (by positivity))
        (by norm_num)
    _ = 6.4059 * 1.000005 * 1.000005 * (finiteTwin P * finiteDiv k (2*k) * x) := by ring
    _ ≤ (3203 / 1000 + ε)*2 * (finiteTwin P * finiteDiv k (2*k) * x) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

theorem fixed {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    (hc : ∀ᶠ N : ℕ in atTop, Special k N →
      ((pairs k (N-2*k)).card:ℝ) ≤ 6.4059 * WangSieve.H N) :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ P : ℕ, 3 ≤ P →
      ((pairs k ⌊x⌋₊).card:ℝ) ≤
        (3203 / 1000 + ε) * 2 * finiteTwin P * finiteDiv k (2*k) * x / (Real.log x)^2 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hc
  obtain ⟨y,hy⟩ := eventually_atTop.mp (choose_endpoint hk)
  refine ⟨max 4 (max y n),le_max_left _ _,fun x hx P _ => ?_⟩
  obtain ⟨h₄,hxn⟩ := max_le_iff.mp hx
  obtain ⟨hyx,hnx⟩ := max_le_iff.mp hxn
  obtain ⟨l,hl,hlk,hl',hxN,hU⟩ := hy x hyx
  let N := 2*k*l
  have hL : x ≤ (N:ℝ) := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hxN
  have hfloor : ⌊x⌋₊ + 2*k ≤ N := by
    have h : (⌊x⌋₊:ℝ) + (2*k:ℕ) ≤ N :=
      (add_le_add_left (Nat.floor_le (show 0 ≤ x by linarith)) _).trans hxN
    exact_mod_cast h
  have hsub : pairs k ⌊x⌋₊ ⊆ pairs k (N-2*k) :=
    filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((hn N (Nat.cast_le.mp (hnx.trans hL)) ⟨l,hl,rfl⟩).trans
      (compare h₄ hε hL hU (factors hk hl hlk hl') P))

end Endpoint

theorem finish (hc : ∀ k : ℕ, 1 ≤ k → ∀ᶠ N : ℕ in atTop, Special k N →
    ((pairs k (N-2*k)).card:ℝ) ≤ 6.4059 * WangSieve.H N) : (
letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ X₀ : ℝ, 4 ≤ X₀ ∧
    ∀ (x : ℝ), X₀ ≤ x →
      ∀ P : ℕ, 3 ≤ P →
        (((Finset.Icc 2 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
          (((3203 : ℝ) / 1000) + ε) * 2 *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            x / ((Real.log x) ^ 2)) ∧
(∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε →
  ∃ X₁ : ℝ, 4 ≤ X₁ ∧
    ∀ (x : ℝ), X₁ ≤ x →
      ∀ P : ℕ, 3 ≤ P →
        (((Finset.Icc 2 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p + 2 * k).Prime)).card : ℝ) ≤
          (((3203 : ℝ) / 1000) + ε) * 2 *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 (2 * k)).filter (fun p : ℕ => p.Prime ∧ (p ∣ k)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            x / ((Real.log x) ^ 2))) := by
  constructor
  · intro ε hε
    obtain ⟨X,hX,h⟩ := Endpoint.fixed (k:=1) le_rfl hε (hc 1 le_rfl)
    refine ⟨X,hX,fun x hx P hP => ?_⟩
    have hd : finiteDiv 1 (2*1) = 1 := by
      simp [finiteDiv]
    have hu := h x hx P hP
    rw [hd,mul_one] at hu
    unfold pairs finiteTwin at hu
    simp only [mul_one] at hu
    convert hu using 1 <;> congr!
  · intro k ε hk hε
    obtain ⟨X,hX,h⟩ := Endpoint.fixed hk hε (hc k hk)
    refine ⟨X,hX,fun x hx P hP => ?_⟩
    have hu := h x hx P hP
    unfold pairs finiteTwin finiteDiv at hu
    convert hu using 1 <;> congr!

end PS
end

end PsFinishScope

section PsPenaltyScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin, WuMarks.lean,
WuMultiplicities.lean and WuCombine.lean, revision
179912877bbcea1146409ff2eb00f3fa9d2e7521.
For a fixed shift we count ordered tuples of four and five distinct primes.
In the four-factor case only the three marked slots are permuted.
-/

noncomputable section
namespace PS
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical

namespace Penalty

variable {N k m r s : ℕ}

private def marks (N m : ℕ) := (band b a N).filter fun q => q ∣ m

private def fibre (r s k N m : ℕ) :=
  (switched r s k N).filter fun v => (∏ i, v i) = m

private def cost (k N m : ℕ) :=
  ((fibre 4 3 k N m).card : ℝ) / 12 + ((fibre 5 0 k N m).card : ℝ) / 80

private theorem cost_nonneg (k N m : ℕ) : 0 ≤ cost k N m := by
  unfold cost
  positivity

private theorem prime_term (hN : 1 < N) (hm : eligible k N m) (hp : m.Prime) :
    term N m = 1 := by
  have ha := (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast hN.le) (show a ≤ 4*a by norm_num [a])).trans_lt
    hm.2.2.2.2
  have he (q : ℕ) (hq : q ∈ primeSet a N) : ¬ q ∣ m := by
    intro hd
    obtain ⟨hpr,_,_,hu⟩ := primeSet_mem.mp hq
    rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd] at hu
    exact ha.not_ge hu
  have hs : ∀ q ∈ primeSet b N, ¬q ∣ m :=
    fun q hq => he q (primeSet_mono hN.le (by norm_num [a,b] : b ≤ a) hq)
  have hh : ((band b a N).filter (fun q => q ∣ m)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun q hq =>
      he q (mem_sdiff.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2
  unfold term sieveSetIndicator
  rw [ite_eq_left hs]
  simp [WuChen.hits, hh]

private def Rough (N m : ℕ) := ∀ q ∈ m.primeFactors, (N:ℝ)^b < q

private theorem rough (hN : 1 < N) (hm : eligible k N m) (hp : ¬ m.Prime)
    (hs : ∀ q ∈ primeSet b N, ¬q ∣ m) : Rough N m := by
  have hl : 1 < m := by
    have hr := (Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hN.le)
      (by norm_num [a] : 0 ≤ 4*a)).trans_lt hm.2.2.2.2
    exact_mod_cast hr
  have hn : m ≠ 2 := fun h => hp (h.symm ▸ Nat.prime_two)
  have ho := hm.2.1.odd_of_ne_two (by omega)
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hodd : Odd q := hq.odd_of_ne_two fun he =>
    Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr
      (Nat.dvd_add (he ▸ hd) (dvd_mul_right 2 k)))
  have hnd := hq.coprime_iff_not_dvd.mp (hm.2.2.1.of_dvd_left hd)
  exact lt_of_not_ge fun h => hs q (primeSet_mem.mpr ⟨hq,hodd,hnd,h⟩) hd

private theorem five_max (hN : 1 < N) (hm : eligible k N m) (hr : Rough N m) :
    m.primeFactors.card ≤ 5 := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  by_contra! hbad
  have hc : (6:ℝ) ≤ m.primeFactors.card := by exact_mod_cast Nat.succ_le_of_lt hbad
  have hl : 1 < b * m.primeFactors.card := by unfold b; linarith only [hc]
  apply (Nat.cast_le (α := ℝ) |>.mpr hm.1).not_gt
  calc
    (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ < (N:ℝ)^(b*m.primeFactors.card) := Real.rpow_lt_rpow_of_exponent_lt hn hl
    _ = ∏ _q ∈ m.primeFactors, (N:ℝ)^b := by
      rw [prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    _ ≤ ∏ q ∈ m.primeFactors, (q:ℝ) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun q hq => (hr q hq).le)
    _ = m := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm.2.2.2.1]

private theorem subset (hm : eligible k N m) : marks N m ⊆ m.primeFactors := by
  intro q hq
  obtain ⟨h,hd⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨(band_mem.mp h).1,hd,hm.2.2.2.1.ne_zero⟩

private theorem proper (hN : 1 < N) (hm : eligible k N m) (hc : m.primeFactors.card ≤ 4) :
    (marks N m).card < m.primeFactors.card := by
  by_contra! h
  have he := eq_of_subset_of_card_le (subset hm) h
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  apply hm.2.2.2.2.not_ge
  calc
    (m:ℝ) = ∏ q ∈ m.primeFactors, (q:ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm.2.2.2.1]
    _ ≤ ∏ _q ∈ m.primeFactors, (N:ℝ)^a := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
      intro q hq
      have hm' : q ∈ marks N m := he.symm ▸ hq
      exact (band_mem.mp (mem_filter.mp hm').1).2.2.2.2
    _ ≤ ((N:ℝ)^a)^4 := by
      rw [prod_const]
      exact pow_le_pow_right₀ (Real.one_le_rpow hn (by norm_num [a])) hc
    _ = (N:ℝ)^(4*a) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      norm_num [mul_comm]

private theorem ordered_prod {u : ℕ} (S : Finset ℕ) (e : Fin u ≃ ↥S) :
    (∏ i, (e i : ℕ)) = ∏ q ∈ S, q := by
  calc
    _ = ∏ i : S, (i:ℕ) := Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = ∏ q ∈ S, q := prod_attach S (fun i => i)

private theorem ordering_card {u : ℕ} {S : Finset ℕ} (hc : S.card = u) :
    (univ : Finset (Fin u ≃ ↥S)).card = u.factorial := by
  have he : Nonempty (Fin u ≃ ↥S) := Fintype.card_eq.mp (by simp [hc])
  rw [card_univ,Fintype.card_equiv he.some,Fintype.card_fin]

private theorem in_fibre (hm : eligible k N m) (hr : Rough N m) {v : Fin r → ℕ}
    (he : ∏ i, v i = m) (hd : ∀ i, v i ∈ m.primeFactors)
    (ha : ∀ i : Fin r, i.val < s → (v i:ℝ) ≤ (N:ℝ)^a) :
    v ∈ fibre r s k N m := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,he.le.trans hm.1⟩,?_⟩,he⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hp,hdiv,hne⟩ := Nat.mem_primeFactors.mp (hd i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv).trans
      hm.1⟩, hp, hr _ (hd i), ha i⟩
  · rw [he]
    exact hm.2.1

private theorem five_orders (hm : eligible k N m) (hr : Rough N m)
    (hc : m.primeFactors.card = 5) : 120 ≤ (fibre 5 0 k N m).card := by
  let S := m.primeFactors
  let v : (Fin 5 ≃ ↥S) → Fin 5 → ℕ := fun e i => e i
  have ht : (univ : Finset (Fin 5 ≃ ↥S)).card = 120 := ordering_card hc
  rw [← ht]
  refine card_le_card_of_injOn v ?_ ?_
  · intro e _
    exact in_fibre hm hr ((ordered_prod _ e).trans (Nat.prod_primeFactors_of_squarefree
      hm.2.2.2.1)) (fun i => (e i).property) (fun i hi => (Nat.not_lt_zero i.val hi).elim)
  · intro e _ e' _ h
    exact Equiv.ext fun i => Subtype.ext (congrFun h i)

private theorem four_orders (hm : eligible k N m) (hr : Rough N m)
    (hc : m.primeFactors.card = 4) (hs : (marks N m).card = 3) :
    6 ≤ (fibre 4 3 k N m).card := by
  let S := marks N m
  have hu : S ⊆ m.primeFactors := subset hm
  have hd : (m.primeFactors \ S).card = 1 := by
    rw [card_sdiff_of_subset hu, hc, hs]
  obtain ⟨q,hq⟩ := card_eq_one.mp hd
  have hmem : q ∈ m.primeFactors := (mem_sdiff.mp (show q ∈ m.primeFactors \ S by
    rw [hq]; exact mem_singleton_self _)).1
  have hp : q * (∏ p ∈ S, p) = m := by
    have hprod := prod_sdiff (f := fun p => p) hu
    rwa [hq, prod_singleton, Nat.prod_primeFactors_of_squarefree hm.2.2.2.1] at hprod
  let v : (Fin 3 ≃ ↥S) → Fin 4 → ℕ := fun e =>
    Fin.snoc (α := fun _ => ℕ) (fun i => (e i : ℕ)) q
  have ht : (univ : Finset (Fin 3 ≃ ↥S)).card = 6 := ordering_card hs
  rw [← ht]
  refine card_le_card_of_injOn v ?_ ?_
  · intro e _
    refine in_fibre hm hr (v := v e) ?_ ?_ ?_
    · change (∏ i : Fin (3+1), v e i) = m
      rw [Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [ordered_prod, mul_comm, hp]
    · intro i
      refine Fin.lastCases (n := 3) ?_ (fun j => ?_) i
      · simpa only [v,Fin.snoc_last] using hmem
      · simpa only [v,Fin.snoc_castSucc] using hu (e j).property
    · intro i
      refine Fin.lastCases (n := 3) ?_ (fun j => ?_) i
      · exact fun h => False.elim (lt_irrefl 3 h)
      · intro _
        simpa only [v,Fin.snoc_castSucc] using
          (band_mem.mp (mem_filter.mp (e j).property).1).2.2.2.2
  · intro e _ e' _ h
    refine Equiv.ext fun i => Subtype.ext ?_
    simpa only [v,Fin.snoc_castSucc] using congrFun h i.castSucc

private theorem pointwise (hN : 1 < N) (hm : eligible k N m) :
    (if m.Prime then (1:ℝ) else 0) - term N m ≤ cost k N m := by
  have hc := cost_nonneg k N m
  by_cases hp : m.Prime
  · rwa [ite_eq_left hp, prime_term hN hm hp, sub_self]
  rw [ite_eq_right hp, term, sieveSetIndicator]
  split
  next hs =>
    rw [one_mul]
    change 0 - (1 - ((marks N m).card : ℝ) / 2) ≤ cost k N m
    by_cases ht : (marks N m).card ≤ 2
    · have ht' : ((marks N m).card : ℝ) ≤ 2 := by exact_mod_cast ht
      linarith only [ht',hc]
    have hr := rough hN hm hp hs
    have h5 := five_max hN hm hr
    have hsub := card_le_card (subset hm)
    by_cases hl : m.primeFactors.card ≤ 4
    · have hlt := proper hN hm hl
      have h₃ : (marks N m).card = 3 := by omega
      have h₄ : m.primeFactors.card = 4 := by omega
      have ho : (6 : ℝ) ≤ (fibre 4 3 k N m).card := by
        exact_mod_cast four_orders hm hr h₄ h₃
      have hn : (0 : ℝ) ≤ (fibre 5 0 k N m).card := Nat.cast_nonneg _
      rw [h₃,cost]
      push_cast
      linarith only [ho, hn]
    have h₅ : m.primeFactors.card = 5 := by omega
    have ho : (120 : ℝ) ≤ (fibre 5 0 k N m).card := by exact_mod_cast five_orders hm hr h₅
    have hn : (0 : ℝ) ≤ (fibre 4 3 k N m).card := Nat.cast_nonneg _
    have hm5 : ((marks N m).card:ℝ) ≤ 5 := by exact_mod_cast hsub.trans h5
    unfold cost
    linarith only [ho, hn, hm5]
  · rwa [zero_mul,sub_self]

private theorem total (k N : ℕ) (S : Finset ℕ) : (∑ m ∈ S, cost k N m) ≤ correction k N := by
  have aux (r s : ℕ) :
      (∑ m ∈ S, ((fibre r s k N m).card:ℝ)) ≤ ((switched r s k N).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr
      ((sum_card_fiberwise_eq_card_filter (switched r s k N) S (fun v => ∏ i, v i)).le.trans
        (card_filter_le _ _))
  simp only [cost, correction, sum_add_distrib, ← sum_div]
  exact add_le_add (div_le_div_of_nonneg_right (aux 4 3) (by norm_num))
    (div_le_div_of_nonneg_right (aux 5 0) (by norm_num))

end Penalty

theorem penalty (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ,
    (∀ m ∈ s, eligible k N m) →
      (∑ m ∈ s, ((if m.Prime then (1:ℝ) else 0) - term N m)) ≤ correction k N := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN s hs
  exact (sum_le_sum fun m hm => Penalty.pointwise hN (hs m hm)).trans (Penalty.total k N s)

end PS
end

end PsPenaltyScope
