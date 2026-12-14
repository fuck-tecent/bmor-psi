import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Base

noncomputable section
open Finset Polynomial
open scoped Classical

namespace FqtShort

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def orderF (F : Type) [Fintype F] : ℝ := Fintype.card F

def normP (p : F[X]) : ℝ := orderF F ^ p.natDegree

def beta (h p : F[X]) : ℝ := if p ∣ h then 1 else -(normP p - 1)⁻¹

def weight (b : F[X] → ℝ) (f : F[X]) : ℝ := ∏ p ∈ pr f, b p

def delta (b : F[X] → ℝ) (f : F[X]) : ℝ :=
  if Squarefree f then weight (fun p => b p - 1) f else 0

def shell (b : F[X] → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ f ∈ mon F n, weight b f * x ^ f.natDegree

def mu (g : F[X]) := @ite ℤ (Squarefree g) (Classical.propDecidable _)
  ((-1) ^ (pr g).card) 0

def tot (g : F[X]) (n : ℕ) := sel (low F n) (fun b => IsCoprime b g)

def phi (g : F[X]) : ℝ := (tot g g.natDegree).card

def coeffSum (h : F[X]) (n : ℕ) : ℝ :=
  ∑ g ∈ sel (mon F n) (fun g => IsCoprime g h), (mu g : ℝ) / phi g

theorem order_gt : 1 < orderF F := by
  unfold orderF
  exact_mod_cast Fintype.one_lt_card

theorem order_pos : 0 < orderF F := zero_lt_one.trans order_gt

theorem norm_gt {p : F[X]} (hp : p.Monic ∧ Irreducible p) : 1 < normP p :=
  one_lt_pow₀ order_gt (hp.1.natDegree_pos_of_not_isUnit hp.2.not_isUnit).ne'

theorem tot_step {p g : F[X]} (hp : p.Monic ∧ Irreducible p)
    (hc : IsCoprime p g) (n : ℕ) :
    ((tot (p * g) (n + p.natDegree)).card : ℝ) + (tot g n).card =
      (tot g (n + p.natDegree)).card := by
  let full := tot g (n + p.natDegree)
  have hyes : full.filter (fun f => p ∣ f) = (tot g n).image (fun f => p * f) := by
    ext f
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hf, u, rfl⟩
      obtain ⟨hl, hu⟩ := mem_sel.mp hf
      exact ⟨u, mem_sel.mpr ⟨(mul_mem_low hp.1 n).mp hl, (IsCoprime.mul_left_iff.mp hu).2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hl, hu⟩ := mem_sel.mp hu
      exact ⟨mem_sel.mpr ⟨(mul_mem_low hp.1 n).mpr hl, hc.mul_left hu⟩, dvd_mul_right _ _⟩
  have hno : full.filter (fun f => ¬p ∣ f) = tot (p * g) (n + p.natDegree) := by
    ext f
    simp only [full, tot, mem_filter, mem_sel, IsCoprime.mul_right_iff,
      hp.2.dvd_iff_not_isCoprime, not_not]
    rw [isCoprime_comm (x := p)]
    tauto
  have hcard := card_filter_add_card_filter_not (s := full) (fun f => p ∣ f)
  rw [hyes, hno, card_image_of_injective _ (mul_right_injective₀ hp.1.ne_zero), add_comm] at hcard
  exact_mod_cast hcard

theorem tot_rad {s : Finset F[X]} (hs : Good s) (k : ℕ) :
    ((tot (rad s) (k + (rad s).natDegree)).card : ℝ) =
      orderF F ^ k * ∏ p ∈ s, (normP p - 1) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [rad, tot, sel, isCoprime_one_right, card_low, orderF]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hg := hs.mono (subset_insert p s)
    have hc : IsCoprime p (rad s) := by
      by_contra hn
      have hmem := (mem_pr hg.monic.ne_zero).mpr ⟨hp, hp.2.dvd_iff_not_isCoprime.mpr hn⟩
      rw [hg.pr_rad] at hmem
      exact hps hmem
    have heq : rad (insert p s) = p * rad s := prod_insert hps
    have hstep := tot_step hp hc (k + (rad s).natDegree)
    rw [ih hg k, show k + (rad s).natDegree + p.natDegree =
      k + p.natDegree + (rad s).natDegree by omega, ih hg, pow_add] at hstep
    rw [heq, natDegree_mul hp.1.ne_zero hg.monic.ne_zero,
      show k + (p.natDegree + (rad s).natDegree) = k + p.natDegree + (rad s).natDegree by omega,
      prod_insert hps, normP]
    linarith only [hstep]

theorem phi_sq {g : F[X]} (hm : g.Monic) (hs : Squarefree g) :
    phi g = ∏ p ∈ pr g, (normP p - 1) := by
  simpa only [rad_pr hm hs, zero_add, pow_zero, one_mul, phi] using tot_rad (good_pr g) 0

theorem delta_eq (h : F[X]) {g : F[X]} (hm : g.Monic) :
    delta (beta h) g * (orderF F)⁻¹ ^ g.natDegree =
      if IsCoprime g h then (mu g : ℝ) / phi g else 0 := by
  by_cases hs : Squarefree g
  · rw [delta, if_pos hs, weight, mu, if_pos hs, phi_sq hm hs]
    by_cases hc : IsCoprime g h
    · rw [if_pos hc, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hall : ∀ p ∈ pr g, IsCoprime p h := by
        rw [← rad_pr hm hs, rad, IsCoprime.prod_left_iff] at hc
        exact hc
      have hd : g.natDegree = ∑ p ∈ pr g, p.natDegree := by
        simpa only [rad_pr hm hs] using (good_pr g).degree
      rw [hd, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_const, ← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hi := good_pr g p hp
      have hn : ¬p ∣ h := fun hdvd => hi.2.dvd_iff_not_isCoprime.mp hdvd (hall p hp)
      rw [beta, if_neg hn, inv_pow]
      change (-(normP p - 1)⁻¹ - 1) * (normP p)⁻¹ = -1 / (normP p - 1)
      have hp1 := norm_gt hi
      have hpos : 0 < normP p - 1 := by linarith
      have hpos' : 0 < normP p := by linarith
      field_simp
      <;> ring
    · rw [if_neg hc]
      have hn : ¬∀ p ∈ pr g, IsCoprime p h := by
        intro hall
        exact hc (rad_pr hm hs ▸ (IsCoprime.prod_left hall : IsCoprime (rad (pr g)) h))
      push Not at hn
      obtain ⟨p, hp, hnc⟩ := hn
      have hd := (good_pr g p hp).2.dvd_iff_not_isCoprime.mpr hnc
      rw [prod_eq_zero hp (by simp [beta, hd]), zero_mul]
  · simp [delta, mu, hs]

theorem weight_sum (b : F[X] → ℝ) {n : ℕ} {f : F[X]} (hf : f ∈ mon F n) :
    weight b f = ∑ g ∈ upto F n, if g ∣ f then delta b g else 0 := by
  obtain ⟨hm, hd⟩ := mem_mon.mp hf
  have hw : weight b f = ∑ s ∈ (pr f).powerset, ∏ p ∈ s, (b p - 1) := by
    simpa [weight] using prod_add_one (f := fun p => b p - 1) (pr f)
  have hsum : (∑ g ∈ upto F n, if g ∣ f then delta b g else 0) =
      ∑ g ∈ (upto F n).filter (fun g => g ∣ f ∧ Squarefree g),
        weight (fun p => b p - 1) g := by
    rw [sum_filter]
    exact sum_congr rfl fun g _ => by simp only [delta, ite_and]
  rw [hw, hsum]
  refine sum_bij (fun s _ => rad s) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hg := (good_pr f).mono hsub
    have hdvd := rad_dvd hm.ne_zero hsub
    exact mem_filter.mpr ⟨mem_upto.mpr ⟨hg.monic, hd ▸ natDegree_le_of_dvd hdvd hm.ne_zero⟩,
      hdvd, hg.sq⟩
  · intro s hs t ht he
    exact ((good_pr f).mono (mem_powerset.mp hs)).pr_rad.symm.trans
      ((congrArg pr he).trans ((good_pr f).mono (mem_powerset.mp ht)).pr_rad)
  · intro g hg
    obtain ⟨hu, hdiv, hsq⟩ := mem_filter.mp hg
    have hgm := (mem_upto.mp hu).1
    exact ⟨pr g, mem_powerset.mpr (pr_mono hm.ne_zero hgm.ne_zero hdiv), rad_pr hgm hsq⟩
  · intro s hs
    rw [weight, ((good_pr f).mono (mem_powerset.mp hs)).pr_rad]

theorem card_multiples {n : ℕ} {g : F[X]} (hg : g ∈ upto F n) :
    ((mon F n).filter (fun f => g ∣ f)).card = Fintype.card F ^ (n - g.natDegree) := by
  obtain ⟨hm, hd⟩ := mem_upto.mp hg
  have hiff (f : F[X]) : g * f ∈ mon F n ↔ f ∈ mon F (n - g.natDegree) := by
    simpa only [Nat.sub_add_cancel hd] using mul_mem_mon (g := f) hm (n - g.natDegree)
  have hset : (mon F n).filter (fun f => g ∣ f) =
      (mon F (n - g.natDegree)).image (fun f => g * f) := by
    ext f
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hf, u, rfl⟩
      exact ⟨u, (hiff u).mp hf, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hiff u).mpr hu, dvd_mul_right _ _⟩
  rw [hset, card_image_of_injective _ (mul_right_injective₀ hm.ne_zero), card_mon]

theorem shell_eq (h : F[X]) (n : ℕ) :
    shell (beta h) (orderF F)⁻¹ n = ∑ j ∈ range (n + 1), coeffSum h j := by
  let b := beta h
  let x := (orderF F)⁻¹
  calc
    _ = ∑ f ∈ mon F n, ∑ g ∈ upto F n, if g ∣ f then delta b g * x ^ n else 0 := by
      refine sum_congr rfl fun f hf => ?_
      rw [weight_sum b hf, (mem_mon.mp hf).2, sum_mul]
      simp only [ite_mul, zero_mul, x]
    _ = ∑ g ∈ upto F n, delta b g * x ^ g.natDegree := by
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_multiples hg, Nat.cast_pow]
      have hd := (mem_upto.mp hg).2
      change orderF F ^ (n - g.natDegree) * (delta b g * x ^ n) = _
      rw [show x ^ n = x ^ (n - g.natDegree) * x ^ g.natDegree by
        rw [← pow_add, Nat.sub_add_cancel hd]]
      have hunit : orderF F ^ (n - g.natDegree) * x ^ (n - g.natDegree) = 1 := by
        rw [← mul_pow, show orderF F * x = 1 from mul_inv_cancel₀ order_pos.ne', one_pow]
      calc
        _ = (orderF F ^ (n - g.natDegree) * x ^ (n - g.natDegree)) *
            (delta b g * x ^ g.natDegree) := by ring
        _ = _ := by rw [hunit, one_mul]
    _ = _ := by
      rw [sum_upto]
      refine sum_congr rfl fun j _ => ?_
      rw [coeffSum, sel, sum_filter]
      exact sum_congr rfl fun g hg => delta_eq h (mem_mon.mp hg).1

end FqtShort
