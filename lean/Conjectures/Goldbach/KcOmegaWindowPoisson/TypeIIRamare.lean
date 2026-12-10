import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.MoebiusGoldbachComplement
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common

namespace KcOmegaWindowPoisson

open Complex Real Filter Metric Set ArithmeticFunction
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachSubexp GoldbachSubexpMajor GoldbachMod8bSubexp
open GoldbachVaughanComp GoldbachMod8aComp
open scoped BigOperators Classical ArithmeticFunction.Moebius Topology

noncomputable section

/-! ### 1. Unified complex Ramare factorization for `multWeight flat z_c v * q1f` -/

private lemma cardFactors_mem_q15 {x h : ℕ} (hx : 1 ≤ x) {L : List ℕ} (hnd : L.Nodup)
    {a : ℕ} (ha : a ∈ q15 x h L) :
    ArithmeticFunction.cardFactors a = L.length := by
  induction L generalizing a with
  | nil =>
    rw [q15, Finset.mem_singleton] at ha
    subst ha
    simp
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    rw [q15, Finset.mem_image] at ha
    rcases ha with ⟨⟨p, b⟩, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    have hp : p.Prime := q1z hmem.1
    have hb_info := q1v hx hnd.2 b hmem.2
    have hb_ne : b ≠ 0 := by omega
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hb_ne,
      ArithmeticFunction.cardFactors_apply_prime hp, ih hnd.2 hmem.2, List.length_cons]
    omega

private lemma prod_toFinset_eq_list_map {α : Type*} [DecidableEq α] (f : α → ℝ)
    {L : List α} (hnd : L.Nodup) :
    ∏ a ∈ L.toFinset, f a = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1),
      List.map_cons, List.prod_cons, ih hnd.2]

private lemma q3m_div_coprime {x h j' v c : ℕ} (hc : c ∣ v)
    (hcop : ∀ p ∈ q02 x h j', Nat.Coprime p c) :
    q3m x h j' (v / c) = q3m x h j' v := by
  unfold q3m
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hpd⟩
    exact ⟨hp, hpd.trans (Nat.div_dvd_of_dvd hc)⟩
  · rintro ⟨hp, hpv⟩
    refine ⟨hp, ?_⟩
    have hmul := Nat.mul_div_cancel' hc
    rw [← hmul] at hpv
    exact (hcop p hp).dvd_of_dvd_mul_left hpv

private lemma q3m_div_prime_succ {x h j v p : ℕ} (hp : p ∈ q02 x h j) (hdvd : p ∣ v) :
    q3m x h j (v / p) + 1 = q3m x h j v + (if p ^ 2 ∣ v then 1 else 0) := by
  have hpr : p.Prime := q1z hp
  unfold q3m
  by_cases hsq : p ^ 2 ∣ v
  · rw [ite_eq_left hsq]
    have hset : (q02 x h j).filter (fun q => q ∣ v / p) = (q02 x h j).filter (fun q => q ∣ v) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, hqd⟩
        exact ⟨hq, hqd.trans (Nat.div_dvd_of_dvd hdvd)⟩
      · rintro ⟨hq, hqv⟩
        refine ⟨hq, ?_⟩
        by_cases hqp : q = p
        · subst hqp
          rcases hsq with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hpr.pos
          rw [Nat.mul_div_cancel' hdvd, hk]
          ring
        · have hcop : Nat.Coprime q p := (Nat.coprime_primes (q1z hq) hpr).mpr hqp
          have hmul := Nat.mul_div_cancel' hdvd
          rw [← hmul] at hqv
          exact hcop.dvd_of_dvd_mul_left hqv
    rw [hset]
  · rw [ite_eq_right hsq, add_zero]
    have hset : (q02 x h j).filter (fun q => q ∣ v / p) =
        ((q02 x h j).filter (fun q => q ∣ v)).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqd⟩
        have hqp : q ≠ p := by
          intro heq
          subst heq
          apply hsq
          rcases hqd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hmul := Nat.mul_div_cancel' hdvd
          rw [hk] at hmul
          nlinarith
        exact ⟨hqp, hq, hqd.trans (Nat.div_dvd_of_dvd hdvd)⟩
      · rintro ⟨hqp, hq, hqv⟩
        refine ⟨hq, ?_⟩
        have hcop : Nat.Coprime q p := (Nat.coprime_primes (q1z hq) hpr).mpr hqp
        have hmul := Nat.mul_div_cancel' hdvd
        rw [← hmul] at hqv
        exact hcop.dvd_of_dvd_mul_left hqv
    have hmem : p ∈ (q02 x h j).filter (fun q => q ∣ v) := Finset.mem_filter.mpr ⟨hp, hdvd⟩
    rw [hset, Finset.card_erase_add_one hmem]

private lemma sum_inv_prod_q3m_eq_one {x h v : ℕ} (hx : 1 ≤ x) {L : List ℕ} (hnd : L.Nodup)
    (hhit : ∀ j ∈ L, 0 < q3m x h j v)
    (hnonsq : ∀ j ∈ L, ∀ p ∈ q02 x h j, ¬ (p ^ 2 ∣ v)) :
    (∑ a ∈ (q15 x h L).filter (fun a => a ∣ v),
      1 / (L.map (fun j => ((q3m x h j (v / a) + 1 : ℕ) : ℝ))).prod) = 1 := by
  induction L with
  | nil =>
    have hfilt : ({1} : Finset ℕ).filter (fun a => a ∣ v) = {1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h0 => h0.1, fun h0 => ⟨h0, h0 ▸ one_dvd v⟩⟩
    simp [q15, hfilt]
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    have hrest := ih hnd.2 (fun j' hj' => hhit j' (List.mem_cons_of_mem j hj'))
      (fun j' hj' => hnonsq j' (List.mem_cons_of_mem j hj'))
    have hprod_eq :
        (∑ a ∈ (q15 x h (j :: rest)).filter (fun a => a ∣ v),
          1 / (((j :: rest).map (fun j' => ((q3m x h j' (v / a) + 1 : ℕ) : ℝ))).prod)) =
        (∑ p ∈ (q02 x h j).filter (fun p => p ∣ v), (1 / ((q3m x h j (v / p) + 1 : ℕ) : ℝ))) *
        (∑ b ∈ (q15 x h rest).filter (fun b => b ∣ v),
          1 / (rest.map (fun j' => ((q3m x h j' (v / b) + 1 : ℕ) : ℝ))).prod) := by
      have hset : (q15 x h (j :: rest)).filter (fun a => a ∣ v) =
          (((q02 x h j).filter (fun p => p ∣ v)) ×ˢ
            ((q15 x h rest).filter (fun b => b ∣ v))).image (fun p => p.1 * p.2) := by
        ext a
        simp only [q15, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩, hpbv⟩
          exact ⟨⟨p, b⟩, ⟨⟨hp, (dvd_mul_right p b).trans hpbv⟩,
            ⟨hb, (dvd_mul_left b p).trans hpbv⟩⟩, rfl⟩
        · rintro ⟨⟨p, b⟩, ⟨⟨hp, hpv⟩, ⟨hb, hbv⟩⟩, rfl⟩
          have hpr := q1z hp
          have hb_info := q1v hx hnd.2 b hb
          have hcop : Nat.Coprime p b :=
            hpr.coprime_iff_not_dvd.mpr fun hpb => by
              obtain ⟨j', hj', hmem'⟩ := hb_info.2.2.2.2 p hpr hpb
              exact Finset.disjoint_left.mp (q3c hx (fun heq : j = j' => hnd.1 (heq ▸ hj'))) hp hmem'
          exact ⟨⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩, hcop.mul_dvd_of_dvd_of_dvd hpv hbv⟩
      rw [hset, Finset.sum_image (fun x1 hx1 x2 hx2 heq =>
        q9t hx hnd.1 hnd.2
          (Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).1,
             (Finset.mem_filter.mp (Finset.mem_product.mp hx1).2).1⟩))
          (Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).1,
             (Finset.mem_filter.mp (Finset.mem_product.mp hx2).2).1⟩)) heq)]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hp' := Finset.mem_filter.mp hp
      have hb' := Finset.mem_filter.mp hb
      have hpr := q1z hp'.1
      have hb_info := q1v hx hnd.2 b hb'.1
      have hcop : Nat.Coprime p b :=
        hpr.coprime_iff_not_dvd.mpr fun hpb => by
          obtain ⟨j', hj', hmem'⟩ := hb_info.2.2.2.2 p hpr hpb
          exact Finset.disjoint_left.mp (q3c hx (fun heq : j = j' => hnd.1 (heq ▸ hj'))) hp'.1 hmem'
      have hpbv : p * b ∣ v := hcop.mul_dvd_of_dvd_of_dvd hp'.2 hb'.2
      have hdiv_j : q3m x h j (v / (p * b)) = q3m x h j (v / p) := by
        rw [← Nat.div_div_eq_div_mul]
        have hbd : b ∣ v / p := by
          rcases hpbv with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hpr.pos
          rw [Nat.mul_div_cancel' hp'.2, hk]
          ring
        refine q3m_div_coprime hbd fun q hq => ?_
        have hqpr := q1z hq
        exact hqpr.coprime_iff_not_dvd.mpr fun hqb => by
          obtain ⟨j', hj', hmem'⟩ := hb_info.2.2.2.2 q hqpr hqb
          exact Finset.disjoint_left.mp (q3c hx (fun heq : j = j' => hnd.1 (heq ▸ hj'))) hq hmem'
      have hdiv_rest : ∀ j' ∈ rest, q3m x h j' (v / (p * b)) = q3m x h j' (v / b) := by
        intro j' hj'
        rw [mul_comm p b, ← Nat.div_div_eq_div_mul]
        have hpd : p ∣ v / b := by
          rcases hpbv with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hb_info.1
          rw [Nat.mul_div_cancel' hb'.2, hk]
          ring
        refine q3m_div_coprime hpd fun q hq => ?_
        have hqpr := q1z hq
        have hne_j : j ≠ j' := fun heq => hnd.1 (heq ▸ hj')
        have hqp : q ≠ p := fun heq => Finset.disjoint_left.mp (q3c hx hne_j) hp'.1 (heq ▸ hq)
        exact (Nat.coprime_primes hqpr hpr).mpr hqp
      simp only [List.map_cons, List.prod_cons, hdiv_j]
      have hmap : rest.map (fun j' => ((q3m x h j' (v / (p * b)) + 1 : ℕ) : ℝ)) =
          rest.map (fun j' => ((q3m x h j' (v / b) + 1 : ℕ) : ℝ)) :=
        List.map_congr_left fun j' hj' => by rw [hdiv_rest j' hj']
      rw [hmap]
      simp only [one_div, mul_inv]
    rw [hprod_eq, hrest, mul_one]
    have hpos : (0 : ℝ) < (q3m x h j v : ℝ) := by
      exact_mod_cast hhit j List.mem_cons_self
    have hcongr : ∀ p ∈ (q02 x h j).filter (fun p => p ∣ v),
        (1 / ((q3m x h j (v / p) + 1 : ℕ) : ℝ)) = 1 / (q3m x h j v : ℝ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hstep := q3m_div_prime_succ hp'.1 hp'.2
      rw [ite_eq_right (hnonsq j List.mem_cons_self p hp'.1), add_zero] at hstep
      rw [hstep]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hpos.ne'

lemma qpe_mult (flat : Bool) {x h k v : ℕ} (hx : 1 ≤ x) (hv : 1 ≤ v) {J : Finset ℕ}
    (hr : J ⊆ Finset.range (q6j x)) (hcard : J.card = 3 * k)
    (hnonsq : ∀ j ∈ q0i J k, ∀ p ∈ q02 x h j, ¬ (p ^ 2 ∣ v)) (z_c : ℂ) :
    multWeight flat z_c v * (q1f x h k J v : ℂ) =
      z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ v),
        (multWeight flat z_c (v / a) * (q6w x h k J (v / a) : ℂ)) /
          (q7b x h k J (v / a) : ℂ) := by
  let L : List ℕ := (q0i J k).sort (· ≤ ·)
  have hnd : L.Nodup := Finset.sort_nodup (q0i J k) (· ≤ ·)
  have hlen : L.length = k := by rw [Finset.length_sort, qb3 hcard]
  have hq7b_eq : ∀ q : ℕ, q7b x h k J q = (L.map (fun j => ((q3m x h j q + 1 : ℕ) : ℝ))).prod := by
    intro q
    unfold q7b
    have hto : L.toFinset = q0i J k := by ext j; simp [L]
    rw [← hto, prod_toFinset_eq_list_map _ hnd]
  rw [qef hr hcard]
  push_cast
  by_cases hhit : ∀ j ∈ q0i J k, 0 < q3m x h j v
  · have hfk : qfk x h k J v = 1 := by unfold qfk; rw [ite_eq_left hhit]
    rw [hfk, Complex.ofReal_one, one_mul]
    have hterm : ∀ a ∈ (jx x h k J).filter (fun a => a ∣ v),
        z_c ^ k * ((multWeight flat z_c (v / a) * (q6w x h k J (v / a) : ℂ)) /
          (q7b x h k J (v / a) : ℂ)) =
        (multWeight flat z_c v * (q6w x h k J v : ℂ)) *
          ((1 / q7b x h k J (v / a) : ℝ) : ℂ) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have ha_info := q1v hx hnd a ha'.1
      have ha_ne : a ≠ 0 := by omega
      have hva_ne : v / a ≠ 0 := by
        intro h0
        have hmul := Nat.mul_div_cancel' ha'.2
        rw [h0, mul_zero] at hmul
        omega
      have hcop_ava : Nat.Coprime a (v / a) := by
        refine Nat.coprime_of_dvd fun p hp hpa hpva => ?_
        obtain ⟨j, hjL, hpj⟩ := ha_info.2.2.2.2 p hp hpa
        have hj : j ∈ q0i J k := (Finset.mem_sort (· ≤ ·)).mp hjL
        have hp2 : p ^ 2 ∣ v := by
          rw [sq, ← Nat.mul_div_cancel' ha'.2]
          exact mul_dvd_mul hpa hpva
        exact hnonsq j hj p hpj hp2
      have hmw_a : multWeight flat z_c a = z_c ^ k := by
        have hcf_a : ArithmeticFunction.cardFactors a = k := by
          rw [cardFactors_mem_q15 hx hnd ha'.1, hlen]
        unfold multWeight
        cases flat
        · simp only [Bool.false_eq_true, ↓reduceIte, hcf_a]
        · simp only [↓reduceIte, ha_info.2.1, hcf_a]
      have hmw : z_c ^ k * multWeight flat z_c (v / a) = multWeight flat z_c v := by
        rw [← hmw_a, ← multWeight_mul_of_coprime z_c ha_ne hva_ne hcop_ava, Nat.mul_div_cancel' ha'.2]
      have hq6w : q6w x h k J (v / a) = q6w x h k J v := by
        have hstep : ∀ (S : Finset ℕ) (m : ℕ),
            (∀ p ∈ S, p.Prime ∧ ∃ j ∈ q0i J k, p ∈ q02 x h j) →
            q6w x h k J ((∏ p ∈ S, p) * m) = q6w x h k J m := by
          intro S m hS
          induction S using Finset.induction_on generalizing m with
          | empty => simp
          | insert p U hp ihU =>
            rw [Finset.prod_insert hp, mul_assoc]
            obtain ⟨_, j, hj, hpj⟩ := hS p (Finset.mem_insert_self p U)
            rw [qi0 hx hcard hj hpj]
            exact ihU m fun q hq => hS q (Finset.mem_insert_of_mem hq)
        have hprod_a : (∏ p ∈ a.primeFactors, p) = a := Nat.prod_primeFactors_of_squarefree ha_info.2.1
        have hS_cond : ∀ p ∈ a.primeFactors, p.Prime ∧ ∃ j ∈ q0i J k, p ∈ q02 x h j := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          obtain ⟨j, hjL, hpj⟩ := ha_info.2.2.2.2 p hpr (Nat.dvd_of_mem_primeFactors hp)
          exact ⟨hpr, j, (Finset.mem_sort (· ≤ ·)).mp hjL, hpj⟩
        have hm := hstep a.primeFactors (v / a) hS_cond
        rw [hprod_a, Nat.mul_div_cancel' ha'.2] at hm
        exact hm.symm
      rw [hq6w, Complex.ofReal_div, Complex.ofReal_one, ← hmw]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hsum1 : (∑ a ∈ (jx x h k J).filter (fun a => a ∣ v), 1 / q7b x h k J (v / a)) = 1 := by
      simp_rw [hq7b_eq]
      exact sum_inv_prod_q3m_eq_one hx hnd
        (fun j hj => hhit j ((Finset.mem_sort (· ≤ ·)).mp hj))
        (fun j hj => hnonsq j ((Finset.mem_sort (· ≤ ·)).mp hj))
    rw [hsum1, Complex.ofReal_one, mul_one]
  · have hfk : qfk x h k J v = 0 := by unfold qfk; rw [ite_eq_right hhit]
    rw [hfk, Complex.ofReal_zero, zero_mul, mul_zero]
    symm
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun a ha => ?_
    exfalso
    have ha' := Finset.mem_filter.mp ha
    apply hhit
    intro j hj
    have hjL : j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hj
    have hmem_dvd : ∀ (l : List ℕ) (b : ℕ), b ∈ q15 x h l → ∀ i ∈ l, ∃ p ∈ q02 x h i, p ∣ b := by
      intro l
      induction l with
      | nil => intro _ _ _ hi; simp at hi
      | cons j0 rest ih =>
        intro b hb i hi
        rw [q15, Finset.mem_image] at hb
        rcases hb with ⟨⟨p, b'⟩, hmem, rfl⟩
        rw [Finset.mem_product] at hmem
        rcases List.mem_cons.mp hi with rfl | hi_rest
        · exact ⟨p, hmem.1, dvd_mul_right p b'⟩
        · obtain ⟨q, hq, hqb⟩ := ih b' hmem.2 i hi_rest
          exact ⟨q, hq, dvd_mul_of_dvd_right hqb p⟩
    obtain ⟨p, hp, hpa⟩ := hmem_dvd L a ha'.1 j hjL
    unfold q3m
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpa.trans ha'.2⟩⟩

/-! ### 2. Positive-shift and negative-shift Ramare-Cauchy-Schwarz inequalities -/

/-- Positive-shift bilinear box sum with `multWeight flat z_c (m * n + h)`. -/
def q5t_plus (flat : Bool) (x h k : ℕ) (J : Finset ℕ) (M N : ℕ) (α β : ℕ → ℂ) (z_c : ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
    α m * β n * multWeight flat z_c (m * n + h) * (q1f x h k J (m * n + h) : ℂ)

/-- Negative-shift bilinear box sum with `multWeight flat z_c (m * n - h)`. -/
def q5t_minus (flat : Bool) (x h k : ℕ) (J : Finset ℕ) (M N : ℕ) (α β : ℕ → ℂ) (z_c : ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
    α m * β n * multWeight flat z_c (m * n - h) * (q1f x h k J (m * n - h) : ℂ)

lemma qmo_plus (flat : Bool) {x h k M N : ℕ} (hx : 16 ≤ x) (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {J : Finset ℕ} (he : J ⊆ Finset.range (q6j x)) (hcard : J.card = 3 * k)
    {α β : ℕ → ℂ} {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (_hsupp : ∀ m ∈ Finset.Ioc M (2 * M), α m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p)
    (hV : 0 < q27 x h k J)
    {K : ℕ} (hK : ∀ a ∈ jx x h k J, a < 2 ^ K)
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) :
    ‖q5t_plus flat x h k J M N α β z_c‖ ≤
      2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
        (M : ℝ) * (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ)) +
      q27 x h k J * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) *
          q68 x h k J M N α β j) := by
  let P0 : Finset ℕ := (q0i J k).biUnion (fun j => q02 x h j)
  let cWt : ℕ → ℂ := fun q =>
    multWeight flat z_c q * (q6w x h k J q : ℂ) / (q7b x h k J q : ℂ)
  have hcWt_le_inv : ∀ q : ℕ, ‖cWt q‖ ≤ 1 / q7b x h k J q := by
    intro q
    dsimp only [cWt]
    have hq7_pos : 0 < q7b x h k J q :=
      Finset.prod_pos fun j _ => by exact_mod_cast Nat.succ_pos _
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq7_pos]
    refine div_le_div_of_nonneg_right ?_ hq7_pos.le
    have h1 : ‖multWeight flat z_c q‖ ≤ 1 := norm_multWeight_le_one hz q
    have h2 : |q6w x h k J q| ≤ 1 := qfl x h k J q
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hcWt_le_one : ∀ q : ℕ, ‖cWt q‖ ≤ 1 := by
    intro q
    have hq7_ge1 : 1 ≤ q7b x h k J q := by
      have hnat : 1 ≤ ∏ j ∈ q0i J k, (q3m x h j q + 1) :=
        Finset.one_le_prod fun _ _ => Nat.succ_pos _
      simpa only [q7b, Nat.cast_prod] using
        (show (1 : ℝ) ≤ ((∏ j ∈ q0i J k, (q3m x h j q + 1) : ℕ) : ℝ) by exact_mod_cast hnat)
    have hinv : 1 / q7b x h k J q ≤ 1 := by
      rw [div_le_one (zero_lt_one.trans_le hq7_ge1)]
      exact hq7_ge1
    exact (hcWt_le_inv q).trans hinv
  let Rsum : ℂ := z_c ^ k * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
    α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), cWt ((m * n + h) / a)
  have hdiff_bd :
      ‖q5t_plus flat x h k J M N α β z_c - Rsum‖ ≤
        2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
          (M : ℝ) * (P0.card : ℝ)) := by
    let BadPairs := ((Finset.Ioc M (2 * M)) ×ˢ (Finset.Ioc N (2 * N))).filter
      (fun mn => α mn.1 ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ mn.1 * mn.2 + h)
    have hdiff_eq : q5t_plus flat x h k J M N α β z_c - Rsum =
        ∑ mn ∈ BadPairs, α mn.1 * β mn.2 *
          (multWeight flat z_c (mn.1 * mn.2 + h) *
            (q1f x h k J (mn.1 * mn.2 + h) : ℂ) -
            z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 + h),
              cWt ((mn.1 * mn.2 + h) / a)) := by
      have hall : q5t_plus flat x h k J M N α β z_c - Rsum =
          ∑ mn ∈ (Finset.Ioc M (2 * M)) ×ˢ (Finset.Ioc N (2 * N)), α mn.1 * β mn.2 *
            (multWeight flat z_c (mn.1 * mn.2 + h) *
              (q1f x h k J (mn.1 * mn.2 + h) : ℂ) -
              z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 + h),
                cWt ((mn.1 * mn.2 + h) / a)) := by
        dsimp only [q5t_plus, Rsum]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hall]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨m, n⟩ hmn hnot => ?_
      by_cases hα0 : α m = 0
      · simp [hα0]
      · have hnonsq : ∀ j ∈ q0i J k, ∀ p ∈ q02 x h j, ¬ (p ^ 2 ∣ m * n + h) := by
          intro j hj p hp hsq
          apply hnot
          exact Finset.mem_filter.mpr ⟨hmn, hα0, p, Finset.mem_biUnion.mpr ⟨j, hj, hp⟩, hsq⟩
        have hpe := qpe_mult flat (by omega : 1 ≤ x) (by omega : 1 ≤ m * n + h) he hcard hnonsq z_c
        rw [hpe, sub_self, mul_zero]
    rw [hdiff_eq]
    have hterm_bd : ∀ mn ∈ BadPairs,
        ‖α mn.1 * β mn.2 *
          (multWeight flat z_c (mn.1 * mn.2 + h) *
            (q1f x h k J (mn.1 * mn.2 + h) : ℂ) -
            z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 + h),
              cWt ((mn.1 * mn.2 + h) / a))‖ ≤ 2 * Cα * Cβ := by
      intro ⟨m, n⟩ hmn
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hmn).1
      rw [norm_mul, norm_mul]
      have hαβ : ‖α m‖ * ‖β n‖ ≤ Cα * Cβ :=
        mul_le_mul (hα m hprod.1) (hβ n hprod.2) (norm_nonneg _) hCα
      have htwo : ‖multWeight flat z_c (m * n + h) *
          (q1f x h k J (m * n + h) : ℂ) -
          z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h),
            cWt ((m * n + h) / a)‖ ≤ 2 := by
        have h1 : ‖multWeight flat z_c (m * n + h) *
            (q1f x h k J (m * n + h) : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hpow : ‖multWeight flat z_c (m * n + h)‖ ≤ 1 := norm_multWeight_le_one hz _
          have hq1 : |q1f x h k J (m * n + h)| ≤ 1 := by unfold q1f; split_ifs <;> norm_num
          exact (mul_le_mul hpow hq1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have h2 : ‖z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h),
            cWt ((m * n + h) / a)‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          have hzk : ‖z_c‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z_c) hz
          have hsum_le : ‖∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h),
              cWt ((m * n + h) / a)‖ ≤ 1 := by
            calc ‖∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), cWt ((m * n + h) / a)‖
                ≤ ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), ‖cWt ((m * n + h) / a)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h),
                    1 / q7b x h k J ((m * n + h) / a) :=
                  Finset.sum_le_sum fun a _ => hcWt_le_inv _
              _ ≤ 1 := qok (by omega : 1 ≤ x) J (m * n + h)
          exact (mul_le_mul hzk hsum_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (norm_sub_le _ _).trans (by linarith)
      calc ‖α m‖ * ‖β n‖ * _ ≤ (Cα * Cβ) * 2 :=
            mul_le_mul hαβ htwo (norm_nonneg _) (mul_nonneg hCα hCβ)
        _ = 2 * Cα * Cβ := by ring
    have hcard_bd : (BadPairs.card : ℝ) ≤
        (M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
        (M : ℝ) * (P0.card : ℝ) := by
      have hcard_le_sum : (BadPairs.card : ℝ) ≤
          ∑ p ∈ P0, ∑ m ∈ Finset.Ioc M (2 * M),
            if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n + h)).card : ℝ)
            else 0 := by
        have hcard_eq : (BadPairs.card : ℝ) =
            ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
              if α m ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ m * n + h then (1 : ℝ) else 0 := by
          dsimp only [BadPairs]
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
        rw [hcard_eq]
        have hpt : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            (if α m ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ m * n + h then (1 : ℝ) else 0) ≤
            ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n + h then (1 : ℝ) else 0 := by
          intro m _ n _
          split_ifs with hc
          · obtain ⟨hαm, p, hp, hsq⟩ := hc
            have hsingle := Finset.single_le_sum
              (f := fun p => if α m ≠ 0 ∧ p ^ 2 ∣ m * n + h then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hp
            rwa [ite_eq_left ⟨hαm, hsq⟩] at hsingle
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                  ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n + h then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
          _ = ∑ p ∈ P0, ∑ m ∈ Finset.Ioc M (2 * M),
                if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n + h)).card : ℝ)
                else 0 := by
                rw [Finset.sum_comm]
                have hswap : ∀ m ∈ Finset.Ioc M (2 * M),
                    (∑ n ∈ Finset.Ioc N (2 * N), ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n + h then (1 : ℝ) else 0) =
                    ∑ p ∈ P0, ∑ n ∈ Finset.Ioc N (2 * N), if α m ≠ 0 ∧ p ^ 2 ∣ m * n + h then (1 : ℝ) else 0 :=
                  fun _ _ => Finset.sum_comm
                rw [← Finset.sum_comm, Finset.sum_congr rfl hswap, Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
                by_cases hαm : α m ≠ 0
                · rw [ite_eq_left hαm, Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun n _ => by simp [hαm]
                · rw [ite_eq_right hαm]
                  refine Finset.sum_eq_zero fun n _ => by simp [hαm]
      have hinner : ∀ p ∈ P0, ∀ m ∈ Finset.Ioc M (2 * M),
          (if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n + h)).card : ℝ)
            else 0) ≤ (N : ℝ) / ((p : ℝ) ^ 2) + 1 := by
        intro p hp m _
        by_cases hαm : α m ≠ 0
        · rw [ite_eq_left hαm]
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          have hpr := q1z hpj
          have hcop : Nat.Coprime (p ^ 2) h := (q5k hpj).pow_left 2
          have hcong := qao (q := m) (r := 1) (e := p ^ 2) (h := h) (N1 := N) (N2 := 2 * N)
            le_rfl (pow_pos hpr.pos 2) hcop (by omega)
          have hfilt : (Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n + h) =
              (Finset.Ioc N (2 * N)).filter (fun n => 1 ∣ n ∧ p ^ 2 ∣ m * n + h) := by
            ext n; simp
          rw [hfilt]
          simpa only [one_mul, Nat.cast_pow, show 2 * N - N = N by omega] using hcong
        · rw [ite_eq_right hαm]
          positivity
      have hsum_P0 : (∑ p ∈ P0, (1 / ((p : ℝ) ^ 2))) =
          ∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2)) := by
        dsimp only [P0]
        exact Finset.sum_biUnion fun j1 _ j2 _ hne => q3c (by omega) hne
      calc (BadPairs.card : ℝ)
          ≤ ∑ p ∈ P0, ∑ _m ∈ Finset.Ioc M (2 * M), ((N : ℝ) / ((p : ℝ) ^ 2) + 1) :=
            hcard_le_sum.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun m hm => hinner p hp m hm)
        _ = (M : ℝ) * (N : ℝ) * (∑ p ∈ P0, (1 / ((p : ℝ) ^ 2))) + (M : ℝ) * (P0.card : ℝ) := by
            have hMcard : (Finset.Ioc M (2 * M)).card = M := by rw [Nat.card_Ioc]; omega
            simp_rw [Finset.sum_const, hMcard, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]
            rw [Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun p _ => by ring
            · ring
        _ = (M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
              (M : ℝ) * (P0.card : ℝ) := by rw [hsum_P0]
    calc ‖∑ mn ∈ BadPairs, _‖
        ≤ ∑ _mn ∈ BadPairs, (2 * Cα * Cβ) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
      _ = (2 * Cα * Cβ) * (BadPairs.card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
            (M : ℝ) * (P0.card : ℝ)) := mul_le_mul_of_nonneg_left hcard_bd (by positivity)
  have hRsum_bd :
      ‖Rsum‖ ≤ q27 x h k J * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) *
          q68 x h k J M N α β j) := by
    let Qmax : ℤ → ℕ := fun j => ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1
    have hR_eq : Rsum = z_c ^ k * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q := by
      dsimp only [Rsum]
      congr 1
      have hreord :
          (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), cWt ((m * n + h) / a)) =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
            ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
              if a ∣ m * n + h then cWt ((m * n + h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
        have hinner : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), cWt ((m * n + h) / a) =
            ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
              if a ∣ m * n + h then cWt ((m * n + h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
          intro m _ n _
          rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_info := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha
          have hpart : (∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), (jv j a : ℂ)) = 1 := by
            rw [← Complex.ofReal_sum, qnj ha_info.1 (hK a ha), Complex.ofReal_one]
          by_cases hdvd : a ∣ m * n + h
          · simp_rw [ite_eq_left hdvd, show ∀ j : ℤ,
              cWt ((m * n + h) / a) * ((jv j a : ℂ) * α m * β n) =
                (jv j a : ℂ) * (α m * β n * cWt ((m * n + h) / a)) by intro j; ring]
            rw [← Finset.sum_mul, hpart, one_mul]
          · simp [hdvd]
        rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hinner m hm n hn]
        have hswap1 : ∀ m ∈ Finset.Ioc M (2 * M),
            (∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
              if a ∣ m * n + h then cWt ((m * n + h) / a) * ((jv j a : ℂ) * α m * β n) else 0) =
            ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J, ∑ n ∈ Finset.Ioc N (2 * N),
              if a ∣ m * n + h then cWt ((m * n + h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
          intro m _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hreord]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [q8c]
      simp_rw [Finset.mul_sum]
      have hswap2 :
          (∑ q ∈ Finset.Icc 1 (Qmax j), ∑ a ∈ jx x h k J, ∑ m ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ Finset.Ioc N (2 * N), cWt q * (if m * n + h = a * q then (jv j a : ℂ) * α m * β n else 0)) =
          ∑ a ∈ jx x h k J, ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            ∑ q ∈ Finset.Icc 1 (Qmax j), if m * n + h = a * q then cWt q * ((jv j a : ℂ) * α m * β n) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hswap2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun m hm =>
        Finset.sum_congr rfl fun n hn => ?_
      have ha_info := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha
      have hm' := Finset.mem_Ioc.mp hm
      have hn' := Finset.mem_Ioc.mp hn
      by_cases hjv : jv j a = 0
      · simp [hjv]
      · have hjv_bd := q0v hjv
        by_cases hdvd : a ∣ m * n + h
        · rw [ite_eq_left hdvd]
          let q0 : ℕ := (m * n + h) / a
          have hmul : m * n + h = a * q0 := (Nat.mul_div_cancel' hdvd).symm
          have hq0_pos : 1 ≤ q0 := Nat.div_pos (Nat.le_of_dvd (by nlinarith) hdvd) ha_info.1
          have hq0_le : q0 ≤ Qmax j := by
            dsimp only [Qmax]
            have hle_div : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
              have haq_le : a * q0 ≤ 4 * M * N + h := by rw [← hmul]; nlinarith [hm'.2, hn'.2]
              calc (q0 : ℝ) * (2 : ℝ) ^ j
                  ≤ (q0 : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hjv_bd.2.1.le (Nat.cast_nonneg q0)
                _ = ((a * q0 : ℕ) : ℝ) := by rw [Nat.cast_mul]; ring
                _ ≤ ((4 * M * N + h : ℕ) : ℝ) := by exact_mod_cast haq_le
            exact (Nat.le_floor hle_div).trans (Nat.le_succ _)
          symm
          rw [Finset.sum_eq_single q0]
          · rw [ite_eq_left hmul]
          · intro q _ hqne
            rw [ite_eq_right]
            intro heq
            exact hqne (Nat.eq_of_mul_eq_mul_left ha_info.1 (heq.symm.trans hmul))
          · intro hnot
            exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hq0_pos, hq0_le⟩))
        · rw [ite_eq_right hdvd]
          symm
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [ite_eq_right]
          intro heq
          exact hdvd ⟨q, heq⟩
    rw [hR_eq, norm_mul, norm_pow]
    have hzk : ‖z_c‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z_c) hz
    have hstep1 : ‖z_c‖ ^ k * ‖∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q‖ ≤
        ‖∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
          ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q‖ :=
      (mul_le_mul_of_nonneg_right hzk (norm_nonneg _)).trans_eq (one_mul _)
    refine hstep1.trans ?_
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hcs : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q‖ ^ 2 ≤
        (Qmax j : ℝ) * ∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2 := by
      have htri : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q‖ ≤
          ∑ q ∈ Finset.Icc 1 (Qmax j), (1 : ℝ) * ‖q8c x h k J M N α β j q‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [norm_mul, one_mul]
        exact (mul_le_mul_of_nonneg_right (hcWt_le_one q) (norm_nonneg _)).trans_eq (one_mul _)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (Qmax j)) (fun _ => (1 : ℝ))
        (fun q => ‖q8c x h k J M N α β j q‖)
      have hone_sum : (∑ _q ∈ Finset.Icc 1 (Qmax j), (1 : ℝ) ^ 2) = (Qmax j : ℝ) := by simp
      rw [hone_sum] at hsq
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hq68_eq : (q27 x h k J) ^ 2 * q68 x h k J M N α β j =
        ∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2 := by
      dsimp only [q68, Qmax]
      rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hV, add_neg_cancel, Real.rpow_zero, one_mul]
    have hsq_le : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c x h k J M N α β j q‖ ^ 2 ≤
        (q27 x h k J * Real.sqrt ((Qmax j : ℝ) * q68 x h k J M N α β j)) ^ 2 := by
      have hq68_nn : 0 ≤ q68 x h k J M N α β j :=
        mul_nonneg (Real.rpow_nonneg hV.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hq68_nn)]
      calc _ ≤ (Qmax j : ℝ) * ∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2 := hcs
        _ = (q27 x h k J) ^ 2 * ((Qmax j : ℝ) * q68 x h k J M N α β j) := by rw [← hq68_eq]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hV.le (Real.sqrt_nonneg _))).mp hsq_le
  have htri := norm_le_norm_sub_add (q5t_plus flat x h k J M N α β z_c) Rsum
  linarith only [htri, hdiff_bd, hRsum_bd]

private lemma card_Ioc_dvd_mul_sub_le {m e h N : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e h)
    (hgt : h < m * (N + 1)) :
    (((Finset.Ioc N (2 * N)).filter (fun n => e ∣ m * n - h)).card : ℝ) ≤
      (N : ℝ) / (e : ℝ) + 1 := by
  let S : Finset ℕ := (Finset.Ioc N (2 * N)).filter (fun n => e ∣ m * n - h)
  have hepos : 0 < e := by omega
  by_cases hcop_em : Nat.Coprime e m
  · let f : ℕ → ℕ := fun n => (n - (N + 1)) / e
    have hmaps : Set.MapsTo f S (Finset.range (N / e + 1)) := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hinj : Set.InjOn f S := by
      intro n1 h1 n2 h2 heq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hn1 := Finset.mem_Ioc.mp h1'.1
      have hn2 := Finset.mem_Ioc.mp h2'.1
      wlog hle : n1 ≤ n2 generalizing n1 n2
      · exact (this h2 h1 heq.symm h2' h1' hn2 hn1 (le_of_not_ge hle)).symm
      have hle1 : h ≤ m * n1 := by
        have : m * (N + 1) ≤ m * n1 := Nat.mul_le_mul_left m (by omega)
        omega
      have hle2 : m * n1 ≤ m * n2 := Nat.mul_le_mul_left m hle
      have hsub_eq : (m * n2 - h) - (m * n1 - h) = m * (n2 - n1) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd_mul : e ∣ m * (n2 - n1) := by
        rw [← hsub_eq]
        exact Nat.dvd_sub h2'.2 h1'.2
      have hdvd_diff : e ∣ n2 - n1 := hcop_em.dvd_of_dvd_mul_left hdvd_mul
      rcases hdvd_diff with ⟨t, ht⟩
      have hsplit : n2 - (N + 1) = (n1 - (N + 1)) + e * t := by omega
      have hdiv_eq : (n2 - (N + 1)) / e = (n1 - (N + 1)) / e + t := by
        rw [hsplit, Nat.add_mul_div_left _ _ hepos]
      dsimp only [f] at heq
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hcard_le : S.card ≤ N / e + 1 := by
      simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmaps hinj
    have hcast : (S.card : ℝ) ≤ ((N / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    have hdiv_le : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / (e : ℝ) := Nat.cast_div_le
    linarith
  · have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Ioc.mp hn'.1
      have hle : h ≤ m * n := by
        have : m * (N + 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
        omega
      let d : ℕ := Nat.gcd e m
      have hd_e : d ∣ e := Nat.gcd_dvd_left e m
      have hd_m : d ∣ m := Nat.gcd_dvd_right e m
      have hd_sub : d ∣ m * n - h := hd_e.trans hn'.2
      have hd_mn : d ∣ m * n := hd_m.trans (dvd_mul_right m n)
      have hh_eq : h = m * n - (m * n - h) := by omega
      have hd_h : d ∣ h := by rw [hh_eq]; exact Nat.dvd_sub hd_mn hd_sub
      have hd_1 : d ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hd_e hd_h
      exact hcop_em (Nat.dvd_one.mp hd_1)
    change (S.card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

lemma qmo_minus (flat : Bool) {x h k M N : ℕ} (hx : 16 ≤ x) (_hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h_lt : h < M * N)
    {J : Finset ℕ} (he : J ⊆ Finset.range (q6j x)) (hcard : J.card = 3 * k)
    {α β : ℕ → ℂ} {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (_hsupp : ∀ m ∈ Finset.Ioc M (2 * M), α m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p)
    (hV : 0 < q27 x h k J)
    {K : ℕ} (hK : ∀ a ∈ jx x h k J, a < 2 ^ K)
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) :
    ‖q5t_minus flat x h k J M N α β z_c‖ ≤
      2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
        (M : ℝ) * (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ)) +
      q27 x h k J * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) *
          q68_comp x h k J M N α β j) := by
  let P0 : Finset ℕ := (q0i J k).biUnion (fun j => q02 x h j)
  let cWt : ℕ → ℂ := fun q =>
    multWeight flat z_c q * (q6w x h k J q : ℂ) / (q7b x h k J q : ℂ)
  have hcWt_le_inv : ∀ q : ℕ, ‖cWt q‖ ≤ 1 / q7b x h k J q := by
    intro q
    dsimp only [cWt]
    have hq7_pos : 0 < q7b x h k J q :=
      Finset.prod_pos fun j _ => by exact_mod_cast Nat.succ_pos _
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq7_pos]
    refine div_le_div_of_nonneg_right ?_ hq7_pos.le
    have h1 : ‖multWeight flat z_c q‖ ≤ 1 := norm_multWeight_le_one hz q
    have h2 : |q6w x h k J q| ≤ 1 := qfl x h k J q
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hcWt_le_one : ∀ q : ℕ, ‖cWt q‖ ≤ 1 := by
    intro q
    have hq7_ge1 : 1 ≤ q7b x h k J q := by
      have hnat : 1 ≤ ∏ j ∈ q0i J k, (q3m x h j q + 1) :=
        Finset.one_le_prod fun _ _ => Nat.succ_pos _
      simpa only [q7b, Nat.cast_prod] using
        (show (1 : ℝ) ≤ ((∏ j ∈ q0i J k, (q3m x h j q + 1) : ℕ) : ℝ) by exact_mod_cast hnat)
    have hinv : 1 / q7b x h k J q ≤ 1 := by
      rw [div_le_one (zero_lt_one.trans_le hq7_ge1)]
      exact hq7_ge1
    exact (hcWt_le_inv q).trans hinv
  let Rsum : ℂ := z_c ^ k * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
    α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), cWt ((m * n - h) / a)
  have hdiff_bd :
      ‖q5t_minus flat x h k J M N α β z_c - Rsum‖ ≤
        2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
          (M : ℝ) * (P0.card : ℝ)) := by
    let BadPairs := ((Finset.Ioc M (2 * M)) ×ˢ (Finset.Ioc N (2 * N))).filter
      (fun mn => α mn.1 ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ mn.1 * mn.2 - h)
    have hdiff_eq : q5t_minus flat x h k J M N α β z_c - Rsum =
        ∑ mn ∈ BadPairs, α mn.1 * β mn.2 *
          (multWeight flat z_c (mn.1 * mn.2 - h) *
            (q1f x h k J (mn.1 * mn.2 - h) : ℂ) -
            z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 - h),
              cWt ((mn.1 * mn.2 - h) / a)) := by
      have hall : q5t_minus flat x h k J M N α β z_c - Rsum =
          ∑ mn ∈ (Finset.Ioc M (2 * M)) ×ˢ (Finset.Ioc N (2 * N)), α mn.1 * β mn.2 *
            (multWeight flat z_c (mn.1 * mn.2 - h) *
              (q1f x h k J (mn.1 * mn.2 - h) : ℂ) -
              z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 - h),
                cWt ((mn.1 * mn.2 - h) / a)) := by
        dsimp only [q5t_minus, Rsum]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hall]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨m, n⟩ hmn hnot => ?_
      by_cases hα0 : α m = 0
      · simp [hα0]
      · have hprod := Finset.mem_product.mp hmn
        have hm' := Finset.mem_Ioc.mp hprod.1
        have hn' := Finset.mem_Ioc.mp hprod.2
        have hv1 : 1 ≤ m * n - h := by
          have : M * N < m * n := Nat.mul_lt_mul_of_lt_of_lt hm'.1 hn'.1
          omega
        have hnonsq : ∀ j ∈ q0i J k, ∀ p ∈ q02 x h j, ¬ (p ^ 2 ∣ m * n - h) := by
          intro j hj p hp hsq
          apply hnot
          exact Finset.mem_filter.mpr ⟨hmn, hα0, p, Finset.mem_biUnion.mpr ⟨j, hj, hp⟩, hsq⟩
        have hpe := qpe_mult flat (by omega : 1 ≤ x) hv1 he hcard hnonsq z_c
        rw [hpe, sub_self, mul_zero]
    rw [hdiff_eq]
    have hterm_bd : ∀ mn ∈ BadPairs,
        ‖α mn.1 * β mn.2 *
          (multWeight flat z_c (mn.1 * mn.2 - h) *
            (q1f x h k J (mn.1 * mn.2 - h) : ℂ) -
            z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ mn.1 * mn.2 - h),
              cWt ((mn.1 * mn.2 - h) / a))‖ ≤ 2 * Cα * Cβ := by
      intro ⟨m, n⟩ hmn
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hmn).1
      rw [norm_mul, norm_mul]
      have hαβ : ‖α m‖ * ‖β n‖ ≤ Cα * Cβ :=
        mul_le_mul (hα m hprod.1) (hβ n hprod.2) (norm_nonneg _) hCα
      have htwo : ‖multWeight flat z_c (m * n - h) *
          (q1f x h k J (m * n - h) : ℂ) -
          z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h),
            cWt ((m * n - h) / a)‖ ≤ 2 := by
        have h1 : ‖multWeight flat z_c (m * n - h) *
            (q1f x h k J (m * n - h) : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hpow : ‖multWeight flat z_c (m * n - h)‖ ≤ 1 := norm_multWeight_le_one hz _
          have hq1 : |q1f x h k J (m * n - h)| ≤ 1 := by unfold q1f; split_ifs <;> norm_num
          exact (mul_le_mul hpow hq1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have h2 : ‖z_c ^ k * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h),
            cWt ((m * n - h) / a)‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          have hzk : ‖z_c‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z_c) hz
          have hsum_le : ‖∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h),
              cWt ((m * n - h) / a)‖ ≤ 1 := by
            calc ‖∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), cWt ((m * n - h) / a)‖
                ≤ ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), ‖cWt ((m * n - h) / a)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h),
                    1 / q7b x h k J ((m * n - h) / a) :=
                  Finset.sum_le_sum fun a _ => hcWt_le_inv _
              _ ≤ 1 := qok (by omega : 1 ≤ x) J (m * n - h)
          exact (mul_le_mul hzk hsum_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (norm_sub_le _ _).trans (by linarith)
      calc ‖α m‖ * ‖β n‖ * _ ≤ (Cα * Cβ) * 2 :=
            mul_le_mul hαβ htwo (norm_nonneg _) (mul_nonneg hCα hCβ)
        _ = 2 * Cα * Cβ := by ring
    have hcard_bd : (BadPairs.card : ℝ) ≤
        (M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
        (M : ℝ) * (P0.card : ℝ) := by
      have hcard_le_sum : (BadPairs.card : ℝ) ≤
          ∑ p ∈ P0, ∑ m ∈ Finset.Ioc M (2 * M),
            if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n - h)).card : ℝ)
            else 0 := by
        have hcard_eq : (BadPairs.card : ℝ) =
            ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
              if α m ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ m * n - h then (1 : ℝ) else 0 := by
          dsimp only [BadPairs]
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
        rw [hcard_eq]
        have hpt : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            (if α m ≠ 0 ∧ ∃ p ∈ P0, p ^ 2 ∣ m * n - h then (1 : ℝ) else 0) ≤
            ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n - h then (1 : ℝ) else 0 := by
          intro m _ n _
          split_ifs with hc
          · obtain ⟨hαm, p, hp, hsq⟩ := hc
            have hsingle := Finset.single_le_sum
              (f := fun p => if α m ≠ 0 ∧ p ^ 2 ∣ m * n - h then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hp
            rwa [ite_eq_left ⟨hαm, hsq⟩] at hsingle
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                  ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n - h then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
          _ = ∑ p ∈ P0, ∑ m ∈ Finset.Ioc M (2 * M),
                if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n - h)).card : ℝ)
                else 0 := by
                rw [Finset.sum_comm]
                have hswap : ∀ m ∈ Finset.Ioc M (2 * M),
                    (∑ n ∈ Finset.Ioc N (2 * N), ∑ p ∈ P0, if α m ≠ 0 ∧ p ^ 2 ∣ m * n - h then (1 : ℝ) else 0) =
                    ∑ p ∈ P0, ∑ n ∈ Finset.Ioc N (2 * N), if α m ≠ 0 ∧ p ^ 2 ∣ m * n - h then (1 : ℝ) else 0 :=
                  fun _ _ => Finset.sum_comm
                rw [← Finset.sum_comm, Finset.sum_congr rfl hswap, Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
                by_cases hαm : α m ≠ 0
                · rw [ite_eq_left hαm, Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun n _ => by simp [hαm]
                · rw [ite_eq_right hαm]
                  refine Finset.sum_eq_zero fun n _ => by simp [hαm]
      have hinner : ∀ p ∈ P0, ∀ m ∈ Finset.Ioc M (2 * M),
          (if α m ≠ 0 then (((Finset.Ioc N (2 * N)).filter (fun n => p ^ 2 ∣ m * n - h)).card : ℝ)
            else 0) ≤ (N : ℝ) / ((p : ℝ) ^ 2) + 1 := by
        intro p hp m hm
        by_cases hαm : α m ≠ 0
        · rw [ite_eq_left hαm]
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          have hpr := q1z hpj
          have hcop : Nat.Coprime (p ^ 2) h := (q5k hpj).pow_left 2
          have hm' := Finset.mem_Ioc.mp hm
          have hgt : h < m * (N + 1) := by
            have : M * N < m * (N + 1) := Nat.mul_lt_mul_of_lt_of_lt hm'.1 (Nat.lt_succ_self N)
            omega
          simpa only [Nat.cast_pow] using
            card_Ioc_dvd_mul_sub_le (m := m) (e := p ^ 2) (h := h) (N := N) (pow_pos hpr.pos 2) hcop hgt
        · rw [ite_eq_right hαm]
          positivity
      have hsum_P0 : (∑ p ∈ P0, (1 / ((p : ℝ) ^ 2))) =
          ∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2)) := by
        dsimp only [P0]
        exact Finset.sum_biUnion fun j1 _ j2 _ hne => q3c (by omega) hne
      calc (BadPairs.card : ℝ)
          ≤ ∑ p ∈ P0, ∑ _m ∈ Finset.Ioc M (2 * M), ((N : ℝ) / ((p : ℝ) ^ 2) + 1) :=
            hcard_le_sum.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun m hm => hinner p hp m hm)
        _ = (M : ℝ) * (N : ℝ) * (∑ p ∈ P0, (1 / ((p : ℝ) ^ 2))) + (M : ℝ) * (P0.card : ℝ) := by
            have hMcard : (Finset.Ioc M (2 * M)).card = M := by rw [Nat.card_Ioc]; omega
            simp_rw [Finset.sum_const, hMcard, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]
            rw [Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun p _ => by ring
            · ring
        _ = (M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
              (M : ℝ) * (P0.card : ℝ) := by rw [hsum_P0]
    calc ‖∑ mn ∈ BadPairs, _‖
        ≤ ∑ _mn ∈ BadPairs, (2 * Cα * Cβ) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
      _ = (2 * Cα * Cβ) * (BadPairs.card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * Cα * Cβ * ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
            (M : ℝ) * (P0.card : ℝ)) := mul_le_mul_of_nonneg_left hcard_bd (by positivity)
  have hRsum_bd :
      ‖Rsum‖ ≤ q27 x h k J * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) *
          q68_comp x h k J M N α β j) := by
    let Qmax : ℤ → ℕ := fun j => ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1
    have hR_eq : Rsum = z_c ^ k * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ)) := by
      dsimp only [Rsum]
      congr 1
      have hreord :
          (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), cWt ((m * n - h) / a)) =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
            ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
              if a ∣ m * n - h then cWt ((m * n - h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
        have hinner : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            α m * β n * ∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), cWt ((m * n - h) / a) =
            ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
              if a ∣ m * n - h then cWt ((m * n - h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
          intro m _ n _
          rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_info := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha
          have hpart : (∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), (jv j a : ℂ)) = 1 := by
            rw [← Complex.ofReal_sum, qnj ha_info.1 (hK a ha), Complex.ofReal_one]
          by_cases hdvd : a ∣ m * n - h
          · simp_rw [ite_eq_left hdvd, show ∀ j : ℤ,
              cWt ((m * n - h) / a) * ((jv j a : ℂ) * α m * β n) =
                (jv j a : ℂ) * (α m * β n * cWt ((m * n - h) / a)) by intro j; ring]
            rw [← Finset.sum_mul, hpart, one_mul]
          · simp [hdvd]
        rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hinner m hm n hn]
        have hswap1 : ∀ m ∈ Finset.Ioc M (2 * M),
            (∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J,
              if a ∣ m * n - h then cWt ((m * n - h) / a) * ((jv j a : ℂ) * α m * β n) else 0) =
            ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), ∑ a ∈ jx x h k J, ∑ n ∈ Finset.Ioc N (2 * N),
              if a ∣ m * n - h then cWt ((m * n - h) / a) * ((jv j a : ℂ) * α m * β n) else 0 := by
          intro m _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hreord]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [q8c_comp]
      simp_rw [Finset.mul_sum]
      have hswap2 :
          (∑ q ∈ Finset.Icc 1 (Qmax j), ∑ a ∈ jx x h k J, ∑ m ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ Finset.Ioc N (2 * N),
              cWt q * (if (h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q : ℤ) then (jv j a : ℂ) * α m * β n else 0)) =
          ∑ a ∈ jx x h k J, ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            ∑ q ∈ Finset.Icc 1 (Qmax j),
              if (h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q : ℤ) then cWt q * ((jv j a : ℂ) * α m * β n) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hswap2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun m hm =>
        Finset.sum_congr rfl fun n hn => ?_
      have ha_info := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha
      have hm' := Finset.mem_Ioc.mp hm
      have hn' := Finset.mem_Ioc.mp hn
      have hmn_gt : h < m * n := lt_trans h_lt (Nat.mul_lt_mul_of_lt_of_lt hm'.1 hn'.1)
      have heq_iff : ∀ q : ℕ, ((h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q : ℤ)) ↔ m * n - h = a * q := by
        intro q
        have hsub : ((m * n - h : ℕ) : ℤ) = (m * n : ℤ) - (h : ℤ) := by
          have : (m * n - h) + h = m * n := Nat.sub_add_cancel (le_of_lt hmn_gt)
          have hcast : ((m * n - h : ℕ) : ℤ) + (h : ℤ) = (m * n : ℤ) := by exact_mod_cast this
          linarith
        constructor
        · intro heq
          have haq : ((a * q : ℕ) : ℤ) = ((m * n - h : ℕ) : ℤ) := by
            push_cast [hsub]; linarith
          exact (Int.ofNat.inj haq).symm
        · intro heq
          have haq : ((m * n - h : ℕ) : ℤ) = ((a * q : ℕ) : ℤ) := by exact_mod_cast heq
          rw [hsub] at haq
          push_cast at haq
          linarith
      by_cases hjv : jv j a = 0
      · simp [hjv]
      · have hjv_bd := q0v hjv
        by_cases hdvd : a ∣ m * n - h
        · rw [ite_eq_left hdvd]
          let q0 : ℕ := (m * n - h) / a
          have hmul : m * n - h = a * q0 := (Nat.mul_div_cancel' hdvd).symm
          have hq0_pos : 1 ≤ q0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) ha_info.1
          have hq0_le : q0 ≤ Qmax j := by
            dsimp only [Qmax]
            have hle_div : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
              have haq_le : a * q0 ≤ 4 * M * N + h := by
                rw [← hmul]
                have : m * n ≤ 4 * M * N := by nlinarith [hm'.2, hn'.2]
                omega
              calc (q0 : ℝ) * (2 : ℝ) ^ j
                  ≤ (q0 : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hjv_bd.2.1.le (Nat.cast_nonneg q0)
                _ = ((a * q0 : ℕ) : ℝ) := by rw [Nat.cast_mul]; ring
                _ ≤ ((4 * M * N + h : ℕ) : ℝ) := by exact_mod_cast haq_le
            exact (Nat.le_floor hle_div).trans (Nat.le_succ _)
          symm
          rw [Finset.sum_eq_single q0]
          · rw [ite_eq_left ((heq_iff q0).mpr hmul)]
          · intro q _ hqne
            rw [ite_eq_right]
            intro heq
            exact hqne (Nat.eq_of_mul_eq_mul_left ha_info.1 (((heq_iff q).mp heq).symm.trans hmul))
          · intro hnot
            exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hq0_pos, hq0_le⟩))
        · rw [ite_eq_right hdvd]
          symm
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [ite_eq_right]
          intro heq
          exact hdvd ⟨q, (heq_iff q).mp heq⟩
    rw [hR_eq, norm_mul, norm_pow]
    have hzk : ‖z_c‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z_c) hz
    have hstep1 : ‖z_c‖ ^ k * ‖∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
        ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ))‖ ≤
        ‖∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
          ∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ))‖ :=
      (mul_le_mul_of_nonneg_right hzk (norm_nonneg _)).trans_eq (one_mul _)
    refine hstep1.trans ?_
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hcs : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ))‖ ^ 2 ≤
        (Qmax j : ℝ) * ∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c_comp x h k J M N α β j (-(q : ℤ))‖ ^ 2 := by
      have htri : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ))‖ ≤
          ∑ q ∈ Finset.Icc 1 (Qmax j), (1 : ℝ) * ‖q8c_comp x h k J M N α β j (-(q : ℤ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [norm_mul, one_mul]
        exact (mul_le_mul_of_nonneg_right (hcWt_le_one q) (norm_nonneg _)).trans_eq (one_mul _)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (Qmax j)) (fun _ => (1 : ℝ))
        (fun q => ‖q8c_comp x h k J M N α β j (-(q : ℤ))‖)
      have hone_sum : (∑ _q ∈ Finset.Icc 1 (Qmax j), (1 : ℝ) ^ 2) = (Qmax j : ℝ) := by simp
      rw [hone_sum] at hsq
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hsub_sum :
        (∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c_comp x h k J M N α β j (-(q : ℤ))‖ ^ 2) ≤
        ∑ q ∈ Finset.Icc (-(⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℤ))
            (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℤ),
          ‖q8c_comp x h k J M N α β j q‖ ^ 2 := by
      let f : ℕ → ℤ := fun q => -(q : ℤ)
      have hinj : Set.InjOn f (Finset.Icc 1 (Qmax j)) := by
        intro q1 _ q2 _ heq
        dsimp only [f] at heq
        omega
      have himg_eq :
          (∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c_comp x h k J M N α β j (f q)‖ ^ 2) =
          ∑ q ∈ (Finset.Icc 1 (Qmax j)).image f, ‖q8c_comp x h k J M N α β j q‖ ^ 2 :=
        (Finset.sum_image (f := fun q : ℤ => ‖q8c_comp x h k J M N α β j q‖ ^ 2) hinj).symm
      rw [himg_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      have hq' := Finset.mem_Icc.mp hq
      dsimp only [f, Qmax] at hq' ⊢
      rw [Finset.mem_Icc]
      omega
    have hq68_eq : (q27 x h k J) ^ 2 * q68_comp x h k J M N α β j =
        ∑ q ∈ Finset.Icc (-(⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℤ))
            (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℤ),
          ‖q8c_comp x h k J M N α β j q‖ ^ 2 := by
      dsimp only [q68_comp]
      rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hV, add_neg_cancel, Real.rpow_zero, one_mul]
    have hsq_le : ‖∑ q ∈ Finset.Icc 1 (Qmax j), cWt q * q8c_comp x h k J M N α β j (-(q : ℤ))‖ ^ 2 ≤
        (q27 x h k J * Real.sqrt ((Qmax j : ℝ) * q68_comp x h k J M N α β j)) ^ 2 := by
      have hq68_nn : 0 ≤ q68_comp x h k J M N α β j :=
        mul_nonneg (Real.rpow_nonneg hV.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hq68_nn)]
      calc _ ≤ (Qmax j : ℝ) * ∑ q ∈ Finset.Icc 1 (Qmax j), ‖q8c_comp x h k J M N α β j (-(q : ℤ))‖ ^ 2 := hcs
        _ ≤ (Qmax j : ℝ) * ((q27 x h k J) ^ 2 * q68_comp x h k J M N α β j) :=
            mul_le_mul_of_nonneg_left (hsub_sum.trans_eq hq68_eq.symm) (Nat.cast_nonneg _)
        _ = (q27 x h k J) ^ 2 * ((Qmax j : ℝ) * q68_comp x h k J M N α β j) := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hV.le (Real.sqrt_nonneg _))).mp hsq_le
  have htri := norm_le_norm_sub_add (q5t_minus flat x h k J M N α β z_c) Rsum
  linarith only [htri, hdiff_bd, hRsum_bd]

/-! ### 3. Elementary asymptotic threshold and dyadic-box helpers -/

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma exists_poly_log_le_rpow (C A δ : ℝ) (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x : ℕ, x0 ≤ x → C * (Real.log (x : ℝ)) ^ A ≤ (x : ℝ) ^ δ := by
  have hlim : Filter.Tendsto (fun t : ℝ => C * (Real.log t) ^ A / t ^ δ) Filter.atTop (nhds 0) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop A hδ).tendsto_div_nhds_zero
    simpa [mul_div_assoc] using hlo.const_mul C
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨max 16 (Nat.ceil X + 1), le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_ge_X : X ≤ (x : ℝ) :=
    (Nat.le_ceil X).trans (by exact_mod_cast ((le_max_right 16 _).trans hx |> Nat.le_of_succ_le))
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlt := hX (x : ℝ) hx_ge_X
  exact (div_le_one (Real.rpow_pos_of_pos hxpos δ)).mp hlt.le

lemma exists_poly_log_le_exp_rpow (C A α : ℝ) (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x : ℕ, x0 ≤ x →
      C * (Real.log (x : ℝ)) ^ A ≤ Real.exp ((Real.log (x : ℝ)) ^ α) := by
  let N : ℕ := Nat.ceil (max 0 (A / α)) + 1
  have hlim : Filter.Tendsto (fun u : ℝ => C * u ^ N * Real.exp (-u)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    simpa [mul_assoc] using h1.const_mul C
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨U, hU⟩ := hev
  let U1 : ℝ := max U 2
  let L0 : ℝ := U1 ^ (1 / α)
  refine ⟨max 16 (Nat.ceil (Real.exp (max L0 2)) + 1), le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hL_ge : max L0 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp (max L0 2) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 16 _).trans hx |> Nat.le_of_succ_le))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL2 : 2 ≤ Real.log (x : ℝ) := (le_max_right L0 2).trans hL_ge
  have hL1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  let u : ℝ := (Real.log (x : ℝ)) ^ α
  have hu_ge_U1 : U1 ≤ u := by
    have hU1_pos : 0 < U1 := lt_of_lt_of_le (by norm_num) (le_max_right U 2)
    have h1 : L0 ≤ Real.log (x : ℝ) := (le_max_left L0 2).trans hL_ge
    have h2 : L0 ^ α ≤ u := Real.rpow_le_rpow (Real.rpow_nonneg hU1_pos.le _) h1 hα.le
    have h3 : L0 ^ α = U1 := by
      dsimp only [L0]
      rw [← Real.rpow_mul hU1_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    linarith
  have hu_ge_U : U ≤ u := (le_max_left U 2).trans hu_ge_U1
  have hlt := hU u hu_ge_U
  have hpow_le : (Real.log (x : ℝ)) ^ A ≤ u ^ N := by
    have hN_ge : A ≤ (N : ℝ) * α := by
      have h1 : A / α ≤ (N : ℝ) :=
        (le_max_right 0 (A / α)).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
      exact (div_le_iff₀ hα).mp h1
    calc (Real.log (x : ℝ)) ^ A
        ≤ (Real.log (x : ℝ)) ^ ((N : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hL1 hN_ge
      _ = ((Real.log (x : ℝ)) ^ α) ^ (N : ℝ) := by rw [mul_comm, Real.rpow_mul hLpos.le]
      _ = u ^ N := Real.rpow_natCast u N
  have hmul_le : C * (Real.log (x : ℝ)) ^ A * Real.exp (-u) ≤ 1 := by
    calc C * (Real.log (x : ℝ)) ^ A * Real.exp (-u)
        ≤ C * u ^ N * Real.exp (-u) := by gcongr
      _ ≤ 1 := hlt.le
  rw [Real.exp_neg] at hmul_le
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hfinal := mul_le_mul_of_nonneg_right hmul_le hexp_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at hfinal
  exact hfinal

lemma exists_exp_log_rpow_le_rpow (C α δ : ℝ) (_hC : 0 ≤ C)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x : ℕ, x0 ≤ x →
      C * Real.exp ((Real.log (x : ℝ)) ^ α) ≤ (x : ℝ) ^ δ := by
  have hpos : 0 < 1 - α := by linarith
  let K : ℝ := max (Real.log (max C 1)) 0
  let L1 : ℝ := max (max 2 ((2 / δ) ^ (1 / (1 - α)))) (2 * K / δ)
  refine ⟨max 16 (Nat.ceil (Real.exp L1) + 1), le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_ge : L1 ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp L1 ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 16 _).trans hx |> Nat.le_of_succ_le))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL2 : 2 ≤ Real.log (x : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hK_le : K ≤ (δ / 2) * Real.log (x : ℝ) := by
    have h1 : 2 * K / δ ≤ Real.log (x : ℝ) := (le_max_right _ _).trans hL_ge
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  have hpow_le : (Real.log (x : ℝ)) ^ α ≤ (δ / 2) * Real.log (x : ℝ) := by
    have h1 : (2 / δ) ^ (1 / (1 - α)) ≤ Real.log (x : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    have h2 : 2 / δ ≤ (Real.log (x : ℝ)) ^ (1 - α) := by
      have h2d : 0 < 2 / δ := by positivity
      have hstep := Real.rpow_le_rpow (Real.rpow_nonneg h2d.le _) h1 hpos.le
      rw [← Real.rpow_mul h2d.le, one_div_mul_cancel hpos.ne', Real.rpow_one] at hstep
      exact hstep
    have h3 : 2 ≤ δ * (Real.log (x : ℝ)) ^ (1 - α) := by
      have := (div_le_iff₀ hδ).mp h2
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hLpos.le α)
    rw [mul_assoc, ← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h4
    linarith
  have hC_le : C ≤ Real.exp K := by
    calc C ≤ max C 1 := le_max_left C 1
      _ = Real.exp (Real.log (max C 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C 1))).symm
      _ ≤ Real.exp K := Real.exp_le_exp.mpr (le_max_left _ _)
  calc C * Real.exp ((Real.log (x : ℝ)) ^ α)
      ≤ Real.exp K * Real.exp ((Real.log (x : ℝ)) ^ α) :=
        mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    _ = Real.exp (K + (Real.log (x : ℝ)) ^ α) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (x : ℝ) ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]

lemma mem_jx_le_q1n_pow {x h k : ℕ} (hx : 16 ≤ x) {J : Finset ℕ}
    (hJ : J ∈ (Finset.range (q6j x)).powersetCard (3 * k)) {a : ℕ} (ha : a ∈ jx x h k J) :
    a ≤ (q1n x) ^ k := by
  have hsub : J ⊆ Finset.range (q6j x) := (Finset.mem_powersetCard.mp hJ).1
  have hcard : J.card = 3 * k := (Finset.mem_powersetCard.mp hJ).2
  have hgen : ∀ (L : List ℕ), (∀ j ∈ L, j < q6j x) → ∀ b ∈ q15 x h L, b ≤ (q1n x) ^ L.length := by
    intro L
    induction L with
    | nil =>
      intro _ b hb
      rw [q15, Finset.mem_singleton] at hb
      subst hb
      simp
    | cons j rest ih =>
      intro hL b hb
      rw [q15, Finset.mem_image] at hb
      rcases hb with ⟨⟨p, b'⟩, hmem, rfl⟩
      rw [Finset.mem_product] at hmem
      have hp : p ≤ q1n x := q9q hx (hL j List.mem_cons_self) hmem.1
      have hb' : b' ≤ (q1n x) ^ rest.length :=
        ih (fun j' hj' => hL j' (List.mem_cons_of_mem j hj')) b' hmem.2
      rw [List.length_cons, pow_succ']
      exact Nat.mul_le_mul hp hb'
  have hL : ∀ j ∈ (q0i J k).sort (· ≤ ·), j < q6j x := by
    intro j hj
    exact Finset.mem_range.mp (hsub (q5m hcard ((Finset.mem_sort (· ≤ ·)).mp hj)))
  have hbd := hgen ((q0i J k).sort (· ≤ ·)) hL a ha
  rwa [Finset.length_sort, qb3 hcard] at hbd

lemma q27_bounds {x h k : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (Finset.range (q6j x)).powersetCard (3 * k))
    (hmert : ∀ j < q6j x, (1 / 8 : ℝ) ≤ (∑ p ∈ q02 x h j, (1 / (p : ℝ))) ∧
      (∑ p ∈ q02 x h j, (1 / (p : ℝ))) ≤ 3) :
    0 < q27 x h k J ∧ q27 x h k J ≤ (3 : ℝ) ^ k := by
  have hsub : J ⊆ Finset.range (q6j x) := (Finset.mem_powersetCard.mp hJ).1
  have hcard : J.card = 3 * k := (Finset.mem_powersetCard.mp hJ).2
  unfold q27
  constructor
  · refine Finset.prod_pos fun j hj => ?_
    have hj' : j < q6j x := Finset.mem_range.mp (hsub (q5m hcard hj))
    linarith [(hmert j hj').1]
  · calc ∏ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / (p : ℝ))
        ≤ ∏ _j ∈ q0i J k, (3 : ℝ) := by
          gcongr with j hj
          exact (hmert j (Finset.mem_range.mp (hsub (q5m hcard hj)))).2
      _ = (3 : ℝ) ^ k := by rw [Finset.prod_const, qb3 hcard]

lemma alpha_mul_cpow_eq (Z h m : ℕ) (v0 : ℝ) :
    ((((ArithmeticFunction.moebius m : ℝ) * q07 Z h m : ℝ) : ℂ) * (m : ℂ) ^ ((v0 : ℂ) * I)) =
      (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * I) := by
  unfold q07 q2z q25
  split_ifs <;> simp

lemma dyadic_sum_Ioc_complex {U N : ℕ} (hU : 1 ≤ U) (f : ℕ → ℂ)
    (hzero : ∀ d : ℕ, N < d → f d = 0) :
    (∑ d ∈ Finset.Ioc U N, f d) =
      ∑ i ∈ Finset.range (Nat.log 2 (N / U + 1) + 1),
        ∑ d ∈ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)), f d := by
  let Imax : ℕ := Nat.log 2 (N / U + 1) + 1
  have hcover : ∀ i : ℕ,
      (∑ j ∈ Finset.range i, ∑ d ∈ Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d) =
        ∑ d ∈ Finset.Ioc U (2 ^ i * U), f d := by
    intro i
    induction i with
    | zero => simp [Finset.Ioc_self]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      have hdisj : Disjoint (Finset.Ioc U (2 ^ i * U))
          (Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U))) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        have h1' := Finset.mem_Ioc.mp h1
        have h2' := Finset.mem_Ioc.mp h2
        omega
      have hunion : Finset.Ioc U (2 ^ i * U) ∪ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)) =
          Finset.Ioc U (2 ^ (i + 1) * U) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_Ioc, pow_succ', mul_assoc]
        have hle : U ≤ 2 ^ i * U := Nat.le_mul_of_pos_left U (pow_pos (by norm_num) i)
        omega
      rw [← Finset.sum_union hdisj, hunion]
  rw [hcover Imax]
  have hN_le : N ≤ 2 ^ Imax * U := by
    have hlt : N / U + 1 < 2 ^ Imax := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N / U + 1)
    have hdiv : N < U * (N / U + 1) := Nat.lt_mul_div_succ N hU
    nlinarith
  refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
  · simp only [Finset.mem_Ioc] at hd ⊢
    exact ⟨hd.1, hd.2.trans hN_le⟩
  · simp only [Finset.mem_Ioc] at hd hnot
    exact hzero d (by omega)

lemma typeII_bad_pairs_bound
    {k x h M N : ℕ} {J : Finset ℕ} {C_pre A_box : ℝ}
    (hx : 256 ≤ x) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hMN_lo : x ≤ 4 * (M * N)) (hMN_hi : M * N ≤ 2 * x)
    (hN_ge : ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ))
    (hJ : J ∈ (Finset.range (q6j x)).powersetCard (3 * k))
    (hCpre : 16 ≤ C_pre) (_hA : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (x : ℝ))
    (hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ))
    (hLMN_pos : 0 < Real.log ((M * N : ℕ) : ℝ))
    (hmert : ∀ j < q6j x, (∑ p ∈ q02 x h j, (1 / (p : ℝ))) ≤ 3)
    (hL_exp10 : (12 * (k : ℝ) * (C_pre + 1) + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)))
    (hZ_pow : 4 * (C_pre + 1) * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))
    (hL_pow : 16 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4)) :
    2 * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) *
      ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) +
        (M : ℝ) * (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ)) ≤
      (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hsub := (Finset.mem_powersetCard.mp hJ).1
  have hcard := (Finset.mem_powersetCard.mp hJ).2
  have hlog_sq : (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) ≤ 4 * (Real.log (x : ℝ)) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_two]
    nlinarith
  have hsum_p2 : (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) ≤
      3 * (k : ℝ) / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) := by
    have hper : ∀ j ∈ q0i J k, (∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))) ≤
        3 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) := by
      intro j hj
      have hj_lt : j < q6j x := Finset.mem_range.mp (hsub (q5m hcard hj))
      calc ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))
          ≤ ∑ p ∈ q02 x h j, (1 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) * (1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hexp_le : Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) ≤ (p : ℝ) := by
              have h1 : (Real.log (x : ℝ)) ^ (1 / 10 : ℝ) ≤ q12 x j := by
                dsimp only [q12]
                have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
                nlinarith [Real.rpow_nonneg hLpos.le (1 / 10 : ℝ)]
              have h2 := (Real.exp_le_exp.mpr h1).trans (Nat.lt_floor_add_one _).le
              have h3 : (⌊Real.exp (q12 x j)⌋₊ + 1 : ℕ) ≤ p := hp_lo
              have h4 : ((⌊Real.exp (q12 x j)⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast h3
              linarith
            rw [show 1 / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le (Real.exp_pos _) hexp_le) (by positivity)
        _ = (1 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) * ∑ p ∈ q02 x h j, (1 / (p : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) * 3 :=
            mul_le_mul_of_nonneg_left (hmert j hj_lt) (by positivity)
        _ = 3 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) := by ring
    calc ∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2))
        ≤ ∑ _j ∈ q0i J k, (3 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) :=
          Finset.sum_le_sum hper
      _ = 3 * (k : ℝ) / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) := by
          rw [Finset.sum_const, qb3 hcard, nsmul_eq_mul]; ring
  have hP0_card : (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ) ≤
      Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) := by
    have hsub_Icc : (q0i J k).biUnion (fun j => q02 x h j) ⊆ Finset.Icc 1 (q1n x) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_Icc.mpr ⟨(q1z hpj).pos, q9q (by omega) (Finset.mem_range.mp (hsub (q5m hcard hj))) hpj⟩
    have hcard_le : (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ) ≤ (q1n x : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_Icc).trans (by simp)
    exact hcard_le.trans (Nat.floor_le (Real.exp_pos _).le)
  have hMN_real : (M : ℝ) * (N : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN_hi
  have hterm1 :
      2 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) *
        ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2)))) ≤
        (1 / 2 : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
    have hinv_exp : 1 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) ≤
        (1 / (12 * (k : ℝ) * (C_pre + 1) + 1)) * (Real.log (x : ℝ)) ^ (-(A_box + 8)) := by
      rw [Real.rpow_neg hLpos.le, div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hL_exp10
        (by positivity : 0 ≤ ((12 * (k : ℝ) * (C_pre + 1) + 1) * (Real.log (x : ℝ)) ^ (A_box + 8))⁻¹)
      rw [inv_mul_cancel₀ (by positivity)] at hmul
      simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hstep1 : 2 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) *
        ((M : ℝ) * (N : ℝ) * (∑ j ∈ q0i J k, ∑ p ∈ q02 x h j, (1 / ((p : ℝ) ^ 2)))) ≤
        (48 * (k : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ)) *
          (1 / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) := by
      calc _ ≤ 2 * (4 * (Real.log (x : ℝ)) ^ (2 : ℝ)) *
            (2 * (x : ℝ) * (3 * (k : ℝ) / Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)))) := by gcongr
        _ = _ := by ring
    have hcoef : 48 * (k : ℝ) / (12 * (k : ℝ) * (C_pre + 1) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hlog_comb : (Real.log (x : ℝ)) ^ (2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 8)) ≤
        (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc _ ≤ (48 * (k : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ)) *
            ((1 / (12 * (k : ℝ) * (C_pre + 1) + 1)) * (Real.log (x : ℝ)) ^ (-(A_box + 8))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hinv_exp (by positivity))
      _ = (48 * (k : ℝ) / (12 * (k : ℝ) * (C_pre + 1) + 1)) * (x : ℝ) *
            ((Real.log (x : ℝ)) ^ (2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 8))) := by ring
      _ ≤ (1 / 2 : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by gcongr
  have hterm2 :
      2 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) *
        ((M : ℝ) * (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ)) ≤
        (1 / 2 : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_lo : (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) / 4 ≤ (N : ℝ) := by
      have hx4 : (x : ℝ) / 4 ≤ ((M * N : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]
      have h1 : ((x : ℝ) / 4) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow (by positivity) hx4 (by unfold q0z; norm_num)).trans hN_ge
      have h4_le : (4 : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ 4 := by
        have hstep := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by unfold q0z; norm_num : q0z (1 / 2 : ℝ) / 2 ≤ 1)
        rwa [Real.rpow_one] at hstep
      rw [Real.div_rpow hxpos.le (by norm_num)] at h1
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4_le).trans h1
    have hM_eq : (M : ℝ) = ((M * N : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hNpos.ne']
    have hstep1 : 2 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) *
        ((M : ℝ) * (((q0i J k).biUnion (fun j => q02 x h j)).card : ℝ)) ≤
        16 * (x : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ) *
          (Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) / (N : ℝ)) := by
      rw [hM_eq]
      calc _ ≤ 2 * (4 * (Real.log (x : ℝ)) ^ (2 : ℝ)) *
            ((2 * (x : ℝ) / (N : ℝ)) * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))) := by
              have hdiv : ((M * N : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (x : ℝ) / (N : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hMN_hi) hNpos.le
              gcongr
        _ = _ := by ring
    have hZ_div_N : Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) / (N : ℝ) ≤
        (1 / (C_pre + 1)) * (x : ℝ) ^ (-(q0z (1 / 2 : ℝ) / 4)) := by
      have h1 : 4 * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤
          (1 / (C_pre + 1)) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) := by
        rw [show (1 / (C_pre + 1)) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) =
          (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) / (C_pre + 1) by ring, le_div_iff₀ (by positivity)]
        linarith
      calc Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) / (N : ℝ)
          ≤ Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) / ((x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) / 4) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hN_lo
        _ = (4 * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))) / (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) := by ring
        _ ≤ ((1 / (C_pre + 1)) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4)) / (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / (C_pre + 1)) * (x : ℝ) ^ (-(q0z (1 / 2 : ℝ) / 4)) := by
            rw [mul_div_assoc, ← Real.rpow_sub hxpos]
            congr 2
            ring
    have hlog_x : 16 * (Real.log (x : ℝ)) ^ (2 : ℝ) *
        ((1 / (C_pre + 1)) * (x : ℝ) ^ (-(q0z (1 / 2 : ℝ) / 4))) ≤
        (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
      have hle_exp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (x : ℝ))
        (by linarith : A_box + 7 ≤ A_box + 8)
      have h32 : 32 * (Real.log (x : ℝ)) ^ (A_box + 7) ≤
          (C_pre + 1) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) := by
        have h1 : 16 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 7) ≤
            (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) :=
          (mul_le_mul_of_nonneg_left hle_exp (by positivity)).trans hL_pow
        have h2 : 32 * (Real.log (x : ℝ)) ^ (A_box + 7) ≤
            16 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 7) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLpos.le _)
        have h3 : (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) ≤
            (C_pre + 1) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (by linarith)
        exact h2.trans (h1.trans h3)
      rw [Real.rpow_neg hxpos.le, Real.rpow_neg hLpos.le]
      have hmul_L : (Real.log (x : ℝ)) ^ (2 : ℝ) * (Real.log (x : ℝ)) ^ (A_box + 5) =
          (Real.log (x : ℝ)) ^ (A_box + 7) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [show 16 * (Real.log (x : ℝ)) ^ (2 : ℝ) * ((1 / (C_pre + 1)) * ((x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))⁻¹) =
            16 * (Real.log (x : ℝ)) ^ (2 : ℝ) / ((C_pre + 1) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4)) by
            simp only [div_eq_mul_inv, mul_inv]; ring,
          show (1 / 2 : ℝ) * ((Real.log (x : ℝ)) ^ (A_box + 5))⁻¹ =
            1 / (2 * (Real.log (x : ℝ)) ^ (A_box + 5)) by
            simp only [div_eq_mul_inv, mul_inv]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      calc 16 * (Real.log (x : ℝ)) ^ (2 : ℝ) * (2 * (Real.log (x : ℝ)) ^ (A_box + 5))
          = 32 * ((Real.log (x : ℝ)) ^ (2 : ℝ) * (Real.log (x : ℝ)) ^ (A_box + 5)) := by ring
        _ = 32 * (Real.log (x : ℝ)) ^ (A_box + 7) := by rw [hmul_L]
        _ ≤ (C_pre + 1) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4) := h32
        _ = 1 * ((C_pre + 1) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4)) := (one_mul _).symm
    calc _ ≤ (x : ℝ) * (16 * (Real.log (x : ℝ)) ^ (2 : ℝ) *
            ((1 / (C_pre + 1)) * (x : ℝ) ^ (-(q0z (1 / 2 : ℝ) / 4)))) := by
          have := hstep1.trans (mul_le_mul_of_nonneg_left hZ_div_N (by positivity))
          linarith
      _ ≤ (x : ℝ) * ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5))) :=
          mul_le_mul_of_nonneg_left hlog_x hxpos.le
      _ = (1 / 2 : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by ring
  linarith

private lemma typeII_good_sum_bound
    {k x h M N K : ℕ} {A_box : ℝ} {q68_val : ℤ → ℝ} {V : ℝ}
    (hMN_hi : M * N ≤ 2 * x) (hh_le : h ≤ 4 * (M * N))
    (hV_le : V ≤ (3 : ℝ) ^ k) (hA : 1 ≤ A_box) (hL4 : 4 ≤ Real.log (x : ℝ))
    (hLMN_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((M * N : ℕ) : ℝ))
    (hK_le : ((K + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * Real.log (x : ℝ) + 4)
    (h2K_le : (2 : ℝ) ^ K ≤ ((M * N : ℕ) : ℝ))
    (hq68_nn : ∀ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ), 0 ≤ q68_val j)
    (hq68_bd : ∀ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
      q68_val j ≤ 2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j *
        (Real.log ((M * N : ℕ) : ℝ)) ^ (-(2 * A_box + 20))) :
    V * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
      Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) * q68_val j) ≤
      (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20)) *
        (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
  let A_q : ℝ := 2 * A_box + 20
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hper_j : ∀ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
      Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) * q68_val j) ≤
      Real.sqrt (18 * (2 : ℝ) ^ A_q) * ((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10)) := by
    intro j hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    have h2j_le : (2 : ℝ) ^ j ≤ ((M * N : ℕ) : ℝ) :=
      ((zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2).trans_eq (zpow_natCast 2 K)).trans h2K_le
    have hQ_le : (((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) ≤
        9 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j)
      have hh_real : (h : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) := by exact_mod_cast hh_le
      have h1_le : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := (one_le_div h2j_pos).mpr h2j_le
      have hnum : ((4 * M * N + h : ℕ) : ℝ) = 4 * ((M * N : ℕ) : ℝ) + (h : ℝ) := by push_cast; ring
      have hdiv_le : (4 * ((M * N : ℕ) : ℝ) + (h : ℝ)) / (2 : ℝ) ^ j ≤
          8 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_right (by linarith) h2j_pos.le
      have h9 : 8 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j + ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j =
          9 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by ring
      rw [Nat.cast_add, Nat.cast_one]
      rw [hnum] at hfl ⊢
      linarith
    have hlog_pow : (Real.log ((M * N : ℕ) : ℝ)) ^ (-A_q) ≤
        (2 : ℝ) ^ A_q * (Real.log (x : ℝ)) ^ (-A_q) := by
      calc (Real.log ((M * N : ℕ) : ℝ)) ^ (-A_q)
          ≤ ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ (-A_q) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLMN_lo (by dsimp only [A_q]; linarith)
        _ = (1 / 2 : ℝ) ^ (-A_q) * (Real.log (x : ℝ)) ^ (-A_q) :=
            Real.mul_rpow (by norm_num) hLpos.le
        _ = (2 : ℝ) ^ A_q * (Real.log (x : ℝ)) ^ (-A_q) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    have hprod_le : (((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) * q68_val j ≤
        (18 * (2 : ℝ) ^ A_q) * (((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) ^ 2 := by
      have hmul_le := mul_le_mul hQ_le
        ((hq68_bd j hj).trans (mul_le_mul_of_nonneg_left hlog_pow (by positivity))) (hq68_nn j hj) (by positivity)
      have hident : (9 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j) *
          (2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * ((2 : ℝ) ^ A_q * (Real.log (x : ℝ)) ^ (-A_q))) =
          (18 * (2 : ℝ) ^ A_q) * (((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) ^ 2 := by
        have hsq_L : ((Real.log (x : ℝ)) ^ (-(A_box + 10))) ^ 2 = (Real.log (x : ℝ)) ^ (-A_q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          congr 1
          dsimp only [A_q]
          push_cast
          ring
        rw [mul_pow, hsq_L]
        field_simp [h2j_pos.ne']
        ring
      linarith
    calc Real.sqrt _
        ≤ Real.sqrt ((18 * (2 : ℝ) ^ A_q) *
            (((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (18 * (2 : ℝ) ^ A_q) * ((M * N : ℕ) : ℝ) *
            (Real.log (x : ℝ)) ^ (-(A_box + 10)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← mul_assoc]
  have hcard_Icc : ((Finset.Icc (-1 : ℤ) (K : ℤ)).card : ℝ) = ((K + 2 : ℕ) : ℝ) := by
    rw [Int.card_Icc]
    have hto : ((K : ℤ) + 1 - -1).toNat = K + 2 := by omega
    rw [hto]
  have hK_MN : ((K + 2 : ℕ) : ℝ) * ((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10)) ≤
      (4 * (k : ℝ) + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
    have hK_bd : ((K + 2 : ℕ) : ℝ) ≤ (4 * (k : ℝ) + 4) * Real.log (x : ℝ) := by nlinarith
    have hL_drop : Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10)) ≤
        (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
      have heq : Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10)) =
          (Real.log (x : ℝ)) ^ (-4 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
        calc Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))
            = (Real.log (x : ℝ)) ^ (1 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10)) := by rw [Real.rpow_one]
          _ = (Real.log (x : ℝ)) ^ (1 + -(A_box + 10)) := (Real.rpow_add hLpos _ _).symm
          _ = (Real.log (x : ℝ)) ^ (-4 + -(A_box + 5)) := by congr 1; ring
          _ = (Real.log (x : ℝ)) ^ (-4 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := Real.rpow_add hLpos _ _
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
      refine (inv_le_comm₀ (by positivity) (by norm_num)).mpr ?_
      calc (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
        _ ≤ (4 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.log (x : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hL4 4
    have hMN_2x : ((M * N : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN_hi
    calc ((K + 2 : ℕ) : ℝ) * ((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))
        ≤ ((4 * (k : ℝ) + 4) * Real.log (x : ℝ)) * (2 * (x : ℝ)) *
            (Real.log (x : ℝ)) ^ (-(A_box + 10)) := by gcongr
      _ = 2 * (4 * (k : ℝ) + 4) * (x : ℝ) *
            (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) := by ring
      _ ≤ 2 * (4 * (k : ℝ) + 4) * (x : ℝ) *
            ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5))) := by gcongr
      _ = (4 * (k : ℝ) + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by ring
  calc V * ∑ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
          Real.sqrt ((((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)) * q68_val j)
      ≤ (3 : ℝ) ^ k * ∑ _j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
          (Real.sqrt (18 * (2 : ℝ) ^ A_q) * ((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) :=
        mul_le_mul hV_le (Finset.sum_le_sum hper_j) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
    _ = (3 : ℝ) ^ k * Real.sqrt (18 * (2 : ℝ) ^ A_q) *
          (((K + 2 : ℕ) : ℝ) * ((M * N : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 10))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]; ring
    _ ≤ (3 : ℝ) ^ k * Real.sqrt (18 * (2 : ℝ) ^ A_q) *
          ((4 * (k : ℝ) + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5))) :=
        mul_le_mul_of_nonneg_left hK_MN (by positivity)
    _ = _ := by ring

lemma typeII_pure_plus_bound (flat : Bool)
    {k x h M N K : ℕ} {J : Finset ℕ} {α β : ℕ → ℂ} {C_pre A_box : ℝ} {z_c : ℂ}
    (hx : 256 ≤ x) (hh : 1 ≤ h) (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN_lo : x ≤ 4 * (M * N)) (hMN_hi : M * N ≤ 2 * x) (hh_le : h ≤ 4 * (M * N))
    (hN_ge : ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ))
    (hJ : J ∈ (Finset.range (q6j x)).powersetCard (3 * k))
    (hCpre : 16 ≤ C_pre) (hA : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (x : ℝ))
    (hLMN_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((M * N : ℕ) : ℝ))
    (hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ))
    (hV_pos : 0 < q27 x h k J) (hV_le : q27 x h k J ≤ (3 : ℝ) ^ k)
    (hmert : ∀ j < q6j x, (∑ p ∈ q02 x h j, (1 / (p : ℝ))) ≤ 3)
    (hK : ∀ a ∈ jx x h k J, a < 2 ^ K)
    (hK_le : ((K + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * Real.log (x : ℝ) + 4)
    (h2K_le : (2 : ℝ) ^ K ≤ ((M * N : ℕ) : ℝ))
    (hL_exp10 : (12 * (k : ℝ) * (C_pre + 1) + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)))
    (hZ_pow : 4 * (C_pre + 1) * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))
    (hL_pow : 16 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))
    (hα : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ))
    (hsupp : ∀ m ∈ Finset.Ioc M (2 * M), α m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p)
    (hz : ‖z_c‖ ≤ 1)
    (hq68 : ∀ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
      q68 x h k J M N α β j ≤ 2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j *
        (Real.log ((M * N : ℕ) : ℝ)) ^ (-(2 * A_box + 20))) :
    ‖q5t_plus flat x h k J M N α β z_c‖ ≤
      (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20))) *
        (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
  have hLMN_pos : 0 < Real.log ((M * N : ℕ) : ℝ) := by linarith
  have hsub := (Finset.mem_powersetCard.mp hJ).1
  have hcard := (Finset.mem_powersetCard.mp hJ).2
  have hqmo := qmo_plus flat (hx := by omega) hh hM hN hsub hcard zero_le_one
    (by positivity : 0 ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ)) hα hβ hsupp hV_pos hK hz
  have hbad := typeII_bad_pairs_bound hx hk hN hMN_lo hMN_hi hN_ge hJ hCpre hA hL4
    hLMN_hi hLMN_pos hmert hL_exp10 hZ_pow hL_pow
  have hgood := typeII_good_sum_bound (k := k) (x := x) (h := h) (M := M) (N := N) (K := K)
    (A_box := A_box) (q68_val := q68 x h k J M N α β) (V := q27 x h k J)
    hMN_hi hh_le hV_le hA hL4 hLMN_lo hK_le h2K_le
    (fun j _ => mul_nonneg (Real.rpow_nonneg hV_pos.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hq68
  calc ‖q5t_plus flat x h k J M N α β z_c‖
      ≤ (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) +
          (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20)) *
            (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := hqmo.trans (add_le_add hbad hgood)
    _ = _ := by ring

lemma typeII_pure_minus_bound (flat : Bool)
    {k x h M N K : ℕ} {J : Finset ℕ} {α β : ℕ → ℂ} {C_pre A_box : ℝ} {z_c : ℂ}
    (hx : 256 ≤ x) (hh : 1 ≤ h) (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN_lo : x ≤ 4 * (M * N)) (hMN_hi : M * N ≤ 2 * x) (h_lt : h < M * N)
    (hN_ge : ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ))
    (hJ : J ∈ (Finset.range (q6j x)).powersetCard (3 * k))
    (hCpre : 16 ≤ C_pre) (hA : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (x : ℝ))
    (hLMN_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((M * N : ℕ) : ℝ))
    (hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ))
    (hV_pos : 0 < q27 x h k J) (hV_le : q27 x h k J ≤ (3 : ℝ) ^ k)
    (hmert : ∀ j < q6j x, (∑ p ∈ q02 x h j, (1 / (p : ℝ))) ≤ 3)
    (hK : ∀ a ∈ jx x h k J, a < 2 ^ K)
    (hK_le : ((K + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * Real.log (x : ℝ) + 4)
    (h2K_le : (2 : ℝ) ^ K ≤ ((M * N : ℕ) : ℝ))
    (hL_exp10 : (12 * (k : ℝ) * (C_pre + 1) + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      Real.exp ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)))
    (hZ_pow : 4 * (C_pre + 1) * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))
    (hL_pow : 16 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤
      (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 4))
    (hα : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ))
    (hsupp : ∀ m ∈ Finset.Ioc M (2 * M), α m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p)
    (hz : ‖z_c‖ ≤ 1)
    (hq68 : ∀ j ∈ Finset.Icc (-1 : ℤ) (K : ℤ),
      q68_comp x h k J M N α β j ≤ 2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j *
        (Real.log ((M * N : ℕ) : ℝ)) ^ (-(2 * A_box + 20))) :
    ‖q5t_minus flat x h k J M N α β z_c‖ ≤
      (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20))) *
        (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by
  have hLMN_pos : 0 < Real.log ((M * N : ℕ) : ℝ) := by linarith
  have hsub := (Finset.mem_powersetCard.mp hJ).1
  have hcard := (Finset.mem_powersetCard.mp hJ).2
  have hqmo := qmo_minus flat (hx := by omega) hh hM hN h_lt hsub hcard zero_le_one
    (by positivity : 0 ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ)) hα hβ hsupp hV_pos hK hz
  have hbad := typeII_bad_pairs_bound hx hk hN hMN_lo hMN_hi hN_ge hJ hCpre hA hL4
    hLMN_hi hLMN_pos hmert hL_exp10 hZ_pow hL_pow
  have hgood := typeII_good_sum_bound (k := k) (x := x) (h := h) (M := M) (N := N) (K := K)
    (A_box := A_box) (q68_val := q68_comp x h k J M N α β) (V := q27 x h k J)
    hMN_hi (by omega) hV_le hA hL4 hLMN_lo hK_le h2K_le
    (fun j _ => mul_nonneg (Real.rpow_nonneg hV_pos.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hq68
  calc ‖q5t_minus flat x h k J M N α β z_c‖
      ≤ (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) +
          (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20)) *
            (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := hqmo.trans (add_le_add hbad hgood)
    _ = _ := by ring

lemma typeII_mellin_combine
    {k x M N : ℕ} {C_rm C_pre A_box B_pure : ℝ}
    (hx : 256 ≤ x) (hMN_hi : M * N ≤ 2 * x)
    (hCrm : 0 < C_rm) (_hA : 1 ≤ A_box) (hB : 0 ≤ B_pure)
    (hCpre : C_pre = 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
      Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20))) + 6 * 5 * C_rm * 4 + 72 * 8 + 16)
    (hBpure : B_pure = (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
      Real.sqrt (18 * (2 : ℝ) ^ (2 * A_box + 20))) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)))
    (hL_ge : C_pre + 16 ≤ Real.log (x : ℝ))
    (hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ))
    (hL_pow : 256 * (C_pre + 1) * (Real.log (x : ℝ)) ^ (A_box + 8) ≤ (x : ℝ) ^ (1 / 2 : ℝ)) :
    6 * (1 + Real.log (((x : ℝ) ^ (3 : ℕ)) * Real.log (x : ℝ))) *
      (C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) /
        ((x : ℝ) ^ (2 : ℕ))) +
      72 * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) * (x : ℝ) /
        ((x : ℝ) ^ (3 : ℕ)) ≤
      (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
  let A_q : ℝ := 2 * A_box + 20
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hC16 : 16 ≤ C_pre := by
    rw [hCpre]
    linarith [show 0 ≤ 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
      Real.sqrt (18 * (2 : ℝ) ^ A_q)) + 6 * 5 * C_rm * 4 + 72 * 8 by positivity]
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hlogT : 1 + Real.log (((x : ℝ) ^ (3 : ℕ)) * Real.log (x : ℝ)) ≤ 5 * Real.log (x : ℝ) := by
    have h1 : (x : ℝ) ^ (3 : ℕ) * Real.log (x : ℝ) ≤ (x : ℝ) ^ (4 : ℕ) := by
      calc (x : ℝ) ^ (3 : ℕ) * Real.log (x : ℝ)
          ≤ (x : ℝ) ^ (3 : ℕ) * (x : ℝ) :=
            mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hxpos).trans (by linarith)) (by positivity)
        _ = (x : ℝ) ^ (4 : ℕ) := by ring
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hMN_2x : (M : ℝ) * (N : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN_hi
  have hLMN_sq : (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) ≤ 4 * (Real.log (x : ℝ)) ^ (2 : ℝ) := by
    by_cases h0 : M * N = 0
    · rw [h0]; simp; positivity
    · rw [Real.rpow_two, Real.rpow_two]
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ M * N by omega))]
  have hL3_eq : (Real.log (x : ℝ)) ^ (3 : ℝ) = Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ) := by
    calc (Real.log (x : ℝ)) ^ (3 : ℝ)
        = (Real.log (x : ℝ)) ^ ((1 : ℝ) + 2) := by congr 1; norm_num
      _ = (Real.log (x : ℝ)) ^ (1 : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ) := Real.rpow_add hLpos 1 2
      _ = Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_one]
  have hsmall :
      6 * (5 * Real.log (x : ℝ)) *
        (C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ))) +
      72 * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) * (x : ℝ) / ((x : ℝ) ^ (3 : ℕ)) ≤
      (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
    have h1 : 6 * (5 * Real.log (x : ℝ)) *
        (C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ))) ≤
        240 * C_rm * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) := by
      have hnum : C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) ≤
          C_rm * (2 * (x : ℝ)) * (4 * (Real.log (x : ℝ)) ^ (2 : ℝ)) := by
        rw [show C_rm * (M : ℝ) * (N : ℝ) * 1 = C_rm * ((M : ℝ) * (N : ℝ)) by ring]
        gcongr
      have hstep : 6 * (5 * Real.log (x : ℝ)) *
          (C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ))) ≤
          30 * Real.log (x : ℝ) *
            (C_rm * (2 * (x : ℝ)) * (4 * (Real.log (x : ℝ)) ^ (2 : ℝ)) / (x : ℝ) ^ (2 : ℕ)) := by
        have hdiv_le := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ (2 : ℕ))
        have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ 30 * Real.log (x : ℝ))
        linarith
      calc _ ≤ 30 * Real.log (x : ℝ) *
            (C_rm * (2 * (x : ℝ)) * (4 * (Real.log (x : ℝ)) ^ (2 : ℝ)) / (x : ℝ) ^ (2 : ℕ)) := hstep
        _ = 240 * C_rm * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) := by
          rw [hL3_eq]; field_simp [hxpos.ne']; ring
    have h2 : 72 * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) * (x : ℝ) / ((x : ℝ) ^ (3 : ℕ)) ≤
        576 * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) := by
      have hL23 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (x : ℝ)) (by norm_num : (2 : ℝ) ≤ 3)
      have hnum : 72 * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) * (x : ℝ) ≤
          72 * (2 * (x : ℝ)) * (4 * (Real.log (x : ℝ)) ^ (3 : ℝ)) * (x : ℝ) := by
        rw [show 72 * (M : ℝ) * (N : ℝ) * 1 = 72 * ((M : ℝ) * (N : ℝ)) by ring]
        gcongr
        exact hLMN_sq.trans (mul_le_mul_of_nonneg_left hL23 (by norm_num))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hxpos.ne']; ring)
    have hcoef : 240 * C_rm + 576 ≤ 2 * C_pre := by
      rw [hCpre]
      linarith [show 0 ≤ 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
        Real.sqrt (18 * (2 : ℝ) ^ A_q)) by positivity]
    have hcomb : 2 * C_pre * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) ≤
        (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
      rw [div_le_div_iff₀ hxpos (Real.rpow_pos_of_pos hLpos _)]
      have hLadd : (Real.log (x : ℝ)) ^ (3 : ℝ) * (Real.log (x : ℝ)) ^ A_box =
          (Real.log (x : ℝ)) ^ (A_box + 3) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      have hL38 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (x : ℝ))
        (by linarith : A_box + 3 ≤ A_box + 8)
      have hx_half : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) * (x : ℝ) := by
        have h1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
        rw [Real.rpow_one] at h1
        nlinarith [show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast (show 1 ≤ x by omega)]
      have hstep := (mul_le_mul_of_nonneg_left hL38 (by positivity : 0 ≤ 256 * (C_pre + 1))).trans hL_pow
      have h4 : 4 * C_pre * (Real.log (x : ℝ)) ^ (A_box + 3) ≤ (x : ℝ) * (x : ℝ) :=
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLpos.le _)).trans (hstep.trans hx_half)
      calc 2 * C_pre * (Real.log (x : ℝ)) ^ (3 : ℝ) * (Real.log (x : ℝ)) ^ A_box
          = 2 * C_pre * (Real.log (x : ℝ)) ^ (A_box + 3) := by rw [mul_assoc, hLadd]
        _ ≤ (1 / 2 : ℝ) * ((x : ℝ) * (x : ℝ)) := by linarith
        _ = (1 / 2 : ℝ) * (x : ℝ) * (x : ℝ) := by ring
    have hsum_le : 240 * C_rm * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) +
        576 * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) ≤
        2 * C_pre * (Real.log (x : ℝ)) ^ (3 : ℝ) / (x : ℝ) := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hxpos.le
    linarith
  have hmain : 6 * (5 * Real.log (x : ℝ)) * (C_rm * B_pure) ≤
      (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
    have hpre_le : 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
        Real.sqrt (18 * (2 : ℝ) ^ A_q)) ≤ C_pre := by
      rw [hCpre]; linarith [show 0 ≤ 6 * 5 * C_rm * 4 + 72 * 8 + 16 by positivity]
    rw [show 6 * (5 * Real.log (x : ℝ)) * (C_rm * B_pure) =
      (6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ A_q))) *
      (x : ℝ) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5))) by rw [hBpure]; ring]
    have hLsplit : Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) =
        (Real.log (x : ℝ)) ^ (-4 : ℝ) * (Real.log (x : ℝ)) ^ (-A_box) := by
      calc Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5))
          = (Real.log (x : ℝ)) ^ (1 : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) := by rw [Real.rpow_one]
        _ = (Real.log (x : ℝ)) ^ (1 + -(A_box + 5)) := (Real.rpow_add hLpos _ _).symm
        _ = (Real.log (x : ℝ)) ^ (-4 + -A_box) := by congr 1; ring
        _ = (Real.log (x : ℝ)) ^ (-4 : ℝ) * (Real.log (x : ℝ)) ^ (-A_box) := Real.rpow_add hLpos _ _
    rw [hLsplit]
    have hC_drop : C_pre * (Real.log (x : ℝ)) ^ (-4 : ℝ) ≤ 1 / 2 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le,
        Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hL24 : (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2C : 2 * C_pre ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
      linarith
    calc _ ≤ C_pre * (x : ℝ) * ((Real.log (x : ℝ)) ^ (-4 : ℝ) * (Real.log (x : ℝ)) ^ (-A_box)) := by gcongr
      _ = (C_pre * (Real.log (x : ℝ)) ^ (-4 : ℝ)) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A_box) := by ring
      _ ≤ (1 / 2 : ℝ) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A_box) := by gcongr
      _ = (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by rw [Real.rpow_neg hLpos.le]; ring
  have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT (by norm_num : (0 : ℝ) ≤ 6))
    (by positivity : 0 ≤ C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * 1 *
      (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ)))
  have hdist : 6 * (5 * Real.log (x : ℝ)) *
      (C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ))) =
      6 * (5 * Real.log (x : ℝ)) * (C_rm * B_pure) +
      6 * (5 * Real.log (x : ℝ)) *
        (C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / ((x : ℝ) ^ (2 : ℕ))) := by ring
  have hhalf : (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box +
      (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A_box = (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by ring
  linarith only [hfac, hdist, hmain, hsmall, hhalf]

lemma K_param_bounds {k x M N : ℕ} (hx : 256 ≤ x) (hk : 1 ≤ k) (hMN_lo : x ≤ 4 * (M * N))
    (hL4 : 4 ≤ Real.log (x : ℝ))
    (hZ_le : 8 * Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤ (x : ℝ) ^ (1 / (4 * (k : ℝ)))) :
    let K : ℕ := Nat.log 2 ((q1n x) ^ k) + 1
    ((K + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * Real.log (x : ℝ) + 4 ∧ (2 : ℝ) ^ K ≤ ((M * N : ℕ) : ℝ) := by
  intro K
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hq1n_pos : 0 < (q1n x) ^ k :=
    pow_pos (Nat.floor_pos.mpr (Real.one_le_exp (Real.rpow_nonneg hLpos.le _))) k
  have hq1n_le : (q1n x : ℝ) ≤ Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) :=
    Nat.floor_le (Real.exp_pos _).le
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 ((q1n x) ^ k)) ≤ (q1n x : ℝ) ^ k := by
    exact_mod_cast Nat.pow_log_le_self 2 hq1n_pos.ne'
  constructor
  · have h1 : (q1n x : ℝ) ^ k ≤ Real.exp ((k : ℝ) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hq1n_le k).trans_eq (Real.exp_nat_mul _ k).symm
    have hlog := Real.log_le_log (by positivity) (hpow_le.trans h1)
    rw [Real.log_pow, Real.log_exp] at hlog
    have hL310 : (Real.log (x : ℝ)) ^ (3 / 10 : ℝ) ≤ Real.log (x : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (x : ℝ)) (by norm_num : (3 / 10 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    dsimp only [K]
    push_cast
    nlinarith [log_two_ge_half, show (0 : ℝ) ≤ (k : ℝ) by positivity]
  · have h2K : (2 : ℝ) ^ K ≤ 2 * (2 : ℝ) ^ (Nat.log 2 ((q1n x) ^ k)) := by
      dsimp only [K]; rw [pow_succ']
    have hexp_le : Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) ≤ (x : ℝ) ^ (1 / (4 * (k : ℝ))) := by
      linarith [Real.exp_pos ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))]
    have hexp_k : (Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))) ^ k ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      calc _ ≤ ((x : ℝ) ^ (1 / (4 * (k : ℝ)))) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le k
        _ = (x : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            congr 1
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk_ne]
    have h2x14 : 2 * (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) / 4 := by
      have h8 : 8 ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
        have h256 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith [Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hx : (256 : ℝ) ≤ (x : ℝ))
          (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      have hmul := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ (x : ℝ) ^ (1 / 4 : ℝ))
      rw [← Real.rpow_add hxpos] at hmul
      norm_num at hmul
      linarith
    calc (2 : ℝ) ^ K
        ≤ 2 * (q1n x : ℝ) ^ k := h2K.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
      _ ≤ 2 * (Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq1n_le k) (by norm_num)
      _ ≤ 2 * (x : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hexp_k (by norm_num)
      _ ≤ (x : ℝ) / 4 := h2x14
      _ ≤ ((M * N : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          linarith [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]

end

end KcOmegaWindowPoisson
