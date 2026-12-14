import Mathlib

namespace FixedEvenTailAux

noncomputable def ram (q r : ℕ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d ∣ r),
    (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)

private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) =
      if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_zeta_mul_apply (R := ℝ)
      (f := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) (x := n)
  rw [ArithmeticFunction.coe_zeta_mul_coe_moebius] at h
  have hsum : ∑ i ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) i) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [ArithmeticFunction.intCoe_apply]
  rw [← hsum, ← h]
  simp [ArithmeticFunction.one_apply]

private lemma sum_moebius_divisors_filter_dvd (q k : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors.filter (fun d => k ∣ d),
      (ArithmeticFunction.moebius (q / d) : ℝ) =
        if q = k then 1 else 0 := by
  by_cases hk : k ∣ q
  · have hq0 : q ≠ 0 := hq.ne'
    have hqk_dvd : q / k ∣ q := by
      refine ⟨k, ?_⟩
      exact (Nat.div_mul_cancel hk).symm
    have hmul (m : ℕ) (hm : m ∈ q.divisors) :
        k ∣ q / m ↔ m ∣ q / k := by
      have hmq : m ∣ q := (Nat.mem_divisors.mp hm).1
      rw [Nat.dvd_div_iff_mul_dvd hmq, Nat.dvd_div_iff_mul_dvd hk]
      exact ⟨fun h => by rwa [mul_comm] at h, fun h => by rwa [mul_comm] at h⟩
    calc
      ∑ d ∈ q.divisors.filter (fun d => k ∣ d),
          (ArithmeticFunction.moebius (q / d) : ℝ)
          = ∑ d ∈ q.divisors, if k ∣ d then
              (ArithmeticFunction.moebius (q / d) : ℝ) else 0 := by
            rw [Finset.sum_filter]
      _ = ∑ d ∈ q.divisors, if k ∣ q / (q / d) then
              (ArithmeticFunction.moebius (q / d) : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro d hd
            have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
            rw [Nat.div_div_self hdvd hq0]
      _ = ∑ d ∈ q.divisors,
              (fun m => if k ∣ q / m then
                (ArithmeticFunction.moebius m : ℝ) else 0) (q / d) := rfl
      _ = ∑ m ∈ q.divisors, if k ∣ q / m then
              (ArithmeticFunction.moebius m : ℝ) else 0 := by
            exact Nat.sum_div_divisors q (fun m => if k ∣ q / m then
              (ArithmeticFunction.moebius m : ℝ) else 0)
      _ = ∑ m ∈ q.divisors, if m ∣ q / k then
              (ArithmeticFunction.moebius m : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            by_cases hcond : k ∣ q / m
            · have hcond' : m ∣ q / k := (hmul m hm).mp hcond
              rw [if_pos hcond, if_pos hcond']
            · have hcond' : ¬ m ∣ q / k := fun h => hcond ((hmul m hm).mpr h)
              rw [if_neg hcond, if_neg hcond']
      _ = ∑ m ∈ q.divisors.filter (fun m => m ∣ q / k),
              (ArithmeticFunction.moebius m : ℝ) := by
            rw [Finset.sum_filter]
      _ = ∑ m ∈ (q / k).divisors,
              (ArithmeticFunction.moebius m : ℝ) := by
            rw [Nat.divisors_filter_dvd_of_dvd hq0 hqk_dvd]
      _ = if q / k = 1 then 1 else 0 := sum_moebius_divisors_real _
      _ = if q = k then 1 else 0 := by
            have hiff : q / k = 1 ↔ q = k := by
              constructor
              · intro h1
                calc q = q / k * k := (Nat.div_mul_cancel hk).symm
                  _ = k := by rw [h1, one_mul]
              · intro h
                subst h
                exact Nat.div_self hq
            by_cases hqk : q = k
            · rw [if_pos (hiff.mpr hqk), if_pos hqk]
            · rw [if_neg (fun h => hqk (hiff.mp h)), if_neg hqk]
  · have hempty : q.divisors.filter (fun d => k ∣ d) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hd hkd
      exact hk (dvd_trans hkd (Nat.mem_divisors.mp hd).1)
    rw [hempty, Finset.sum_empty]
    have hne : q ≠ k := fun h => hk (by rw [h])
    simp [hne]

private lemma moebius_gcd_identity (q s : ℕ) (hq : 0 < q) (hs : 0 < s) :
    (∑ d ∈ q.divisors, ∑ e ∈ s.divisors,
      (ArithmeticFunction.moebius (q / d) : ℝ) *
        (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) =
      if q = s then (q.totient : ℝ) else 0 := by
  let Dq := q.divisors
  let Ds := s.divisors
  have hq0 : q ≠ 0 := hq.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hstep : ∀ d e : ℕ, (Nat.gcd d e : ℝ) =
      ∑ k ∈ (Nat.gcd d e).divisors, (k.totient : ℝ) := by
    intro d e
    rw [← Nat.cast_sum, Nat.sum_totient]
  calc
    (∑ d ∈ Dq, ∑ e ∈ Ds,
      (ArithmeticFunction.moebius (q / d) : ℝ) *
        (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ))
        = ∑ d ∈ Dq, ∑ e ∈ Ds,
          (ArithmeticFunction.moebius (q / d) : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) *
            (∑ k ∈ (Nat.gcd d e).divisors, (k.totient : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          refine Finset.sum_congr rfl ?_
          intro e he
          rw [hstep d e]
    _ = ∑ d ∈ Dq, ∑ e ∈ Ds,
          ∑ k ∈ (q.divisors.filter (fun k => k ∣ Nat.gcd d e)),
            (ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          refine Finset.sum_congr rfl ?_
          intro e he
          have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
          have hdvd_g : Nat.gcd d e ∣ q :=
            (Nat.gcd_dvd_left d e).trans hdq
          rw [Nat.divisors_filter_dvd_of_dvd hq0 hdvd_g, Finset.mul_sum]
    _ = ∑ d ∈ Dq, ∑ e ∈ Ds,
          ∑ k ∈ Dq, if k ∣ Nat.gcd d e then
            (ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          refine Finset.sum_congr rfl ?_
          intro e he
          rw [Finset.sum_filter]
    _ = ∑ k ∈ Dq, ∑ d ∈ Dq, ∑ e ∈ Ds,
          if k ∣ Nat.gcd d e then
            (ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) else 0 := by
          calc
            (∑ d ∈ Dq, ∑ e ∈ Ds, ∑ k ∈ Dq,
              if k ∣ Nat.gcd d e then
                (ArithmeticFunction.moebius (q / d) : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) else 0)
              = ∑ d ∈ Dq, ∑ k ∈ Dq, ∑ e ∈ Ds,
                  if k ∣ Nat.gcd d e then
                    (ArithmeticFunction.moebius (q / d) : ℝ) *
                      (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro d hd
                  exact Finset.sum_comm
            _ = ∑ k ∈ Dq, ∑ d ∈ Dq, ∑ e ∈ Ds,
                  if k ∣ Nat.gcd d e then
                    (ArithmeticFunction.moebius (q / d) : ℝ) *
                      (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ) else 0 :=
                  Finset.sum_comm
    _ = ∑ k ∈ Dq,
          (∑ d ∈ Dq, if k ∣ d then
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
          (∑ e ∈ Ds, if k ∣ e then
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0) *
          (k.totient : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hfactor : ∀ d e : ℕ,
              (if k ∣ Nat.gcd d e then
                (ArithmeticFunction.moebius (q / d) : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ)
                else 0)
              = (if k ∣ d then (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
                (if k ∣ e then (ArithmeticFunction.moebius (s / e) : ℝ) else 0) *
                (k.totient : ℝ) := by
                intro d e
                by_cases hkd : k ∣ d
                · by_cases hke : k ∣ e
                  · have hkg : k ∣ Nat.gcd d e := Nat.dvd_gcd hkd hke
                    rw [if_pos hkg, if_pos hkd, if_pos hke]
                  · have hkg : ¬ k ∣ Nat.gcd d e :=
                      fun h => hke ((Nat.dvd_gcd_iff.mp h).2)
                    rw [if_neg hkg, if_pos hkd, if_neg hke]
                    ring
                · have hkg : ¬ k ∣ Nat.gcd d e :=
                    fun h => hkd ((Nat.dvd_gcd_iff.mp h).1)
                  rw [if_neg hkg, if_neg hkd]
                  ring
          calc
            ∑ d ∈ Dq, ∑ e ∈ Ds,
              (if k ∣ Nat.gcd d e then
                (ArithmeticFunction.moebius (q / d) : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) * (k.totient : ℝ)
                else 0)
              = ∑ d ∈ Dq, ∑ e ∈ Ds,
                (if k ∣ d then (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
                  (if k ∣ e then (ArithmeticFunction.moebius (s / e) : ℝ) else 0) *
                  (k.totient : ℝ) := by
                  refine Finset.sum_congr rfl ?_
                  intro d hd
                  refine Finset.sum_congr rfl ?_
                  intro e he
                  exact hfactor d e
            _ = (∑ d ∈ Dq, if k ∣ d then
                    (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
                  (∑ e ∈ Ds, if k ∣ e then
                    (ArithmeticFunction.moebius (s / e) : ℝ) else 0) *
                  (k.totient : ℝ) := by
                  rw [Finset.sum_mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl ?_
                  intro d hd
                  rw [Finset.sum_mul]
    _ = ∑ k ∈ Dq,
          (if q = k then (1 : ℝ) else 0) *
          (if s = k then (1 : ℝ) else 0) * (k.totient : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hdsum : (∑ d ∈ Dq, if k ∣ d then
              (ArithmeticFunction.moebius (q / d) : ℝ) else 0) =
              if q = k then 1 else 0 := by
            have h := sum_moebius_divisors_filter_dvd q k hq
            rw [← h, Finset.sum_filter]
          have hes : (∑ e ∈ Ds, if k ∣ e then
              (ArithmeticFunction.moebius (s / e) : ℝ) else 0) =
              if s = k then 1 else 0 := by
            have h := sum_moebius_divisors_filter_dvd s k hs
            rw [← h, Finset.sum_filter]
          rw [hdsum, hes]
    _ = if q = s then (q.totient : ℝ) else 0 := by
          by_cases hqs : q = s
          · subst hqs
            simp [Dq, hq.ne']
          · have hsym : s ≠ q := Ne.symm hqs
            have : ∀ k ∈ Dq,
                (if q = k then (1 : ℝ) else 0) *
                  (if s = k then (1 : ℝ) else 0) * (k.totient : ℝ) = 0 := by
              intro k hk
              by_cases hqk : q = k
              · have hsk : s ≠ k := by
                  intro hsk
                  exact hqs (hqk.trans hsk.symm)
                rw [if_pos hqk, if_neg hsk]
                simp
              · rw [if_neg hqk]
                simp
            rw [Finset.sum_eq_zero this, if_neg hqs]

private lemma card_filter_dvd_Icc (T m : ℕ) (hm : m ∣ T) (hm0 : 0 < m) :
    ((Finset.Icc 1 T).filter (fun r => m ∣ r)).card = T / m := by
  have hset : (Finset.Icc 1 T).filter (fun r => m ∣ r) =
      (Finset.Icc 1 (T / m)).image (fun k => m * k) := by
    ext r
    constructor
    · intro hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrT⟩, hrm⟩ := hr
      obtain ⟨k, hk⟩ := hrm
      have hk1 : 1 ≤ k := by
        by_contra hklt
        have hkz : k = 0 := by omega
        subst hkz
        rw [hk, mul_zero] at hr1
        omega
      have hle : m * k ≤ T := by
        rw [← hk]
        exact hrT
      have hT : m * (T / m) = T := Nat.mul_div_cancel' hm
      have hkle : k ≤ T / m := by
        rw [← hT] at hle
        exact Nat.le_of_mul_le_mul_left hle hm0
      rw [Finset.mem_image]
      refine ⟨k, ?_, hk.symm⟩
      rw [Finset.mem_Icc]
      exact ⟨hk1, hkle⟩
    · intro hr
      rw [Finset.mem_image] at hr
      obtain ⟨k, hkI, hkr⟩ := hr
      rw [Finset.mem_Icc] at hkI
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · rw [← hkr]
          exact Nat.mul_pos hm0 (by omega : 0 < k)
        · rw [← hkr]
          have hT : m * (T / m) = T := Nat.mul_div_cancel' hm
          rw [← hT]
          exact Nat.mul_le_mul_left m hkI.2
      · rw [← hkr]
        exact dvd_mul_right m k
  rw [hset, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    simp
  · intro k1 k2 hk
    exact Nat.eq_of_mul_eq_mul_left hm0 hk

private lemma mul_div_lcm_eq_gcd (d e T : ℕ) (hd : 0 < d) (he : 0 < e)
    (hde : Nat.lcm d e ∣ T) :
    (d : ℝ) * (e : ℝ) * ((T / Nat.lcm d e : ℕ) : ℝ) =
      (T : ℝ) * (Nat.gcd d e : ℝ) := by
  have hlpos : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast hlpos.ne'
  have hcast : ((T / Nat.lcm d e : ℕ) : ℝ) =
      (T : ℝ) / (Nat.lcm d e : ℝ) := Nat.cast_div hde hl0
  rw [hcast]
  have hg : (d : ℝ) * (e : ℝ) =
      (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm d e).symm
  rw [hg]
  calc
    (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) *
        ((T : ℝ) / (Nat.lcm d e : ℝ))
        = (Nat.gcd d e : ℝ) *
            ((Nat.lcm d e : ℝ) * ((T : ℝ) / (Nat.lcm d e : ℝ))) := by ring
    _ = (Nat.gcd d e : ℝ) * (T : ℝ) := by
          congr 1
          field_simp
    _ = (T : ℝ) * (Nat.gcd d e : ℝ) := by ring

private lemma ram_eq_sum (q r : ℕ) :
    ram q r = ∑ d ∈ q.divisors, if d ∣ r then
      (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) else 0 := by
  rw [ram, Finset.sum_filter]

private lemma ram_orthogonal (q s T : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hqT : q ∣ T) (hsT : s ∣ T) :
    ∑ r ∈ Finset.Icc 1 T, ram q r * ram s r =
      if q = s then (T : ℝ) * (q.totient : ℝ) else 0 := by
  let Dq := q.divisors
  let Ds := s.divisors
  let I := Finset.Icc 1 T
  have hq0 : q ≠ 0 := hq.ne'
  have hprod (r : ℕ) : ram q r * ram s r =
      ∑ d ∈ Dq, ∑ e ∈ Ds,
        ((if d ∣ r then (d : ℝ) *
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
         (if e ∣ r then (e : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := by
    rw [show ram q r = ∑ d ∈ Dq, if d ∣ r then
        (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) else 0 from ram_eq_sum q r,
      show ram s r = ∑ e ∈ Ds, if e ∣ r then
        (e : ℝ) * (ArithmeticFunction.moebius (s / e) : ℝ) else 0 from ram_eq_sum s r]
    rw [Finset.sum_mul_sum]
  have hswap :
      (∑ r ∈ I, ∑ d ∈ Dq, ∑ e ∈ Ds,
        ((if d ∣ r then (d : ℝ) *
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
         (if e ∣ r then (e : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0)))
      = ∑ d ∈ Dq, ∑ e ∈ Ds, ∑ r ∈ I,
        ((if d ∣ r then (d : ℝ) *
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
         (if e ∣ r then (e : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := by
    calc
      (∑ r ∈ I, ∑ d ∈ Dq, ∑ e ∈ Ds,
        ((if d ∣ r then (d : ℝ) *
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
         (if e ∣ r then (e : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0)))
          = ∑ d ∈ Dq, ∑ r ∈ I, ∑ e ∈ Ds,
              ((if d ∣ r then (d : ℝ) *
                  (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
               (if e ∣ r then (e : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := by
              exact Finset.sum_comm
      _ = ∑ d ∈ Dq, ∑ e ∈ Ds, ∑ r ∈ I,
              ((if d ∣ r then (d : ℝ) *
                  (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
               (if e ∣ r then (e : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro d hd
              exact Finset.sum_comm
  have hinner (d e : ℕ) (hd : d ∈ Dq) (he : e ∈ Ds) :
      ∑ r ∈ I,
        ((if d ∣ r then (d : ℝ) *
            (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
         (if e ∣ r then (e : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) else 0))
      = (T : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) := by
    let A : ℝ := (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
    let B : ℝ := (e : ℝ) * (ArithmeticFunction.moebius (s / e) : ℝ)
    have hcond (r : ℕ) :
        ((if d ∣ r then A else 0) * (if e ∣ r then B else 0))
        = if Nat.lcm d e ∣ r then A * B else 0 := by
      by_cases hdvd : d ∣ r <;> by_cases hedvd : e ∣ r
      · have hl : Nat.lcm d e ∣ r := (Nat.lcm_dvd_iff).mpr ⟨hdvd, hedvd⟩
        rw [if_pos hdvd, if_pos hedvd, if_pos hl]
      · have hl : ¬ Nat.lcm d e ∣ r :=
          fun h => hedvd ((Nat.lcm_dvd_iff.mp h).2)
        rw [if_pos hdvd, if_neg hedvd, if_neg hl]
        ring
      · have hl : ¬ Nat.lcm d e ∣ r :=
          fun h => hdvd ((Nat.lcm_dvd_iff.mp h).1)
        rw [if_neg hdvd, if_pos hedvd, if_neg hl]
        ring
      · have hl : ¬ Nat.lcm d e ∣ r :=
          fun h => hdvd ((Nat.lcm_dvd_iff.mp h).1)
        rw [if_neg hdvd, if_neg hedvd, if_neg hl]
        ring
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hes : e ∣ s := (Nat.mem_divisors.mp he).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hes hs
    have hle : Nat.lcm d e ∣ T :=
      Nat.lcm_dvd (hdq.trans hqT) (hes.trans hsT)
    have hm0 : 0 < Nat.lcm d e := Nat.lcm_pos hdpos hepos
    have hcount := card_filter_dvd_Icc T (Nat.lcm d e) hle hm0
    calc
      ∑ r ∈ I,
        ((if d ∣ r then A else 0) * (if e ∣ r then B else 0))
          = ∑ r ∈ I, if Nat.lcm d e ∣ r then A * B else 0 := by
              refine Finset.sum_congr rfl ?_
              intro r hr
              exact hcond r
      _ = (A * B) * ((I.filter (fun r => Nat.lcm d e ∣ r)).card : ℝ) := by
              rw [← Finset.sum_filter]
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
      _ = (A * B) * ((T / Nat.lcm d e : ℕ) : ℝ) := by
              rw [show I.filter (fun r => Nat.lcm d e ∣ r) =
                  (Finset.Icc 1 T).filter (fun r => Nat.lcm d e ∣ r) from rfl, hcount]
      _ = ((d : ℝ) * (e : ℝ) * ((T / Nat.lcm d e : ℕ) : ℝ)) *
            ((ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ)) := by
              dsimp [A, B]
              ring
      _ = ((T : ℝ) * (Nat.gcd d e : ℝ)) *
            ((ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ)) := by
              rw [mul_div_lcm_eq_gcd d e T hdpos hepos hle]
      _ = (T : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℝ) *
            (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) := by
              ring
  calc
    ∑ r ∈ I, ram q r * ram s r
        = ∑ r ∈ I, ∑ d ∈ Dq, ∑ e ∈ Ds,
            ((if d ∣ r then (d : ℝ) *
                (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
             (if e ∣ r then (e : ℝ) *
                (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro r hr
            exact hprod r
    _ = ∑ d ∈ Dq, ∑ e ∈ Ds, ∑ r ∈ I,
            ((if d ∣ r then (d : ℝ) *
                (ArithmeticFunction.moebius (q / d) : ℝ) else 0) *
             (if e ∣ r then (e : ℝ) *
                (ArithmeticFunction.moebius (s / e) : ℝ) else 0)) := hswap
    _ = ∑ d ∈ Dq, ∑ e ∈ Ds,
            (T : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro d hd
            refine Finset.sum_congr rfl ?_
            intro e he
            exact hinner d e hd he
    _ = (T : ℝ) * (∑ d ∈ Dq, ∑ e ∈ Ds,
            (ArithmeticFunction.moebius (q / d) : ℝ) *
              (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro d hd
            rw [Finset.mul_sum]
    _ = (T : ℝ) * (if q = s then (q.totient : ℝ) else 0) := by
            rw [show (∑ d ∈ Dq, ∑ e ∈ Ds,
              (ArithmeticFunction.moebius (q / d) : ℝ) *
                (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) =
              (∑ d ∈ q.divisors, ∑ e ∈ s.divisors,
                (ArithmeticFunction.moebius (q / d) : ℝ) *
                  (ArithmeticFunction.moebius (s / e) : ℝ) * (Nat.gcd d e : ℝ)) from rfl,
              moebius_gcd_identity q s hq hs]
    _ = if q = s then (T : ℝ) * (q.totient : ℝ) else 0 := by
            by_cases hqs : q = s
            · rw [if_pos hqs, if_pos hqs]
            · rw [if_neg hqs, if_neg hqs, mul_zero]

private lemma moebius_mul_prime_real {ℓ j : ℕ} (hℓ : ℓ.Prime) (hj : ¬ ℓ ∣ j) :
    (ArithmeticFunction.moebius (ℓ * j) : ℝ) =
      - (ArithmeticFunction.moebius j : ℝ) := by
  have hcop : Nat.Coprime ℓ j := hℓ.coprime_iff_not_dvd.mpr hj
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hℓm := ArithmeticFunction.moebius_apply_prime hℓ
  rw [hm, hℓm]
  push_cast
  ring

private lemma totient_mul_prime_real {ℓ j : ℕ} (hℓ : ℓ.Prime) (hj : ¬ ℓ ∣ j) :
    ((ℓ * j).totient : ℝ) = ((ℓ : ℝ) - 1) * (j.totient : ℝ) := by
  have hcop : Nat.Coprime ℓ j := hℓ.coprime_iff_not_dvd.mpr hj
  rw [Nat.totient_mul hcop, Nat.totient_prime hℓ, Nat.cast_mul,
    Nat.cast_sub hℓ.one_le]
  push_cast
  ring

private lemma ram_prime_mul_of_dvd {ℓ j r : ℕ} (hℓ : ℓ.Prime) (hj : ¬ ℓ ∣ j)
    (hr : ℓ ∣ r) :
    ram (ℓ * j) r = ((ℓ : ℝ) - 1) * ram j r := by
  let D := (ℓ * j).divisors.filter (fun d => d ∣ r)
  let T := j.divisors.filter (fun e => e ∣ r)
  have hj0 : j ≠ 0 := by
    intro h
    exact hj (by rw [h]; exact dvd_zero ℓ)
  have hlj0 : ℓ * j ≠ 0 := by
    intro h
    rcases Nat.mul_eq_zero.mp h with h0 | h0
    · exact hℓ.ne_zero h0
    · exact hj0 h0
  change (∑ d ∈ D, (d : ℝ) *
      (ArithmeticFunction.moebius (ℓ * j / d) : ℝ)) =
    ((ℓ : ℝ) - 1) * (∑ e ∈ T, (e : ℝ) *
      (ArithmeticFunction.moebius (j / e) : ℝ))
  have hSnot : D.filter (fun d => ¬ ℓ ∣ d) = T := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdD, hnot⟩ := hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hdD
      obtain ⟨⟨hdvd, _⟩, hdr⟩ := hdD
      have hcop : Nat.Coprime d ℓ :=
        ((hℓ.coprime_iff_not_dvd).mpr hnot).symm
      have hdj : d ∣ j := hcop.dvd_of_dvd_mul_left hdvd
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdj, hj0⟩, hdr⟩
    · intro hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdj, _⟩, hdr⟩ := hd
      have hdvd : d ∣ ℓ * j := by
        refine hdj.trans ?_
        exact ⟨ℓ, by ring⟩
      have hnot : ¬ ℓ ∣ d := fun hℓd => hj (hℓd.trans hdj)
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨hdvd, hlj0⟩, hdr⟩, hnot⟩
  have hS1 : D.filter (fun d => ℓ ∣ d) = T.image (fun e => ℓ * e) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdD, hℓd⟩ := hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hdD
      obtain ⟨⟨hdvd, _⟩, hdr⟩ := hdD
      let e := d / ℓ
      have heq : ℓ * e = d := Nat.mul_div_cancel' hℓd
      have hej : e ∣ j := by
        have h : ℓ * e ∣ ℓ * j := by rw [heq]; exact hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hℓ.pos h
      have her : e ∣ r := by
        refine dvd_trans ?_ hdr
        exact ⟨ℓ, by rw [mul_comm]; exact heq.symm⟩
      rw [Finset.mem_image]
      refine ⟨e, ?_, heq⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hej, hj0⟩, her⟩
    · intro hd
      rw [Finset.mem_image] at hd
      obtain ⟨e, heT, heq⟩ := hd
      rw [Finset.mem_filter] at heT
      obtain ⟨heD, her⟩ := heT
      have hej : e ∣ j := (Nat.mem_divisors.mp heD).1
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · constructor
        · constructor
          · rw [← heq]
            exact Nat.mul_dvd_mul_left ℓ hej
          · exact hlj0
        · rw [← heq]
          have hnot : ¬ ℓ ∣ e := fun h => hj (h.trans hej)
          have hcop : Nat.Coprime ℓ e := hℓ.coprime_iff_not_dvd.mpr hnot
          exact hcop.mul_dvd_of_dvd_of_dvd hr her
      · rw [← heq]
        exact dvd_mul_right ℓ e
  have hsum_not :
      (∑ d ∈ D.filter (fun d => ¬ ℓ ∣ d),
        (d : ℝ) * (ArithmeticFunction.moebius (ℓ * j / d) : ℝ)) =
      - (∑ e ∈ T, (e : ℝ) *
        (ArithmeticFunction.moebius (j / e) : ℝ)) := by
    rw [hSnot]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hej, _⟩, _⟩ := he
    have hdiv : ℓ * j / e = ℓ * (j / e) := Nat.mul_div_assoc ℓ hej
    have hnotjd : ¬ ℓ ∣ j / e := by
      intro hld
      have hdvd : j / e ∣ j :=
        ⟨e, (Nat.div_mul_cancel hej).symm⟩
      exact hj (hld.trans hdvd)
    rw [hdiv, moebius_mul_prime_real hℓ hnotjd]
    ring
  have hsum1 :
      (∑ d ∈ D.filter (fun d => ℓ ∣ d),
        (d : ℝ) * (ArithmeticFunction.moebius (ℓ * j / d) : ℝ)) =
      (ℓ : ℝ) * (∑ e ∈ T, (e : ℝ) *
        (ArithmeticFunction.moebius (j / e) : ℝ)) := by
    rw [hS1]
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      obtain ⟨⟨hej, _⟩, _⟩ := he
      have hdiv : ℓ * j / (ℓ * e) = j / e := Nat.mul_div_mul_left j e hℓ.pos
      rw [hdiv]
      push_cast
      ring
    · intro e1 he1 e2 he2 h
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos h
  calc
    (∑ d ∈ D, (d : ℝ) * (ArithmeticFunction.moebius (ℓ * j / d) : ℝ))
        = (∑ d ∈ D.filter (fun d => ℓ ∣ d),
              (d : ℝ) * (ArithmeticFunction.moebius (ℓ * j / d) : ℝ)) +
            (∑ d ∈ D.filter (fun d => ¬ ℓ ∣ d),
              (d : ℝ) * (ArithmeticFunction.moebius (ℓ * j / d) : ℝ)) :=
            (Finset.sum_filter_add_sum_filter_not D (fun d => ℓ ∣ d)
              (fun d => (d : ℝ) *
                (ArithmeticFunction.moebius (ℓ * j / d) : ℝ))).symm
    _ = (ℓ : ℝ) * (∑ e ∈ T, (e : ℝ) *
          (ArithmeticFunction.moebius (j / e) : ℝ)) -
          (∑ e ∈ T, (e : ℝ) *
          (ArithmeticFunction.moebius (j / e) : ℝ)) := by
            rw [hsum1, hsum_not]
            ring
    _ = ((ℓ : ℝ) - 1) * (∑ e ∈ T, (e : ℝ) *
          (ArithmeticFunction.moebius (j / e) : ℝ)) := by ring

private lemma ram_coprime_shift {ℓ j u : ℕ} (hℓ : ℓ.Prime) (hj : ¬ ℓ ∣ j) :
    ram j (ℓ * u) = ram j u := by
  have hfilt : j.divisors.filter (fun d => d ∣ ℓ * u) =
      j.divisors.filter (fun d => d ∣ u) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdj, hjne⟩, hdvd⟩ := hd
      have hnot : ¬ ℓ ∣ d := fun h => hj (h.trans hdj)
      have hcop : Nat.Coprime d ℓ :=
        ((hℓ.coprime_iff_not_dvd).mpr hnot).symm
      have hdu : d ∣ u := hcop.dvd_of_dvd_mul_left hdvd
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdj, hjne⟩, hdu⟩
    · intro hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdj, hjne⟩, hdu⟩ := hd
      have hdvd : d ∣ ℓ * u := by
        refine hdu.trans ?_
        exact ⟨ℓ, by ring⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdj, hjne⟩, hdvd⟩
  rw [ram, ram, hfilt]

private lemma ram_term_prime_mul {ℓ j r : ℕ} (hℓ : ℓ.Prime) (hj : ¬ ℓ ∣ j)
    (hjpos : 0 < j) (hr : ℓ ∣ r) :
    (ArithmeticFunction.moebius (ℓ * j) : ℝ) * ram (ℓ * j) r /
        ((ℓ * j).totient : ℝ) =
      - ((ArithmeticFunction.moebius j : ℝ) * ram j r / (j.totient : ℝ)) := by
  have hmu := moebius_mul_prime_real hℓ hj
  have hram := ram_prime_mul_of_dvd hℓ hj hr
  have hphi := totient_mul_prime_real hℓ hj
  have hphi0 : (j.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hjpos).ne'
  have hℓm1 : ((ℓ : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
    linarith
  rw [hmu, hram, hphi]
  field_simp [hphi0, hℓm1]

private lemma coprime_dvd_div {a b n : ℕ} (hab : Nat.Coprime a b) (hb : b ∣ n)
    (ha : a ∣ n) (hb0 : 0 < b) : a ∣ n / b := by
  obtain ⟨m, hm⟩ := hb
  have ham : a ∣ m := by
    apply hab.dvd_of_dvd_mul_left
    rw [hm] at ha
    exact ha
  obtain ⟨c, hc⟩ := ham
  refine ⟨c, ?_⟩
  rw [hm, hc, Nat.mul_div_cancel_left _ hb0]

private lemma ram_orthogonal_multiples {ℓ j k T : ℕ} (hℓ : ℓ.Prime)
    (hj : ¬ ℓ ∣ j) (hk : ¬ ℓ ∣ k) (hℓT : ℓ ∣ T)
    (hjT : j ∣ T) (hkT : k ∣ T) (hjpos : 0 < j) (hkpos : 0 < k) :
    ∑ r ∈ (Finset.Icc 1 T).filter (fun r => ℓ ∣ r),
        ram j r * ram k r =
      if j = k then ((T / ℓ : ℕ) : ℝ) * (j.totient : ℝ) else 0 := by
  have hjT' : j ∣ T / ℓ := by
    have hcop : Nat.Coprime j ℓ := (hℓ.coprime_iff_not_dvd.mpr hj).symm
    exact coprime_dvd_div hcop hℓT hjT hℓ.pos
  have hkT' : k ∣ T / ℓ := by
    have hcop : Nat.Coprime k ℓ := (hℓ.coprime_iff_not_dvd.mpr hk).symm
    exact coprime_dvd_div hcop hℓT hkT hℓ.pos
  have hset : (Finset.Icc 1 T).filter (fun r => ℓ ∣ r) =
      (Finset.Icc 1 (T / ℓ)).image (fun u => ℓ * u) := by
    ext r
    constructor
    · intro hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrT⟩, hℓr⟩ := hr
      obtain ⟨u, hu⟩ := hℓr
      have hu1 : 1 ≤ u := by
        by_contra hult
        have huz : u = 0 := by omega
        subst huz
        rw [hu, mul_zero] at hr1
        omega
      have hle : ℓ * u ≤ T := by rw [← hu]; exact hrT
      have hT : ℓ * (T / ℓ) = T := Nat.mul_div_cancel' hℓT
      have hule : u ≤ T / ℓ := by
        rw [← hT] at hle
        exact Nat.le_of_mul_le_mul_left hle hℓ.pos
      rw [Finset.mem_image]
      refine ⟨u, ?_, hu.symm⟩
      rw [Finset.mem_Icc]
      exact ⟨hu1, hule⟩
    · intro hr
      rw [Finset.mem_image] at hr
      obtain ⟨u, huI, hur⟩ := hr
      rw [Finset.mem_Icc] at huI
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · rw [← hur]
          exact Nat.mul_pos hℓ.pos (by omega : 0 < u)
        · rw [← hur]
          have hT : ℓ * (T / ℓ) = T := Nat.mul_div_cancel' hℓT
          rw [← hT]
          exact Nat.mul_le_mul_left ℓ huI.2
      · rw [← hur]
        exact dvd_mul_right ℓ u
  calc
    ∑ r ∈ (Finset.Icc 1 T).filter (fun r => ℓ ∣ r), ram j r * ram k r
        = ∑ r ∈ (Finset.Icc 1 (T / ℓ)).image (fun u => ℓ * u),
            ram j r * ram k r := by rw [hset]
    _ = ∑ u ∈ Finset.Icc 1 (T / ℓ),
            ram j (ℓ * u) * ram k (ℓ * u) := by
          rw [Finset.sum_image]
          · intro u1 hu1 u2 hu2 h
            exact Nat.eq_of_mul_eq_mul_left hℓ.pos h
    _ = ∑ u ∈ Finset.Icc 1 (T / ℓ), ram j u * ram k u := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [ram_coprime_shift hℓ hj, ram_coprime_shift hℓ hk]
    _ = if j = k then ((T / ℓ : ℕ) : ℝ) * (j.totient : ℝ) else 0 :=
          ram_orthogonal j k (T / ℓ) hjpos hkpos hjT' hkT'

private lemma ram_energy_sum (R T : ℕ) (hR : 0 < R) (hT : 0 < T)
    (hdiv : ∀ d ∈ Finset.Icc 1 R, d ∣ T) :
    ∑ r ∈ Finset.Icc 1 T,
      (∑ q ∈ Finset.Icc 1 R,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)) ^ 2 =
      (T : ℝ) * (∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (q.totient : ℝ)) := by
  let U := Finset.Icc 1 R
  let I := Finset.Icc 1 T
  let coef := fun q : ℕ =>
    (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)
  have hUpos : ∀ q ∈ U, 0 < q := by
    intro q hq
    exact (Finset.mem_Icc.mp hq).1
  have hphi_ne : ∀ q ∈ U, (q.totient : ℝ) ≠ 0 := by
    intro q hq
    exact_mod_cast (Nat.totient_pos.mpr (hUpos q hq)).ne'
  have hinner_eq : ∀ r,
      (∑ q ∈ U,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ))
      = ∑ q ∈ U, coef q * ram q r := by
    intro r
    refine Finset.sum_congr rfl ?_
    intro q hq
    dsimp [coef]
    field_simp [hphi_ne q hq]
  calc
    ∑ r ∈ I,
      (∑ q ∈ U,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)) ^ 2
        = ∑ r ∈ I, ∑ q ∈ U, ∑ s ∈ U,
            (coef q * ram q r) * (coef s * ram s r) := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          rw [hinner_eq r, sq, Finset.sum_mul_sum]
    _ = ∑ q ∈ U, ∑ s ∈ U, ∑ r ∈ I,
            (coef q * ram q r) * (coef s * ram s r) := by
          calc
            (∑ r ∈ I, ∑ q ∈ U, ∑ s ∈ U,
              (coef q * ram q r) * (coef s * ram s r))
              = ∑ q ∈ U, ∑ r ∈ I, ∑ s ∈ U,
                  (coef q * ram q r) * (coef s * ram s r) := by
                  exact Finset.sum_comm
            _ = ∑ q ∈ U, ∑ s ∈ U, ∑ r ∈ I,
                  (coef q * ram q r) * (coef s * ram s r) := by
                  refine Finset.sum_congr rfl ?_
                  intro q hq
                  exact Finset.sum_comm
    _ = ∑ q ∈ U, ∑ s ∈ U,
            (coef q * coef s) *
              (∑ r ∈ I, ram q r * ram s r) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          refine Finset.sum_congr rfl ?_
          intro s hs
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro r hr
          ring
    _ = ∑ q ∈ U, ∑ s ∈ U,
            (coef q * coef s) *
              (if q = s then (T : ℝ) * (q.totient : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          refine Finset.sum_congr rfl ?_
          intro s hs
          have horth := ram_orthogonal q s T (hUpos q hq) (hUpos s hs)
            (hdiv q hq) (hdiv s hs)
          rw [show (∑ r ∈ I, ram q r * ram s r) =
              (∑ r ∈ Finset.Icc 1 T, ram q r * ram s r) from rfl, horth]
    _ = ∑ q ∈ U, coef q * coef q * ((T : ℝ) * (q.totient : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          rw [Finset.sum_eq_single q]
          · simp
          · intro s hs hne
            rw [if_neg (fun hqs : q = s => hne hqs.symm)]
            ring
          · intro hnot
            exact (hnot hq).elim
    _ = (T : ℝ) * (∑ q ∈ U,
            ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (q.totient : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro q hq
          dsimp [coef]
          field_simp [hphi_ne q hq]

private lemma ram_prime_cancellation (R ℓ r : ℕ) (hR : 0 < R)
    (hℓU : ℓ ∈ Finset.Icc 1 R) (hℓ : ℓ.Prime) (hℓr : ℓ ∣ r) :
    (∑ q ∈ Finset.Icc 1 R,
      (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)) =
    (∑ j ∈ (Finset.Icc 1 R).filter (fun j => R < ℓ * j ∧ ¬ ℓ ∣ j),
      (ArithmeticFunction.moebius j : ℝ) * ram j r / (j.totient : ℝ)) := by
  let U := Finset.Icc 1 R
  let P := U.filter (fun j => ℓ * j ≤ R ∧ ¬ ℓ ∣ j)
  let Q := U.filter (fun q => ℓ ∣ q ∧ ¬ ℓ * ℓ ∣ q)
  let J := U.filter (fun j => R < ℓ * j ∧ ¬ ℓ ∣ j)
  let term := fun q : ℕ =>
    (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)
  have hUpos : ∀ q ∈ U, 0 < q := by
    intro q hq
    exact (Finset.mem_Icc.mp hq).1
  have hphi_ne : ∀ q ∈ U, (q.totient : ℝ) ≠ 0 := by
    intro q hq
    exact_mod_cast (Nat.totient_pos.mpr (hUpos q hq)).ne'
  have hterm_prime : ∀ j ∈ P, term (ℓ * j) = - term j := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjU, _, hjnot⟩ := hj
    dsimp [term]
    exact ram_term_prime_mul hℓ hjnot (hUpos j hjU) hℓr
  have hsumQ : (∑ q ∈ U.filter (fun q => ℓ ∣ q), term q) =
      ∑ q ∈ Q, term q := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    · intro q hqL hqnotQ
      rw [Finset.mem_filter] at hqL
      have hℓq : ℓ ∣ q := hqL.2
      have hℓ2q : ℓ * ℓ ∣ q := by
        by_contra hnot2
        exact hqnotQ (Finset.mem_filter.mpr ⟨hqL.1, ⟨hℓq, hnot2⟩⟩)
      have hnotsq : ¬ Squarefree q := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro hs
        exact hs ℓ hℓ hℓ2q
      dsimp [term]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotsq]
      simp
  have hPQ : (∑ q ∈ Q, term q) = - (∑ j ∈ P, term j) := by
    have hbij : (∑ j ∈ P, term (ℓ * j)) = ∑ q ∈ Q, term q := by
      refine Finset.sum_nbij (s := P) (t := Q) (f := fun j => term (ℓ * j))
        (g := term) (i := fun j => ℓ * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        obtain ⟨hjU, hjle, hjnot⟩ := hj
        rw [Finset.mem_filter]
        have hjI := Finset.mem_Icc.mp hjU
        constructor
        · rw [Finset.mem_Icc]
          exact ⟨Nat.succ_le_of_lt (Nat.mul_pos hℓ.pos (by omega : 0 < j)),
            hjle⟩
        · constructor
          · exact dvd_mul_right ℓ j
          · intro hsq
            have hlj : ℓ ∣ j := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hsq
            exact hjnot hlj
      · intro j1 hj1 j2 hj2 h
        exact Nat.eq_of_mul_eq_mul_left hℓ.pos h
      · intro q hq
        rw [Finset.mem_coe] at hq
        rw [Finset.mem_filter] at hq
        obtain ⟨hqU, hℓq, hnotsq⟩ := hq
        let j := q / ℓ
        have hqeq : ℓ * j = q := Nat.mul_div_cancel' hℓq
        have hjle : ℓ * j ≤ R := by
          rw [hqeq]
          exact (Finset.mem_Icc.mp hqU).2
        have hjnot : ¬ ℓ ∣ j := by
          intro hℓj
          have hsq : ℓ * ℓ ∣ q := by
            have := Nat.mul_dvd_mul_left ℓ hℓj
            rw [hqeq] at this
            exact this
          exact hnotsq hsq
        have hjpos : 0 < j := by
          by_contra h0
          have hjz : j = 0 := Nat.eq_zero_of_not_pos h0
          have : q = 0 := by rw [← hqeq, hjz, mul_zero]
          exact (hUpos q hqU).ne' this
        have hjU : j ∈ U := by
          rw [Finset.mem_Icc]
          constructor
          · omega
          · exact le_trans (by simpa using Nat.mul_le_mul_right j hℓ.one_le) hjle
        refine ⟨j, ?_, hqeq⟩
        simp only [P, Finset.mem_coe, Finset.mem_filter]
        exact ⟨hjU, hjle, hjnot⟩
      · intro j hj
        rfl
    calc
      (∑ q ∈ Q, term q) = ∑ j ∈ P, term (ℓ * j) := hbij.symm
      _ = ∑ j ∈ P, - term j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            exact hterm_prime j hj
      _ = - (∑ j ∈ P, term j) := by rw [Finset.sum_neg_distrib]
  have hPJ : U.filter (fun j => ¬ ℓ ∣ j) = P ∪ J := by
    ext j
    simp only [P, J, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hjU, hjnot⟩
      by_cases hle : ℓ * j ≤ R
      · exact Or.inl ⟨hjU, hle, hjnot⟩
      · exact Or.inr ⟨hjU, by omega, hjnot⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, h.2.2⟩
  have hdisj : Disjoint P J := by
    rw [Finset.disjoint_left]
    intro j hjP hjJ
    simp only [P, J, Finset.mem_filter] at hjP hjJ
    omega
  change (∑ q ∈ U, term q) = ∑ j ∈ J, term j
  calc
    (∑ q ∈ U, term q)
        = (∑ q ∈ U.filter (fun q => ℓ ∣ q), term q) +
            (∑ q ∈ U.filter (fun q => ¬ ℓ ∣ q), term q) :=
            (Finset.sum_filter_add_sum_filter_not U (fun q => ℓ ∣ q) term).symm
    _ = (∑ q ∈ Q, term q) +
            (∑ j ∈ P, term j + ∑ j ∈ J, term j) := by
            rw [hsumQ, hPJ, Finset.sum_union hdisj]
    _ = - (∑ j ∈ P, term j) +
            (∑ j ∈ P, term j + ∑ j ∈ J, term j) := by rw [hPQ]
    _ = ∑ j ∈ J, term j := by ring

private lemma ram_tail_energy (R T ℓ : ℕ) (hR : 0 < R) (hT : 0 < T)
    (hdiv : ∀ d ∈ Finset.Icc 1 R, d ∣ T)
    (hℓU : ℓ ∈ Finset.Icc 1 R) (hℓ : ℓ.Prime) :
    ∑ r ∈ (Finset.Icc 1 T).filter (fun r => ℓ ∣ r),
      (∑ q ∈ Finset.Icc 1 R,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)) ^ 2 =
      ((T / ℓ : ℕ) : ℝ) *
        (∑ j ∈ (Finset.Icc 1 R).filter (fun j => R < ℓ * j ∧ ¬ ℓ ∣ j),
          ((ArithmeticFunction.moebius j : ℝ)) ^ 2 / (j.totient : ℝ)) := by
  let U := Finset.Icc 1 R
  let I := Finset.Icc 1 T
  let J := U.filter (fun j => R < ℓ * j ∧ ¬ ℓ ∣ j)
  let K := I.filter (fun r => ℓ ∣ r)
  let T' := T / ℓ
  let coef := fun q : ℕ =>
    (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)
  have hUpos : ∀ q ∈ U, 0 < q := by
    intro q hq
    exact (Finset.mem_Icc.mp hq).1
  have hphi_ne : ∀ q ∈ U, (q.totient : ℝ) ≠ 0 := by
    intro q hq
    exact_mod_cast (Nat.totient_pos.mpr (hUpos q hq)).ne'
  have hterm_coef : ∀ q r, q ∈ U →
      (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)
      = coef q * ram q r := by
    intro q r hq
    dsimp [coef]
    field_simp [hphi_ne q hq]
  have hℓT : ℓ ∣ T := hdiv ℓ hℓU
  have hcancel (r : ℕ) (hℓr : ℓ ∣ r) :
      (∑ q ∈ U,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ))
      = ∑ j ∈ J,
        (ArithmeticFunction.moebius j : ℝ) * ram j r / (j.totient : ℝ) := by
    simpa [U, J] using ram_prime_cancellation R ℓ r hR hℓU hℓ hℓr
  have horthJ (j k : ℕ) (hj : j ∈ J) (hk : k ∈ J) :
      (∑ r ∈ K, ram j r * ram k r) =
        if j = k then ((T' : ℕ) : ℝ) * (j.totient : ℝ) else 0 := by
    rw [Finset.mem_filter] at hj hk
    have hjU : j ∈ U := hj.1
    have hkU : k ∈ U := hk.1
    have hjnot : ¬ ℓ ∣ j := hj.2.2
    have hknot : ¬ ℓ ∣ k := hk.2.2
    have hjT : j ∣ T := hdiv j hjU
    have hkT : k ∣ T := hdiv k hkU
    have := ram_orthogonal_multiples hℓ hjnot hknot hℓT hjT hkT
      (hUpos j hjU) (hUpos k hkU)
    simpa [K, I, T'] using this
  calc
    ∑ r ∈ K, (∑ q ∈ U,
        (ArithmeticFunction.moebius q : ℝ) * ram q r / (q.totient : ℝ)) ^ 2
        = ∑ r ∈ K, (∑ j ∈ J, coef j * ram j r) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          have hℓr : ℓ ∣ r := (Finset.mem_filter.mp hr).2
          rw [hcancel r hℓr]
          apply congrArg (fun x : ℝ => x ^ 2)
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjU : j ∈ U := (Finset.mem_filter.mp hj).1
          rw [hterm_coef j r hjU]
    _ = ∑ r ∈ K, ∑ j ∈ J, ∑ k ∈ J,
          (coef j * ram j r) * (coef k * ram k r) := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ j ∈ J, ∑ k ∈ J, ∑ r ∈ K,
          (coef j * ram j r) * (coef k * ram k r) := by
          calc
            (∑ r ∈ K, ∑ j ∈ J, ∑ k ∈ J,
              (coef j * ram j r) * (coef k * ram k r))
              = ∑ j ∈ J, ∑ r ∈ K, ∑ k ∈ J,
                  (coef j * ram j r) * (coef k * ram k r) := by
                  exact Finset.sum_comm
            _ = ∑ j ∈ J, ∑ k ∈ J, ∑ r ∈ K,
                  (coef j * ram j r) * (coef k * ram k r) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  exact Finset.sum_comm
    _ = ∑ j ∈ J, ∑ k ∈ J,
          (coef j * coef k) * (∑ r ∈ K, ram j r * ram k r) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro r hr
          ring
    _ = ∑ j ∈ J, ∑ k ∈ J,
          (coef j * coef k) *
            (if j = k then ((T' : ℕ) : ℝ) * (j.totient : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [horthJ j k hj hk]
    _ = ∑ j ∈ J, coef j * coef j * (((T' : ℕ) : ℝ) * (j.totient : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Finset.sum_eq_single j]
          · simp
          · intro k hk hne
            rw [if_neg (fun hjk : j = k => hne hjk.symm)]
            ring
          · intro hnot
            exact (hnot hj).elim
    _ = ((T' : ℕ) : ℝ) * (∑ j ∈ J,
          ((ArithmeticFunction.moebius j : ℝ)) ^ 2 / (j.totient : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjU : j ∈ U := (Finset.mem_filter.mp hj).1
          dsimp [coef]
          field_simp [hphi_ne j hjU]

private noncomputable def muR (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ)

private noncomputable def phiR (n : ℕ) : ℝ :=
  (n.totient : ℝ)

private lemma ram_one (r : ℕ) : ram 1 r = 1 := by
  rw [ram, Nat.divisors_one, Finset.filter_singleton]
  simp

private lemma ram_squarefree_dvd {g r : ℕ} (hg : Squarefree g) (hgdr : g ∣ r) :
    ram g r = phiR g := by
  have main : ∀ g r, Squarefree g → g ∣ r → ram g r = phiR g := by
    intro g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      intro r hg hgdr
      by_cases hg1 : g = 1
      · subst g
        rw [ram_one]
        simp [phiR]
      · obtain ⟨ℓ, hℓprime, hℓg⟩ := Nat.exists_prime_and_dvd hg1
        let j := g / ℓ
        have hjeq : ℓ * j = g := Nat.mul_div_cancel' hℓg
        have hgpos : 0 < g := Nat.pos_of_ne_zero hg.ne_zero
        have hjpos : 0 < j := by
          by_contra h
          have hjz : j = 0 := Nat.eq_zero_of_not_pos h
          rw [hjz, mul_zero] at hjeq
          exact hg.ne_zero hjeq.symm
        have hℓgt1 : 1 < ℓ := hℓprime.one_lt
        have hjlt : j < g := by
          calc j = 1 * j := by rw [one_mul]
            _ < ℓ * j := Nat.mul_lt_mul_of_pos_right hℓgt1 hjpos
            _ = g := hjeq
        have hj_dvd_g : j ∣ g := ⟨ℓ, by rw [mul_comm, hjeq]⟩
        have hjsq : Squarefree j := hg.squarefree_of_dvd hj_dvd_g
        have hjdr : j ∣ r := dvd_trans hj_dvd_g hgdr
        have hℓnotj : ¬ ℓ ∣ j := by
          intro hℓj
          have hsq' := (Nat.squarefree_iff_prime_squarefree.mp hg) ℓ hℓprime
          apply hsq'
          rw [← hjeq]
          exact mul_dvd_mul_left ℓ hℓj
        have hℓr : ℓ ∣ r := dvd_trans ⟨j, hjeq.symm⟩ hgdr
        have hram : ram g r = ((ℓ : ℝ) - 1) * ram j r := by
          have h := ram_prime_mul_of_dvd hℓprime hℓnotj hℓr
          rw [← hjeq]
          exact h
        have hphi : phiR g = ((ℓ : ℝ) - 1) * phiR j := by
          have h := totient_mul_prime_real hℓprime hℓnotj
          dsimp [phiR] at h ⊢
          rw [hjeq] at h
          exact h
        rw [hram, hphi, ih j hjlt r hjsq hjdr]
  exact main g r hg hgdr

private lemma ram_mul_of_squarefree_coprime {g k r : ℕ}
    (hg : Squarefree g) (hcop : Nat.Coprime g k) (hgdr : g ∣ r) :
    ram (g * k) r = ram g r * ram k r := by
  have main : ∀ g k r, Squarefree g → Nat.Coprime g k → g ∣ r →
      ram (g * k) r = ram g r * ram k r := by
    intro g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      intro k r hg hcop hgdr
      by_cases hg1 : g = 1
      · subst g
        simp [ram_one]
      · obtain ⟨ℓ, hℓprime, hℓg⟩ := Nat.exists_prime_and_dvd hg1
        let j := g / ℓ
        have hjeq : ℓ * j = g := Nat.mul_div_cancel' hℓg
        have hgpos : 0 < g := Nat.pos_of_ne_zero hg.ne_zero
        have hjpos : 0 < j := by
          by_contra h
          have hjz : j = 0 := Nat.eq_zero_of_not_pos h
          rw [hjz, mul_zero] at hjeq
          exact hg.ne_zero hjeq.symm
        have hℓgt1 : 1 < ℓ := hℓprime.one_lt
        have hjlt : j < g := by
          calc j = 1 * j := by rw [one_mul]
            _ < ℓ * j := Nat.mul_lt_mul_of_pos_right hℓgt1 hjpos
            _ = g := hjeq
        have hj_dvd_g : j ∣ g := ⟨ℓ, by rw [mul_comm, hjeq]⟩
        have hjsq : Squarefree j := hg.squarefree_of_dvd hj_dvd_g
        have hℓnotj : ¬ ℓ ∣ j := by
          intro hℓj
          have hsq' := (Nat.squarefree_iff_prime_squarefree.mp hg) ℓ hℓprime
          apply hsq'
          rw [← hjeq]
          exact mul_dvd_mul_left ℓ hℓj
        have hℓnotk : ¬ ℓ ∣ k := by
          have hcopℓ : Nat.Coprime ℓ k :=
            Nat.Coprime.coprime_dvd_left ⟨j, hjeq.symm⟩ hcop
          intro hℓk
          have hdvdg : ℓ ∣ Nat.gcd ℓ k := Nat.dvd_gcd (dvd_refl ℓ) hℓk
          have hgcd : Nat.gcd ℓ k = 1 := hcopℓ.gcd_eq_one
          rw [hgcd] at hdvdg
          exact hℓprime.ne_one (Nat.dvd_one.mp hdvdg)
        have hℓnotjk : ¬ ℓ ∣ j * k := by
          intro h
          rcases hℓprime.dvd_mul.mp h with hℓj | hℓk
          · exact hℓnotj hℓj
          · exact hℓnotk hℓk
        have hℓr : ℓ ∣ r := dvd_trans ⟨j, hjeq.symm⟩ hgdr
        have hjdr : j ∣ r := dvd_trans hj_dvd_g hgdr
        have hjk_cop : Nat.Coprime j k :=
          Nat.Coprime.of_dvd_left hj_dvd_g hcop
        have hgk : g * k = ℓ * (j * k) := by rw [← hjeq, mul_assoc]
        have hram_gk : ram (g * k) r = ((ℓ : ℝ) - 1) * ram (j * k) r := by
          have h := ram_prime_mul_of_dvd hℓprime hℓnotjk hℓr
          rw [hgk]
          exact h
        have hram_g : ram g r = ((ℓ : ℝ) - 1) * ram j r := by
          have h := ram_prime_mul_of_dvd hℓprime hℓnotj hℓr
          rw [← hjeq]
          exact h
        calc
          ram (g * k) r = ((ℓ : ℝ) - 1) * ram (j * k) r := hram_gk
          _ = ((ℓ : ℝ) - 1) * (ram j r * ram k r) := by
                rw [ih j hjlt k r hjsq hjk_cop hjdr]
          _ = (((ℓ : ℝ) - 1) * ram j r) * ram k r := by ring
          _ = ram g r * ram k r := by rw [← hram_g]
  exact main g k r hg hcop hgdr

private lemma ram_mul_coprime_right {k m u : ℕ} (hm0 : 0 < m)
    (hcop : Nat.Coprime k m) :
    ram k (m * u) = ram k u := by
  have main : ∀ m u, 0 < m → Nat.Coprime k m → ram k (m * u) = ram k u := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hm0 hcop
      by_cases hm1 : m = 1
      · subst m
        simp
      · obtain ⟨ℓ, hℓprime, hℓm⟩ := Nat.exists_prime_and_dvd hm1
        let m' := m / ℓ
        have hmeq : ℓ * m' = m := Nat.mul_div_cancel' hℓm
        have hm'pos : 0 < m' := by
          by_contra h
          have hm'z : m' = 0 := Nat.eq_zero_of_not_pos h
          rw [hm'z, mul_zero] at hmeq
          exact (Nat.ne_of_gt hm0) hmeq.symm
        have hℓgt1 : 1 < ℓ := hℓprime.one_lt
        have hm'lt : m' < m := by
          calc m' = 1 * m' := by rw [one_mul]
            _ < ℓ * m' := Nat.mul_lt_mul_of_pos_right hℓgt1 hm'pos
            _ = m := hmeq
        have hm'dvd : m' ∣ m := ⟨ℓ, by rw [mul_comm, hmeq]⟩
        have hcop' : Nat.Coprime k m' := Nat.Coprime.of_dvd_right hm'dvd hcop
        have hℓnotk : ¬ ℓ ∣ k := by
          have hcopℓ : Nat.Coprime ℓ k :=
            Nat.Coprime.coprime_dvd_left ⟨m', hmeq.symm⟩ hcop.symm
          intro hℓk
          have hdvdg : ℓ ∣ Nat.gcd ℓ k := Nat.dvd_gcd (dvd_refl ℓ) hℓk
          have hgcd : Nat.gcd ℓ k = 1 := hcopℓ.gcd_eq_one
          rw [hgcd] at hdvdg
          exact hℓprime.ne_one (Nat.dvd_one.mp hdvdg)
        calc
          ram k (m * u) = ram k ((ℓ * m') * u) := by rw [hmeq]
          _ = ram k (ℓ * (m' * u)) := by rw [mul_assoc]
          _ = ram k (m' * u) := by
                exact ram_coprime_shift hℓprime hℓnotk (u := m' * u)
          _ = ram k u := ih m' hm'lt u hm'pos hcop'
  exact main m u hm0 hcop
private lemma sum_reindex_multiples
    (R d u : ℕ) (hd : 0 < d) (hsq : Squarefree d) :
    (∑ a ∈ Finset.Icc 1 R, muR a * ram a (d * u) / phiR a)
    = ∑ k ∈ (Finset.Icc 1 R).filter (fun k => Nat.Coprime k d),
        (muR k * (∑ h ∈ d.divisors.filter (fun h => h * k ≤ R), muR h) / phiR k)
          * ram k u := by
  let I := Finset.Icc 1 R
  let K := I.filter (fun k => Nat.Coprime k d)
  let Ksq := K.filter (fun k => Squarefree k)
  let H := fun k => d.divisors.filter (fun h => h * k ≤ R)
  let B := fun k => ∑ h ∈ H k, muR h
  let P := (Ksq.product d.divisors).filter (fun p => p.2 * p.1 ≤ R)
  let f := fun a : ℕ => muR a * ram a (d * u) / phiR a
  let pair := fun (k h : ℕ) => (muR k * muR h / phiR k) * ram k u
  change (∑ a ∈ I, f a) = ∑ k ∈ K, ((muR k * B k) / phiR k) * ram k u
  have hL : (∑ a ∈ I, f a) = ∑ a ∈ I.filter (fun a => Squarefree a), f a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro a ha
    by_cases hasq : Squarefree a
    · simp [hasq]
    · have hmu : muR a = 0 := by
        dsimp [muR]
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hasq]
        simp
      dsimp [f]
      rw [hmu]
      simp
  have hR0 : (∑ k ∈ K, ((muR k * B k) / phiR k) * ram k u)
      = ∑ k ∈ Ksq, ((muR k * B k) / phiR k) * ram k u := by
    dsimp only [Ksq]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_cases hksq : Squarefree k
    · simp [hksq]
    · have hmu : muR k = 0 := by
        dsimp [muR]
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hksq]
        simp
      simp [hksq, hmu]
  have hExp : (∑ k ∈ Ksq, ((muR k * B k) / phiR k) * ram k u)
      = ∑ k ∈ Ksq, ∑ h ∈ H k, pair k h := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    dsimp [B, pair, H]
    calc
      ((muR k * (∑ h ∈ d.divisors.filter (fun h => h * k ≤ R), muR h)) / phiR k) *
          ram k u
          = (((∑ h ∈ d.divisors.filter (fun h => h * k ≤ R), muR k * muR h)) /
                phiR k) * ram k u := by
              rw [Finset.mul_sum]
      _ = ((∑ h ∈ d.divisors.filter (fun h => h * k ≤ R),
              (muR k * muR h) / phiR k)) * ram k u := by
              rw [Finset.sum_div]
      _ = ∑ h ∈ d.divisors.filter (fun h => h * k ≤ R),
              (muR k * muR h / phiR k) * ram k u := by
              rw [Finset.sum_mul]
  have hPsum : (∑ k ∈ Ksq, ∑ h ∈ H k, pair k h)
      = ∑ p ∈ P, pair p.1 p.2 := by
    symm
    dsimp only [P, H]
    conv_lhs => rw [Finset.sum_filter]
    rw [Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.sum_filter]
  have hbij : (∑ p ∈ P, pair p.1 p.2)
      = ∑ a ∈ I.filter (fun a => Squarefree a), f a := by
    refine Finset.sum_nbij (fun p : ℕ × ℕ => p.2 * p.1) ?hi ?hinj ?hsurj ?hterm
    · intro p hp
      rcases p with ⟨k, h⟩
      dsimp only [P] at hp
      rw [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hkKsq, hhdiv⟩, hle⟩ := hp
      dsimp only [Ksq, K] at hkKsq
      simp only [Finset.mem_filter] at hkKsq
      obtain ⟨⟨hkI, hkcop⟩, hksq⟩ := hkKsq
      have hh_dvd_d : h ∣ d := (Nat.mem_divisors.mp hhdiv).1
      have hhsq : Squarefree h := hsq.squarefree_of_dvd hh_dvd_d
      have hcop_kh : Nat.Coprime k h :=
        Nat.Coprime.of_dvd_right hh_dvd_d hkcop
      have hcop_hk : Nat.Coprime h k := hcop_kh.symm
      have hproduct_sq : Squarefree (h * k) :=
        (Nat.squarefree_mul hcop_hk).mpr ⟨hhsq, hksq⟩
      simp only [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.succ_le_of_lt (Nat.mul_pos
            (Nat.pos_of_dvd_of_pos hh_dvd_d hd)
            (Finset.mem_Icc.mp hkI).1)
        · exact hle
      · exact hproduct_sq
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨k1, h1⟩
      rcases p2 with ⟨k2, h2⟩
      dsimp only at heq
      dsimp only [P] at hp1 hp2
      rw [Finset.mem_coe] at hp1 hp2
      rw [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      obtain ⟨⟨hk1Ksq, hh1div⟩, _hle1⟩ := hp1
      obtain ⟨⟨hk2Ksq, hh2div⟩, _hle2⟩ := hp2
      dsimp only [Ksq, K] at hk1Ksq hk2Ksq
      simp only [Finset.mem_filter] at hk1Ksq hk2Ksq
      obtain ⟨⟨_hk1I, hkcop1⟩, _hksq1⟩ := hk1Ksq
      obtain ⟨⟨_hk2I, hkcop2⟩, _hksq2⟩ := hk2Ksq
      have hh1dvd : h1 ∣ d := (Nat.mem_divisors.mp hh1div).1
      have hh2dvd : h2 ∣ d := (Nat.mem_divisors.mp hh2div).1
      have hh1pos : 0 < h1 := Nat.pos_of_dvd_of_pos hh1dvd hd
      have hgcd1 : Nat.gcd (h1 * k1) d = h1 := by
        rw [mul_comm]
        exact Nat.gcd_mul_of_coprime_of_dvd hkcop1 hh1dvd
      have hgcd2 : Nat.gcd (h2 * k2) d = h2 := by
        rw [mul_comm]
        exact Nat.gcd_mul_of_coprime_of_dvd hkcop2 hh2dvd
      have hh_eq : h1 = h2 := by
        calc h1 = Nat.gcd (h1 * k1) d := hgcd1.symm
          _ = Nat.gcd (h2 * k2) d := by rw [heq]
          _ = h2 := hgcd2
      have hk_eq : k1 = k2 := by
        have h : h1 * k1 = h1 * k2 := by
          rw [heq, ← hh_eq]
        exact Nat.eq_of_mul_eq_mul_left hh1pos h
      exact Prod.ext hk_eq hh_eq
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haI, hasq⟩ := ha
      have haIcc := Finset.mem_Icc.mp haI
      have hapos : 0 < a := haIcc.1
      let h := Nat.gcd a d
      let k := a / h
      have hdvd_a : h ∣ a := Nat.gcd_dvd_left a d
      have hdvd_d : h ∣ d := Nat.gcd_dvd_right a d
      have hpos : 0 < h := Nat.pos_of_dvd_of_pos hdvd_d hd
      have hk_eq : h * k = a := Nat.mul_div_cancel' hdvd_a
      have hk_dvd_a : k ∣ a := ⟨h, by rw [mul_comm, hk_eq]⟩
      have hk_cop : Nat.Coprime k d := by
        simpa [k, h] using Nat.coprime_div_gcd_of_squarefree hasq
      have hksq : Squarefree k := hasq.squarefree_of_dvd hk_dvd_a
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd_a hapos
      have hkle : k ≤ R := le_trans (Nat.le_of_dvd hapos hk_dvd_a) haIcc.2
      have hkI : k ∈ I := Finset.mem_Icc.mpr ⟨hkpos, hkle⟩
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hkI, hk_cop⟩
      have hkKsq : k ∈ Ksq := Finset.mem_filter.mpr ⟨hkK, hksq⟩
      have hhdiv : h ∈ d.divisors := Nat.mem_divisors.mpr ⟨hdvd_d, hd.ne'⟩
      have hle : h * k ≤ R := by rw [hk_eq]; exact haIcc.2
      refine ⟨(k, h), ?_, ?_⟩
      · dsimp only [P]
        rw [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hkKsq, hhdiv⟩, hle⟩
      · exact hk_eq
    · intro p hp
      rcases p with ⟨k, h⟩
      dsimp only [P] at hp
      rw [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hkKsq, hhdiv⟩, hle⟩ := hp
      dsimp only [Ksq, K] at hkKsq
      simp only [Finset.mem_filter] at hkKsq
      obtain ⟨⟨hkI, hkcop⟩, _hksq⟩ := hkKsq
      have hh_dvd_d : h ∣ d := (Nat.mem_divisors.mp hhdiv).1
      have hhsq : Squarefree h := hsq.squarefree_of_dvd hh_dvd_d
      have hcop_kh : Nat.Coprime k h :=
        Nat.Coprime.of_dvd_right hh_dvd_d hkcop
      have hcop_hk : Nat.Coprime h k := hcop_kh.symm
      have hphi_ne_h : phiR h ≠ 0 := by
        dsimp [phiR]
        exact_mod_cast (Nat.totient_pos.mpr
          (Nat.pos_of_dvd_of_pos hh_dvd_d hd)).ne'
      have hphi_ne_k : phiR k ≠ 0 := by
        dsimp [phiR]
        exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Icc.mp hkI).1).ne'
      have hmu : muR (h * k) = muR k * muR h := by
        dsimp [muR]
        have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_hk
        rw [hm]
        push_cast
        ring
      have hphi : phiR (h * k) = phiR h * phiR k := by
        dsimp [phiR]
        rw [Nat.totient_mul hcop_hk]
        push_cast
        ring
      have hram_hk : ram (h * k) (d * u) = phiR h * ram k u := by
        have h1 := ram_mul_of_squarefree_coprime (g := h) (k := k) (r := d * u)
          hhsq hcop_hk (dvd_mul_of_dvd_left hh_dvd_d u)
        have h2 : ram h (d * u) = phiR h :=
          ram_squarefree_dvd hhsq (dvd_mul_of_dvd_left hh_dvd_d u)
        have h3 : ram k (d * u) = ram k u :=
          ram_mul_coprime_right (k := k) (m := d) (u := u) hd hkcop
        rw [h1, h2, h3]
      have hpair : pair k h = f (h * k) := by
        dsimp [pair, f]
        rw [hmu, hphi, hram_hk]
        field_simp [hphi_ne_h, hphi_ne_k]
      exact hpair
  calc
    ∑ a ∈ I, f a = ∑ a ∈ I.filter (fun a => Squarefree a), f a := hL
    _ = ∑ p ∈ P, pair p.1 p.2 := hbij.symm
    _ = ∑ k ∈ Ksq, ∑ h ∈ H k, pair k h := hPsum.symm
    _ = ∑ k ∈ Ksq, ((muR k * B k) / phiR k) * ram k u := hExp.symm
    _ = ∑ k ∈ K, ((muR k * B k) / phiR k) * ram k u := hR0.symm
private lemma filter_dvd_Icc_eq_image (T m : ℕ) (hm : m ∣ T) (hm0 : 0 < m) :
    (Finset.Icc 1 T).filter (fun r => m ∣ r) =
      (Finset.Icc 1 (T / m)).image (fun k => m * k) := by
  ext r
  constructor
  · intro hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr1, hrT⟩, hrm⟩ := hr
    obtain ⟨k, hk⟩ := hrm
    have hk1 : 1 ≤ k := by
      by_contra hklt
      have hkz : k = 0 := Nat.eq_zero_of_not_pos hklt
      subst hkz
      rw [hk, mul_zero] at hr1
      omega
    have hle : m * k ≤ T := by
      rw [← hk]
      exact hrT
    have hT : m * (T / m) = T := Nat.mul_div_cancel' hm
    have hkle : k ≤ T / m := by
      rw [← hT] at hle
      exact Nat.le_of_mul_le_mul_left hle hm0
    rw [Finset.mem_image]
    refine ⟨k, ?_, hk.symm⟩
    rw [Finset.mem_Icc]
    exact ⟨hk1, hkle⟩
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, hkI, hkr⟩ := hr
    rw [Finset.mem_Icc] at hkI
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · rw [← hkr]
        exact Nat.mul_pos hm0 (by omega : 0 < k)
      · rw [← hkr]
        have hT : m * (T / m) = T := Nat.mul_div_cancel' hm
        rw [← hT]
        exact Nat.mul_le_mul_left m hkI.2
    · rw [← hkr]
      exact dvd_mul_right m k

private lemma energy_multiples
    (R T d : ℕ) (hR : 0 < R) (hT : 0 < T) (hd : 0 < d)
    (hsq : Squarefree d) (hdT : d ∣ T)
    (hdiv : ∀ a ∈ Finset.Icc 1 R, a ∣ T) :
    (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r),
        (∑ a ∈ Finset.Icc 1 R, muR a * ram a r / phiR a) ^ 2)
    = ((T / d : ℕ) : ℝ) *
      (∑ a ∈ (Finset.Icc 1 R).filter (fun a => Nat.Coprime a d),
        (muR a) ^ 2 / phiR a *
          (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), muR h) ^ 2) := by
  let I := Finset.Icc 1 R
  let K := I.filter (fun k => Nat.Coprime k d)
  let U := Finset.Icc 1 (T / d)
  let B := fun k => ∑ h ∈ d.divisors.filter (fun h => h * k ≤ R), muR h
  let coef := fun k => (muR k * B k) / phiR k
  let A := fun r => ∑ a ∈ I, muR a * ram a r / phiR a
  have hKpos : ∀ k ∈ K, 0 < k := by
    intro k hk
    have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
    exact (Finset.mem_Icc.mp hkI).1
  have hKdiv : ∀ k ∈ K, k ∣ T / d := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkI, hkcop⟩ := hk
    exact coprime_dvd_div hkcop hdT (hdiv k hkI) hd
  have hphi_ne : ∀ k ∈ K, phiR k ≠ 0 := by
    intro k hk
    have hkpos : 0 < k := hKpos k hk
    dsimp [phiR]
    exact_mod_cast (Nat.totient_pos.mpr hkpos).ne'
  have hA (u : ℕ) : A (d * u) = ∑ k ∈ K, coef k * ram k u := by
    dsimp [A, coef, B, K, I]
    exact sum_reindex_multiples R d u hd hsq
  have hinj : Set.InjOn (fun u : ℕ => d * u) ↑(Finset.Icc 1 (T / d)) := by
    intro u1 _ u2 _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  calc
    (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r), A r ^ 2)
        = ∑ u ∈ U, A (d * u) ^ 2 := by
          dsimp [U]
          rw [filter_dvd_Icc_eq_image T d hdT hd, Finset.sum_image hinj]
    _ = ∑ u ∈ U, (∑ k ∈ K, coef k * ram k u) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [hA u]
    _ = ∑ k ∈ K, ∑ l ∈ K,
          (coef k * coef l) *
            (if k = l then (((T / d : ℕ)) : ℝ) * phiR k else 0) := by
          calc
            ∑ u ∈ U, (∑ k ∈ K, coef k * ram k u) ^ 2
                = ∑ u ∈ U, ∑ k ∈ K, ∑ l ∈ K,
                    (coef k * ram k u) * (coef l * ram l u) := by
                  refine Finset.sum_congr rfl ?_
                  intro u hu
                  rw [sq, Finset.sum_mul_sum]
            _ = ∑ k ∈ K, ∑ l ∈ K, ∑ u ∈ U,
                    (coef k * ram k u) * (coef l * ram l u) := by
                  calc
                    ∑ u ∈ U, ∑ k ∈ K, ∑ l ∈ K,
                        (coef k * ram k u) * (coef l * ram l u)
                      = ∑ k ∈ K, ∑ u ∈ U, ∑ l ∈ K,
                          (coef k * ram k u) * (coef l * ram l u) := by
                            exact Finset.sum_comm
                    _ = ∑ k ∈ K, ∑ l ∈ K, ∑ u ∈ U,
                          (coef k * ram k u) * (coef l * ram l u) := by
                            refine Finset.sum_congr rfl ?_
                            intro k hk
                            exact Finset.sum_comm
            _ = ∑ k ∈ K, ∑ l ∈ K,
                    (coef k * coef l) *
                      (∑ u ∈ U, ram k u * ram l u) := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  refine Finset.sum_congr rfl ?_
                  intro l hl
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro u hu
                  ring
            _ = ∑ k ∈ K, ∑ l ∈ K,
                    (coef k * coef l) *
                      (if k = l then (((T / d : ℕ)) : ℝ) * phiR k else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  refine Finset.sum_congr rfl ?_
                  intro l hl
                  have horth := ram_orthogonal k l (T / d)
                    (hKpos k hk) (hKpos l hl) (hKdiv k hk) (hKdiv l hl)
                  have hU' : (∑ u ∈ U, ram k u * ram l u) =
                      ∑ u ∈ Finset.Icc 1 (T / d), ram k u * ram l u := by
                    dsimp [U]
                  rw [hU', horth]
                  simp [phiR]
    _ = ∑ k ∈ K, coef k * coef k * ((((T / d : ℕ)) : ℝ) * phiR k) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [Finset.sum_eq_single k]
          · simp
          · intro l hl hne
            rw [if_neg (fun hkl : k = l => hne hkl.symm)]
            ring
          · intro hnot
            exact (hnot hk).elim
    _ = (((T / d : ℕ)) : ℝ) *
          ∑ k ∈ K, (muR k) ^ 2 * (B k) ^ 2 / phiR k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k hk
          dsimp [coef]
          field_simp [hphi_ne k hk]
    _ = (((T / d : ℕ)) : ℝ) *
          ∑ a ∈ (Finset.Icc 1 R).filter (fun a => Nat.Coprime a d),
            (muR a) ^ 2 / phiR a *
              (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), muR h) ^ 2 := by
          congr 1
          dsimp [K, I]
          refine Finset.sum_congr rfl ?_
          intro a ha
          have hapos : 0 < a := by
            rw [Finset.mem_filter] at ha
            exact (Finset.mem_Icc.mp ha.1).1
          have hfilter : d.divisors.filter (fun h => h * a ≤ R)
              = d.divisors.filter (fun h => h ≤ R / a) := by
            ext h
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hh, hle⟩
              exact ⟨hh, (Nat.le_div_iff_mul_le hapos).mpr hle⟩
            · rintro ⟨hh, hle⟩
              exact ⟨hh, (Nat.le_div_iff_mul_le hapos).mp hle⟩
          have hB : B a = ∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), muR h := by
            dsimp [B]
            rw [hfilter]
          rw [hB]
          ring

private lemma abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  dsimp [muR]
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

end FixedEvenTailAux

open FixedEvenTailAux

theorem Conjectures.Goldbach.FixedEvenSelbergSquareForcedSquarefreeDivisor : (by
  classical
  exact ∀ (R T d : ℕ), 0 < R → 0 < T → 0 < d → Squarefree d → d ∣ T →
    let I := Finset.Icc 1 R
    (∀ a ∈ I, a ∣ T) →
    let μ := fun a : ℕ => (ArithmeticFunction.moebius a : ℝ)
    let φ := fun a : ℕ => (a.totient : ℝ)
    let c := fun a r : ℕ => ∑ e ∈ a.divisors.filter (fun e => e ∣ r), (e : ℝ) * μ (a/e)
    let G := ∑ a ∈ I, (μ a)^2 / φ a
    let W := fun r => ((∑ a ∈ I, μ a * c a r / φ a) / G)^2
    let M := (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r), W r) / ((T/d : ℕ) : ℝ)
    M = (∑ a ∈ I.filter (fun a => a.Coprime d),
          (μ a)^2 / φ a * (∑ h ∈ d.divisors.filter (fun h => h ≤ R/a), μ h)^2) / G^2 ∧
    M ≤ (d.divisors.card : ℝ)^2 / G) := by
  classical
  intro R T d hR hT hd hsq hdT I hdiv mu phi c G W M
  have hphi_pos : ∀ a ∈ I, 0 < phi a := by
    intro a ha
    have hapos : 0 < a := (Finset.mem_Icc.mp ha).1
    dsimp [phi]
    exact_mod_cast Nat.totient_pos.mpr hapos
  have hGpos : 0 < G := by
    have hnonneg : ∀ a ∈ I, 0 ≤ mu a ^ 2 / phi a := by
      intro a ha
      exact div_nonneg (sq_nonneg _) (le_of_lt (hphi_pos a ha))
    have hmem1 : (1 : ℕ) ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
    have hle := Finset.single_le_sum (s := I) (f := fun a : ℕ => mu a ^ 2 / phi a)
      hnonneg hmem1
    have h1 : mu 1 ^ 2 / phi 1 = 1 := by
      dsimp [mu, phi]
      rw [ArithmeticFunction.moebius_apply_one]
      simp
    rw [h1] at hle
    linarith
  have hGne : G ≠ 0 := hGpos.ne'
  let S := ∑ a ∈ I.filter (fun a => Nat.Coprime a d),
      (mu a) ^ 2 / phi a *
        (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), mu h) ^ 2
  have hEnergy : (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r),
        (∑ a ∈ I, mu a * c a r / phi a) ^ 2)
      = ((T / d : ℕ) : ℝ) * S := by
    dsimp only [S]
    have he := energy_multiples R T d hR hT hd hsq hdT hdiv
    simpa [I, mu, phi, c, muR, phiR, ram] using he
  have hW_eq : ∀ r, W r = (∑ a ∈ I, mu a * c a r / phi a) ^ 2 / G ^ 2 := by
    intro r
    dsimp [W]
    field_simp [hGne]
  have hsumW : (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r), W r)
      = (((T / d : ℕ) : ℝ) * S) / G ^ 2 := by
    calc
      (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r), W r)
          = ∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r),
              (∑ a ∈ I, mu a * c a r / phi a) ^ 2 / G ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro r hr
            exact hW_eq r
      _ = (∑ r ∈ (Finset.Icc 1 T).filter (fun r => d ∣ r),
              (∑ a ∈ I, mu a * c a r / phi a) ^ 2) / G ^ 2 := by
            rw [Finset.sum_div]
      _ = (((T / d : ℕ) : ℝ) * S) / G ^ 2 := by rw [hEnergy]
  have hTd_ne : (((T / d : ℕ)) : ℝ) ≠ 0 := by
    have hle : d ≤ T := Nat.le_of_dvd hT hdT
    have hpos : 0 < T / d := Nat.div_pos hle hd
    exact_mod_cast hpos.ne'
  have hM_eq : M = S / G ^ 2 := by
    dsimp [M]
    rw [hsumW]
    field_simp [hTd_ne, hGne]
  let C : ℝ := (d.divisors.card : ℝ)
  have hweight_nonneg : ∀ a ∈ I, 0 ≤ (mu a) ^ 2 / phi a := by
    intro a ha
    exact div_nonneg (sq_nonneg _) (le_of_lt (hphi_pos a ha))
  have hB_bound : ∀ a ∈ I.filter (fun a => Nat.Coprime a d),
      |∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), mu h| ≤ C := by
    intro a ha
    let Hf := d.divisors.filter (fun h => h ≤ R / a)
    calc
      |∑ h ∈ Hf, mu h|
          ≤ ∑ h ∈ Hf, |mu h| := Finset.abs_sum_le_sum_abs (fun h => mu h) Hf
      _ ≤ ∑ h ∈ Hf, (1 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro h hh
            simpa [mu, muR] using abs_muR_le_one h
      _ = (Hf.card : ℝ) := by simp
      _ ≤ C := by
            dsimp [C, Hf]
            exact_mod_cast (Finset.card_filter_le d.divisors (fun h => h ≤ R / a))
  have hB_sq_bound : ∀ a ∈ I.filter (fun a => Nat.Coprime a d),
      (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), mu h) ^ 2 ≤ C ^ 2 := by
    intro a ha
    have h1 := pow_le_pow_left₀ (abs_nonneg (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), mu h))
      (hB_bound a ha) 2
    simpa [sq_abs] using h1
  have hsum_filter_le :
      (∑ a ∈ I.filter (fun a => Nat.Coprime a d), (mu a) ^ 2 / phi a) ≤ G := by
    dsimp [G]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro a ha
    split_ifs with hc
    · exact le_rfl
    · exact hweight_nonneg a ha
  have hS_bound : S ≤ C ^ 2 * G := by
    dsimp [S]
    calc
      (∑ a ∈ I.filter (fun a => Nat.Coprime a d),
          (mu a) ^ 2 / phi a *
            (∑ h ∈ d.divisors.filter (fun h => h ≤ R / a), mu h) ^ 2)
          ≤ ∑ a ∈ I.filter (fun a => Nat.Coprime a d),
              (mu a) ^ 2 / phi a * C ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro a ha
            have haI : a ∈ I := (Finset.mem_filter.mp ha).1
            exact mul_le_mul_of_nonneg_left (hB_sq_bound a ha)
              (hweight_nonneg a haI)
      _ = C ^ 2 *
            (∑ a ∈ I.filter (fun a => Nat.Coprime a d), (mu a) ^ 2 / phi a) := by
            rw [← Finset.sum_mul]
            ring
      _ ≤ C ^ 2 * G := mul_le_mul_of_nonneg_left hsum_filter_le (sq_nonneg C)
  have hM_le : M ≤ C ^ 2 / G := by
    rw [hM_eq]
    calc
      S / G ^ 2 ≤ (C ^ 2 * G) / G ^ 2 :=
        div_le_div_of_nonneg_right hS_bound (sq_nonneg G)
      _ = C ^ 2 / G := by
        field_simp [hGne]
  constructor
  · simpa [S] using hM_eq
  · simpa [C] using hM_le
