import Mathlib

-- Signed progression estimate of Guo, Li, Luo, Shen and Yan, Goldbach below two.
-- We select a minimal divisor above the square root and count points from their minimum.

open Finset
namespace SignedMoment

noncomputable def tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

-- Each divisor contributes a pair of complementary factors. We enlarge the
-- resulting hyperbolic region to a square where the two sums separate.
lemma moment_step (k N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ (k+1) / n ≤
      (∑ n ∈ Icc 1 N, tau n ^ k / n)^2 := by
  let D := Icc 1 N
  let P := D.sigma (fun n => n.divisors)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  let w := fun n : ℕ => tau n ^ k / n
  have prod (x : Σ _ : ℕ, ℕ) (hx : x ∈ P) : (e x).1 * (e x).2 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)
  have proper : P.image e ⊆ D ×ˢ D := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hn := mem_Icc.mp (mem_sigma.mp hx).1
    have hprod := prod x hx
    have ha : 0 < (e x).1 := Nat.pos_of_dvd_of_pos ⟨_,hprod.symm⟩ hn.1
    have hb : 0 < (e x).2 := Nat.pos_of_dvd_of_pos ⟨(e x).1, by rw [mul_comm, hprod]⟩ hn.1
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨ha,?_⟩,mem_Icc.mpr ⟨hb,?_⟩⟩
    · exact (Nat.le_mul_of_pos_right _ hb).trans (hprod.le.trans hn.2)
    · exact (Nat.le_mul_of_pos_left _ ha).trans (hprod.le.trans hn.2)
  have hein : Set.InjOn e (P : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    have hac : a = c := (prod _ hx).symm.trans (by rw [he]; exact prod _ hy)
    have hbd : b = d := congrArg Prod.fst he
    rw [hac,hbd]
  calc
    _ = ∑ x ∈ P, w x.1 := by
      unfold P
      rw [sum_sigma]
      apply sum_congr rfl
      intro n _
      change tau n ^ (k+1) / (n : ℝ) = ∑ _d ∈ n.divisors, w n
      rw [sum_const, nsmul_eq_mul, pow_succ]
      unfold w tau
      ring
    _ ≤ ∑ y ∈ D ×ˢ D, w y.1 * w y.2 := by
      apply sum_le_sum_of_injOn e hein proper
      · intro x hx
        generalize he : e x = p
        have hd := prod x hx
        rw [he] at hd
        unfold w
        rw [← hd, Nat.cast_mul, div_mul_div_comm, ← mul_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le _ _) k)
          (by positivity)
      · intro p _ _
        unfold w tau
        positivity
    _ = _ := by
      rw [sum_product, sq, sum_mul]
      apply sum_congr rfl
      intro i _
      exact (mul_sum D w (w i)).symm

lemma sum_tau_pow_div_le (k N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ k / n ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    simp only [pow_zero, one_div]
    rcases N with _|N
    · simp
    · have hh := harmonic_le_one_add_log (N+1)
      rw [max_eq_right (show (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) by simp)]
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  | succ k ih =>
    refine (moment_step k N).trans ?_
    rw [pow_succ 2 k, pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun n _ =>
      div_nonneg (pow_nonneg (tau_nonneg n) _) (Nat.cast_nonneg _)) ih 2


lemma piece {h : ℝ} (hh : 1 ≤ h) {n : ℕ} (hn : h < n) :
    ∃ d : ℕ, d ∣ n ∧ h < (d : ℝ)^2 ∧ ((d : ℝ) ≤ h ∨ d.Prime) := by
  let T := n.divisors.filter (fun a : ℕ => h < (a : ℝ)^2)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt hh hn
  have hn0 : n ≠ 0 := by exact_mod_cast (show (n : ℝ) ≠ 0 by linarith)
  have hnT : n ∈ T := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn0⟩, by nlinarith⟩
  have hne : T.Nonempty := ⟨n, hnT⟩
  let d := T.min' hne
  obtain ⟨hdm,hds⟩ := mem_filter.mp (show d ∈ T from T.min'_mem _)
  have hd := (Nat.mem_divisors.mp hdm).1
  by_cases hsmall : (d : ℝ) ≤ h
  · exact ⟨d, hd, hds, .inl hsmall⟩
  have hd1 : 1 < d := by exact_mod_cast (show (1 : ℝ) < d by linarith)
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1.ne'
  have hpd : p ∣ d := Nat.minFac_dvd d
  let b := d / p
  have hb : (b : ℝ)^2 ≤ h := by
    by_contra! hgt
    have hbT : b ∈ T := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hpd).trans hd, hn0⟩, hgt⟩
    exact (not_lt_of_ge (T.min'_le b hbT)) (Nat.div_lt_self (by omega) hp.one_lt)
  refine ⟨p, hpd.trans hd, ?_, .inr hp⟩
  by_contra! hple
  have he : (b : ℝ) * p = d := by exact_mod_cast Nat.div_mul_cancel hpd
  have hle : (d : ℝ)^2 ≤ h^2 := by
    rw [← he, mul_pow, sq h]
    exact mul_le_mul hb hple (sq_nonneg _) (by linarith)
  exact hsmall (le_of_sq_le_sq hle (by linarith))

lemma tau_le {h M : ℝ} (hh : 1 ≤ h) (hM : 1 ≤ M) (k : ℕ) (n : ℕ)
    (hn : 0 < n) (hs : (n : ℝ)^2 ≤ h^k)
    (hm : ∀ d : ℕ, d ∣ n → (d : ℝ) ≤ h → tau d ≤ M) :
    tau n ≤ 2^k * M^(k+1) := by
  induction k generalizing n with
  | zero =>
    have hle : (n : ℝ) ≤ h := by rw [pow_zero] at hs; nlinarith
    simpa using hm n (dvd_refl _) hle
  | succ k ih =>
    by_cases hle : (n : ℝ) ≤ h
    · refine (hm n (dvd_refl _) hle).trans ?_
      have hp : M ≤ M ^ (k + 1 + 1) := le_self_pow₀ hM (by omega)
      exact hp.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    obtain ⟨d,hd,hds,hchoice⟩ := piece hh (lt_of_not_ge hle)
    have ht : tau d ≤ 2 * M := by
      rcases hchoice with hdle | hp
      · linarith [hm d hd hdle]
      · have : tau d = 2 := by
          simp [tau, hp.divisors, hp.one_lt.ne]
        linarith
    obtain ⟨b,hb⟩ := hd
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
    have hbs : (b : ℝ)^2 ≤ h^k := by
      rw [hb, Nat.cast_mul, mul_pow, pow_succ h k, mul_comm (h^k)] at hs
      apply le_of_mul_le_mul_left _ (show 0 < h by linarith)
      exact (mul_le_mul_of_nonneg_right hds.le (sq_nonneg _)).trans hs
    have hi := ih b hb0 hbs (fun t ht => hm t (ht.trans ⟨d, by rw [mul_comm,hb]⟩))
    calc
      _ = tau (d * b) := by rw [hb]
      _ ≤ tau d * tau b := tau_mul_le _ _
      _ ≤ (2 * M) * (2^k * M^(k+1)) := mul_le_mul ht hi (tau_nonneg _) (by positivity)
      _ = _ := by ring


lemma short {h : ℝ} (hh : 1 ≤ h) (n : ℕ) (hn : 0 < n) (hn8 : (n : ℝ) ≤ h^8)
    (C : ℕ) :
    tau n ^ C ≤ (2 : ℝ) ^ (16*C) *
      ∑ d ∈ Icc 1 ⌊h⌋₊, if d ∣ n then tau d ^ (17*C) else 0 := by
  let T := (Icc 1 ⌊h⌋₊).filter (fun d : ℕ => d ∣ n)
  have hmem (d : ℕ) (hd : d ∣ n) (hdh : (d : ℝ) ≤ h) : d ∈ T :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_floor hdh⟩,hd⟩
  have h1 : 1 ∈ T := hmem 1 (one_dvd n) (by simpa using hh)
  obtain ⟨m,hm,hmax⟩ := exists_max_image T tau ⟨1,h1⟩
  have hm1 : 1 ≤ tau m := by simpa [tau] using hmax 1 h1
  have h16 : (n : ℝ)^2 ≤ h^16 := by
    simpa only [← pow_mul] using (pow_le_pow_left₀ (Nat.cast_nonneg n) hn8 2)
  have hb := tau_le hh hm1 16 n hn h16 (fun d hd hdh => hmax d (hmem d hd hdh))
  rw [← sum_filter]
  calc
    _ ≤ ((2 : ℝ) ^ 16 * tau m ^ 17) ^ C := pow_le_pow_left₀ (tau_nonneg _) hb C
    _ = (2 : ℝ)^(16*C) * tau m ^ (17*C) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun d => tau d ^ (17*C))
        (fun d _ => pow_nonneg (tau_nonneg d) _) hm) (by positivity)


lemma product_step {r a v : ℤ} {q d : ℕ} (hr : Int.gcd r q = 1)
    (ha : a ≡ r [ZMOD (q : ℤ)]) (hv : v ≡ r [ZMOD (q : ℤ)])
    (hda : d ∣ a.natAbs) (hdv : d ∣ v.natAbs) :
    ((q * d : ℕ) : ℤ) ∣ v - a := by
  have hcop : q.Coprime a.natAbs := by
    have hdiv := Int.gcd_dvd_right a q
    have hd := (ha.of_dvd hdiv).dvd_iff.mp (Int.gcd_dvd_left a q)
    have hg : Int.gcd a q ∣ 1 := by
      have ht := Int.dvd_coe_gcd hd hdiv
      rw [hr] at ht
      exact Int.natCast_dvd_natCast.mp ht
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg
    exact (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hg)).symm
  apply Int.natCast_dvd.mpr
  apply (hcop.coprime_dvd_right hda).mul_dvd_of_dvd_of_dvd
  · exact Int.natCast_dvd.mp (ha.trans hv.symm).dvd
  · exact Int.natCast_dvd.mp (dvd_sub (Int.natCast_dvd.mpr hdv) (Int.natCast_dvd.mpr hda))

lemma spaced {A B : ℤ} {L : ℝ} (hAB : (B : ℝ) - A ≤ L)
    (V : Finset ℤ) (hV : V ⊆ Icc A B) (m : ℕ) (hm : 0 < m) (hmL : (m : ℝ) ≤ L)
    (hs : ∀ a ∈ V, ∀ v ∈ V, (m : ℤ) ∣ v - a) :
    (V.card : ℝ) ≤ 2 * L / m := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < L := hm0.trans_le hmL
  by_cases hne : V.Nonempty
  · let a := V.min' hne
    have ha : a ∈ V := V.min'_mem _
    let f := fun v : ℤ => (v - a).natAbs / m
    have eqn (v : ℤ) (hv : v ∈ V) : (f v : ℤ) * m = v - a := by
      have hav : a ≤ v := V.min'_le v hv
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Int.natCast_dvd.mp (hs a ha v hv)),
        Int.natAbs_of_nonneg (sub_nonneg.mpr hav)]
    have hcard : V.card ≤ (Iic ⌊L / (m : ℝ)⌋₊).card := by
      apply card_le_card_of_injOn f
      · intro v hv
        have he : (f v : ℝ) * m = (v : ℝ) - a := by exact_mod_cast eqn v hv
        apply mem_Iic.mpr
        apply Nat.le_floor
        rw [le_div_iff₀ hm0, he]
        exact (sub_le_sub (Int.cast_le.mpr (mem_Icc.mp (hV hv)).2)
          (Int.cast_le.mpr (mem_Icc.mp (hV ha)).1)).trans hAB
      · intro v hv w hw hvw
        have eq := eqn v hv
        rw [hvw, eqn w hw] at eq
        omega
    rw [Nat.card_Iic] at hcard
    have hone : 1 ≤ L / (m : ℝ) := (one_le_div hm0).mpr hmL
    calc
      _ ≤ (⌊L / (m : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ L / m + L / m := add_le_add (Nat.floor_le (by positivity)) hone
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity


lemma divisor_row {h L : ℝ} {A B r : ℤ} {q : ℕ}
    (hq : 0 < q) (hr : Int.gcd r q = 1) (hAB : (B : ℝ) - A ≤ L)
    (hL : (q : ℝ) * h ≤ L) (hh : 1 ≤ h)
    (V : Finset ℤ) (hV : ∀ v ∈ V, v ∈ Icc A B ∧ v ≡ r [ZMOD (q : ℤ)])
    (k d : ℕ) (hd : d ∈ Icc 1 ⌊h⌋₊) :
    (∑ v ∈ V, if d ∣ v.natAbs then tau d ^ k else 0) ≤
      (2 * L / q) * (tau d ^ k / d) := by
  let W := V.filter fun v => d ∣ v.natAbs
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hdh : (d : ℝ) ≤ h :=
    (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith))
  have hmL : ((q*d : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hdh (Nat.cast_nonneg _)).trans hL
  have hw : W ⊆ Icc A B := fun v hv => (hV v (mem_filter.mp hv).1).1
  have hc := spaced hAB W hw (q*d) (Nat.mul_pos hq hd0) hmL (by
    intro a ha v hv
    obtain ⟨haV,hda⟩ := mem_filter.mp ha
    obtain ⟨hvV,hdv⟩ := mem_filter.mp hv
    exact product_step hr (hV a haV).2 (hV v hvV).2 hda hdv)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (tau_nonneg d) k)).trans_eq ?_
  rw [Nat.cast_mul]
  ring

lemma average {h L : ℝ} (hh : 1 ≤ h) (hL : 0 < L)
    {A B r : ℤ} {q : ℕ} (hq : 0 < q) (hr : Int.gcd r q = 1)
    (hAB : (B : ℝ) - A ≤ L) (hqh : (q : ℝ) * h ≤ L)
    (hv : ∀ v ∈ Icc A B, (v.natAbs : ℝ) ≤ h ^ 8) (C : ℕ) :
    ∑ v ∈ (Icc A B).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)]),
      tau v.natAbs ^ C ≤
      (2 * L / (q : ℝ)) * (2 : ℝ) ^ (16 * C) * (1 + Real.log h) ^ (2 ^ (17 * C)) := by
  let V := (Icc A B).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)])
  let D := Icc 1 ⌊h⌋₊
  have hV : ∀ v ∈ V, v ∈ Icc A B ∧ v ≡ r [ZMOD (q : ℤ)] := by
    intro v hvV
    obtain ⟨hm,_,hc⟩ := mem_filter.mp hvV
    exact ⟨hm,hc⟩
  have hsum : ∑ d ∈ D, tau d ^ (17*C) / (d : ℝ) ≤
      (1 + Real.log h) ^ (2 ^ (17 * C)) := by
    have hlog := Real.log_le_log (show 0 < max 1 (⌊h⌋₊ : ℝ) by positivity)
      (max_le hh (Nat.floor_le (by linarith)))
    have h0 := Real.log_nonneg (le_max_left (1 : ℝ) (⌊h⌋₊ : ℝ))
    exact (sum_tau_pow_div_le (17*C) ⌊h⌋₊).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  calc
    _ ≤ ∑ v ∈ V, (2 : ℝ) ^ (16*C) *
        ∑ d ∈ D, if d ∣ v.natAbs then tau d ^ (17*C) else 0 := by
      refine sum_le_sum ?_
      intro v hvV
      obtain ⟨hm,hn,_⟩ := mem_filter.mp hvV
      exact short hh v.natAbs (Int.natAbs_pos.mpr hn) (hv v hm) C
    _ = (2 : ℝ) ^ (16*C) *
        ∑ d ∈ D, ∑ v ∈ V, if d ∣ v.natAbs then tau d ^ (17*C) else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (2 : ℝ) ^ (16*C) * ∑ d ∈ D, (2 * L / q) * (tau d ^ (17*C) / d) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      exact fun d hd => divisor_row hq hr hAB hqh hh V hV (17*C) d hd
    _ = (2 * L / q) * 2 ^ (16*C) * ∑ d ∈ D, tau d ^ (17*C) / (d : ℝ) := by
      rw [← mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end SignedMoment

theorem Conjectures.Goldbach.PortSignedProgressionsDivisorMoment : (by
  classical
  exact
    let tau := fun n : ℕ => (n.divisors.card : ℝ)
    ∀ (h L : ℝ), 1 ≤ h → 0 < L → ∀ (A B r : ℤ) (q : ℕ),
      0 < q → Int.gcd r q = 1 → (B : ℝ) - (A : ℝ) ≤ L → (q : ℝ) * h ≤ L →
      (∀ v ∈ Finset.Icc A B, (v.natAbs : ℝ) ≤ h ^ 8) →
      ∀ C : ℕ,
        ∑ v ∈ (Finset.Icc A B).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)]),
          tau v.natAbs ^ C ≤
        (2 * L / (q : ℝ)) * (2 : ℝ) ^ (16 * C) * (1 + Real.log h) ^ (2 ^ (17 * C))) := by
  classical
  intro tau h L hh hL A B r q hq hr hAB hqh hv C
  exact SignedMoment.average hh hL hq hr hAB hqh hv C
