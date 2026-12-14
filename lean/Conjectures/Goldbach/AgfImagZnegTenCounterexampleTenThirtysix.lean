import Mathlib

/- Adapted from Conjectures.Goldbach.Zsqrt2PrimeNormDichotomy,
   Goldbach Proofs (Apache-2.0). Exclude the square case by positivity. -/
private lemma pn (z : Zsqrtd (-10)) (hz : Prime z) (hi : 0 < z.im) :
    z.norm.natAbs.Prime := by
  have hn0 : z.norm.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero,Zsqrtd.norm_def]
    nlinarith
  -- z divides the absolute value of its norm.
  have hzdvd : z ∣ ((z.norm.natAbs : ℕ) : Zsqrtd (-10)) := by
    have h1 : z ∣ ((z.norm : ℤ) : Zsqrtd (-10)) := ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩
    have h2 : z.norm ∣ ((z.norm.natAbs : ℕ) : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have h3 := map_dvd (Int.castRingHom (Zsqrtd (-10))) h2
    simp only [eq_intCast, Int.cast_natCast] at h3
    exact h1.trans h3
  -- A prime element dividing a nonzero natural number divides a rational prime.
  have hfind : ∀ m : ℕ, m ≠ 0 → z ∣ (m : Zsqrtd (-10)) →
      ∃ p : ℕ, p.Prime ∧ z ∣ (p : Zsqrtd (-10)) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih hm hzm
    by_cases h1 : m = 1
    · subst h1
      rw [Nat.cast_one] at hzm
      exact absurd (isUnit_of_dvd_one hzm) hz.not_isUnit
    · have hp := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        exact hm hk
      have hklt : k < m := by
        have h2 := hp.two_le
        have h3 : 0 < k := Nat.pos_of_ne_zero hk0
        nlinarith
      rw [hk, Nat.cast_mul] at hzm
      rcases hz.dvd_or_dvd hzm with h | h
      · exact ⟨_, hp, h⟩
      · exact ih k hklt hk0 h
  obtain ⟨p, hp, w, hw⟩ := hfind _ hn0 hzdvd
  -- Taking norms in p = z * w gives |N z| * |N w| = p ^ 2.
  have hnorm : z.norm * w.norm = (p : ℤ) * p := by
    have h1 := Zsqrtd.norm_natCast (d := -10) p
    rw [hw, Zsqrtd.norm_mul] at h1
    exact h1
  have hnat : z.norm.natAbs * w.norm.natAbs = p ^ 2 := by
    have h1 := congrArg Int.natAbs hnorm
    simpa [Int.natAbs_mul, sq] using h1
  obtain ⟨m, hm, hmeq⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, hnat.symm⟩
  interval_cases m
  · rw [pow_zero] at hmeq
    exact absurd (Zsqrtd.norm_eq_one_iff.mp hmeq) hz.not_isUnit
  · rw [hmeq, pow_one]
    exact hp
  · have h1 : w.norm.natAbs = 1 := by
      rw [hmeq] at hnat
      exact Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by have := hp.pos; positivity) (by simpa using hnat)
    have hn : w.norm = 1 := by
      have he := congrArg (fun n : ℕ => (n : ℤ)) h1
      rw [Int.natCast_natAbs,abs_of_nonneg (by rw [Zsqrtd.norm_def]; nlinarith [sq_nonneg w.re,sq_nonneg w.im] : 0 ≤ w.norm)] at he
      exact he
    rw [Zsqrtd.norm_def] at hn
    have him : w.im = 0 := by nlinarith
    have hre : w.re ^ 2 = 1 := by nlinarith
    have he := congrArg Zsqrtd.im hw
    simp [him] at he
    rcases sq_eq_one_iff.mp hre with h|h <;> simp [h] at he <;> omega

private def f (a b : ℕ) := a^2 + 10*b^2

private def table : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 11, 7, 7, 7, 11, 19, 7, 89, 3, 7, 7, 11, 19, 37, 3, 13, 7, 7, 23, 19, 11, 47, 11, 7, 7, 23, 23, 7, 13, 3, 7, 7, 3, 11, 7],
  [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 7, 7, 3, 13, 7, 3, 11, 11, 3, 11, 23, 3, 19, 11, 3, 7, 13, 3, 7, 19, 3, 13, 7, 3, 11, 7, 3, 47, 7, 3, 13, 37, 3, 23, 13],
  [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
  [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 13, 23, 3, 11, 13, 3, 7, 13, 3, 7, 11, 3, 37, 7, 11, 19, 7, 11, 13, 7, 7, 11, 19, 37, 23, 11, 41, 7, 11, 3, 13, 13, 3, 13, 7],
  [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 7, 11, 3, 7, 7, 3, 13, 7, 3, 23, 7, 3, 7, 13, 3, 19, 23, 3, 7, 7, 3, 7, 41, 3, 13, 7, 3, 89, 7, 3, 11, 7, 3, 7, 11]]

private def proper (d n : ℕ) : Prop := 1 < d ∧ d < n ∧ n % d = 0
private instance (d n : ℕ) : Decidable (proper d n) := by unfold proper; infer_instance

private lemma cert : ∀ a : Fin 10, ∀ b : Fin 36, 0 < a.val → 0 < b.val →
    let d := (table.getD a.val []).getD b.val 0
    proper d (f a.val b.val) ∨ proper d (f (10-a.val) (36-b.val)) := by
  intro a
  fin_cases a <;> decide +kernel

private lemma reject {d n : ℕ} (hd : proper d n) (hp : n.Prime) : False := by
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd.2.2) with h|h
  · exact hd.1.ne h.symm
  · exact hd.2.1.ne h

private lemma finiteNoPair : ∀ a : Fin 10, ∀ b : Fin 36, 0 < a.val → 0 < b.val →
    ¬ ((f a.val b.val).Prime ∧ (f (10-a.val) (36-b.val)).Prime) := by
  intro a b ha hb h
  exact (cert a b ha hb).elim (fun hd => reject hd h.1) (fun hd => reject hd h.2)

private lemma pn' (z : Zsqrtd (-10)) (hz : Prime z) (ha : 0 < z.re) (hb : 0 < z.im) :
    (f z.re.toNat z.im.toNat).Prime := by
  have he : z.norm.natAbs = f z.re.toNat z.im.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (by rw [Zsqrtd.norm_def];nlinarith : 0 ≤ z.norm)]
    unfold f
    rw [Zsqrtd.norm_def]
    push_cast
    rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le]
    ring
  exact he ▸ pn z hz hb

theorem Conjectures.Goldbach.AgfImagZnegTenCounterexampleTenThirtysix : (by
  classical
  exact ¬ ∃ p q : Zsqrtd (-10),
    Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
    p + q = ⟨10, 36⟩) := by
  rintro ⟨p,q,pp,pq,pa,pb,qa,qb,he⟩
  have hx := congrArg Zsqrtd.re he
  have hy := congrArg Zsqrtd.im he
  change p.re + q.re = 10 at hx
  change p.im + q.im = 36 at hy
  refine finiteNoPair ⟨p.re.toNat,by omega⟩ ⟨p.im.toNat,by omega⟩
    (by simp [pa]) (by simp [pb]) ⟨pn' p pp pa pb,?_⟩
  change (f (10-p.re.toNat) (36-p.im.toNat)).Prime
  rw [show 10-p.re.toNat = q.re.toNat by omega,show 36-p.im.toNat = q.im.toNat by omega]
  exact pn' q pq qa qb
