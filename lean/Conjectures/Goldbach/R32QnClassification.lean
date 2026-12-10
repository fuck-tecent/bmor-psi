import Mathlib

private def ZeroModTwo (n : ℕ) (c : ZMod n) : Prop :=
  ∀ h : 2 ∣ n, ZMod.castHom h (ZMod 2) c = 0

private theorem two_units_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (c : ZMod (p ^ k)) (hc : ZeroModTwo (p ^ k) c) :
    ∃ x y : ZMod (p ^ k), IsUnit x ∧ IsUnit y ∧ x + y = c := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hunit (u : ZMod (p ^ k)) : IsUnit u ↔ red u ≠ 0 := by
    rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk,
      ne_eq, ZMod.natCast_eq_zero_iff]
  by_cases hr : red (c - 1) = 0
  · have hrc : red c = 1 := sub_eq_zero.mp (by simpa only [map_sub, map_one] using hr)
    have hp₂ : p ≠ 2 := by
      rintro rfl
      have hz : red c = 0 := hc (dvd_pow_self 2 hk.ne')
      exact one_ne_zero (hrc.symm.trans hz)
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
      exact hp₂ (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    refine ⟨-1, c + 1, isUnit_one.neg, (hunit _).mpr ?_, by abel⟩
    simpa only [map_add, map_one, hrc, one_add_one_eq_two] using htwo
  · exact ⟨1, c - 1, isUnit_one, (hunit _).mpr hr, by abel⟩

/-- Pairwise coprime factors combine by the Chinese remainder theorem. -/
private theorem two_units (n : ℕ) : 2 ≤ n → ∀ c : ZMod n, ZeroModTwo n c →
    ∃ x y : ZMod n, IsUnit x ∧ IsUnit y ∧ x + y = c := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one => intro h; omega
  | prime_pow p k hp hk => exact fun _ => two_units_prime_pow p k hp hk
  | coprime a b ha hb hab iha ihb =>
    intro _ c hc
    let e := ZMod.chineseRemainder hab
    have da : a ∣ a * b := dvd_mul_right a b
    have db : b ∣ a * b := dvd_mul_left b a
    have e₁ : (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom = ZMod.castHom da (ZMod a) :=
      Subsingleton.elim _ _
    have e₂ : (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom = ZMod.castHom db (ZMod b) :=
      Subsingleton.elim _ _
    have hc₁ : ZeroModTwo a (e c).1 := by
      intro h
      change ZMod.castHom h (ZMod 2) (((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom) c) = 0
      rw [e₁, ← RingHom.comp_apply, ZMod.castHom_comp]
      exact hc (dvd_trans h da)
    have hc₂ : ZeroModTwo b (e c).2 := by
      intro h
      change ZMod.castHom h (ZMod 2) (((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom) c) = 0
      rw [e₂, ← RingHom.comp_apply, ZMod.castHom_comp]
      exact hc (dvd_trans h db)
    obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := iha ha (e c).1 hc₁
    obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := ihb hb (e c).2 hc₂
    have hx : IsUnit (x₁, x₂) := Prod.isUnit_iff.mpr ⟨hx₁, hx₂⟩
    have hy : IsUnit (y₁, y₂) := Prod.isUnit_iff.mpr ⟨hy₁, hy₂⟩
    refine ⟨e.symm (x₁, x₂), e.symm (y₁, y₂), hx.map e.symm.toRingHom, hy.map e.symm.toRingHom, ?_⟩
    rw [← map_add, show (x₁, x₂) + (y₁, y₂) = e c from Prod.ext h₁ h₂, e.symm_apply_apply]

private def PrimeClass (n : ℕ) (x : ZMod n) : Prop :=
  IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x

private theorem only_even_class {n : ℕ} (d : 2 ∣ n) {x : ZMod n} (hx : PrimeClass n x)
    (hz : ZMod.castHom d (ZMod 2) x = 0) : x = 2 := by
  rcases hx with h | ⟨p, hp, _, rfl⟩
  · exact ((h.map (ZMod.castHom d (ZMod 2))).ne_zero hz).elim
  · rw [map_natCast, ZMod.natCast_eq_zero_iff] at hz
    have hp₂ : (2 : ℕ) = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hz
    subst p
    rfl

private theorem odd_classes_of_two_cover {n : ℕ} (d : 2 ∣ n)
    (cover : ∀ c : ZMod n, ∃ x y : ZMod n, PrimeClass n x ∧ PrimeClass n y ∧ x + y = c)
    (c : ZMod n) (hc : ZMod.castHom d (ZMod 2) c = 1) : PrimeClass n c := by
  obtain ⟨x, y, hx, hy, he⟩ := cover (c + 2)
  let r := ZMod.castHom d (ZMod 2)
  have hs : r x + r y = 1 := by
    rw [← map_add, he, map_add]
    change r c + r (2 : ℕ) = 1
    rw [map_natCast, hc]
    decide
  by_cases h : r x = 0
  · have hx₂ := only_even_class d hx h
    rw [hx₂] at he
    rwa [show y = c by exact add_left_cancel (he.trans (add_comm c 2))] at hy
  · have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hrx := (cases₂ (r x)).resolve_left h
    have hry : r y = 0 := add_left_cancel ((congrArg (· + r y) hrx).symm.trans (hs.trans (add_zero 1).symm))
    have hy₂ := only_even_class d hy hry
    rw [hy₂] at he
    rwa [add_right_cancel he] at hx

private theorem two_cover_of_odd_classes {n : ℕ} (hn : 2 ≤ n) (d : 2 ∣ n)
    (haveOdd : ∀ a : ZMod n, ZMod.castHom d (ZMod 2) a = 1 → PrimeClass n a)
    (c : ZMod n) : ∃ x y : ZMod n, PrimeClass n x ∧ PrimeClass n y ∧ x + y = c := by
  let r := ZMod.castHom d (ZMod 2)
  have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases₂ (r c) with h | h
  · obtain ⟨x, y, hx, hy, he⟩ := two_units n hn c (fun _ => h)
    exact ⟨x, y, Or.inl hx, Or.inl hy, he⟩
  · refine ⟨c - 2, 2, haveOdd _ ?_, Or.inr ⟨2, Nat.prime_two, d, rfl⟩, sub_add_cancel _ _⟩
    change r (c - (2 : ℕ)) = 1
    rw [map_sub, map_natCast, h]
    decide

private theorem twice_le_of_proper_dvd {p n : ℕ} (hn : 0 < n) (h : p ∣ n) (hne : p ≠ n) :
    2 * p ≤ n := by
  obtain ⟨k, rfl⟩ := h
  have hk : 2 ≤ k := by
    by_contra! hk
    interval_cases k <;> simp_all
  simpa only [Nat.mul_comm 2 p] using Nat.mul_le_mul_left p hk

private theorem even_cover_forces_form (n : ℕ) [NeZero n] (hn : 2 ≤ n) (d : 2 ∣ n)
    (haveOdd : ∀ a : ZMod n, ZMod.castHom d (ZMod 2) a = 1 → PrimeClass n a) :
    (∃ k : ℕ, n = 2 ^ k) ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p := by
  classical
  by_cases hpow : ∃ k : ℕ, n = 2 ^ k
  · exact Or.inl hpow
  · right
    have hne : n ≠ 0 := by omega
    have hfind : ∃ p ∈ n.primeFactors, p ≠ 2 := by
      by_contra! h
      have hf : n.primeFactors = {2} := by
        ext q
        simp only [Finset.mem_singleton]
        exact ⟨h q, fun e => e ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, d, hne⟩⟩
      apply hpow
      refine ⟨n.factorization 2, ?_⟩
      have hfactor := Nat.prod_factorization_pow_eq_self hne
      rwa [Finsupp.prod, Nat.support_factorization, hf, Finset.prod_singleton, eq_comm] at hfactor
    obtain ⟨p, hpM, hp₂⟩ := hfind
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpM
    have hpo : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp₂)
    refine ⟨p, hp, hpo, ?_⟩
    by_contra hbad
    have hpn : p ≠ n := fun e => hp₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (e ▸ d)).symm
    have hp_lt : 2 * p < n := lt_of_le_of_ne (twice_le_of_proper_dvd (by omega) hpd hpn) (Ne.symm hbad)
    have hpa : (n - p) % 2 = 1 := by
      obtain ⟨u, hu⟩ := even_iff_two_dvd.mpr d
      obtain ⟨v, hv⟩ := hpo
      omega
    have hred : ZMod.castHom d (ZMod 2) ((n-p : ℕ) : ZMod n) = 1 := by
      rw [map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      exact hpa
    rcases haveOdd _ hred with hu | ⟨q, hq, hqd, he⟩
    · have hc := (ZMod.isUnit_iff_coprime (n-p) n).mp hu
      have hdg := Nat.dvd_gcd (Nat.dvd_sub hpd (dvd_refl p)) hpd
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ hdg)
    · have hqn : q ≠ n := fun e => by
        have h : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (e ▸ d)
        omega
      have hq_le := twice_le_of_proper_dvd (by omega) hqd hqn
      have heq := (ZMod.natCast_eq_natCast_iff' q (n-p) n).mp he
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega

private theorem odd_class_of_pow_two (k : ℕ) (hn : 2 ≤ 2 ^ k) (d : 2 ∣ 2 ^ k)
    (a : ZMod (2 ^ k)) (ha : ZMod.castHom d (ZMod 2) a = 1) : PrimeClass (2 ^ k) a := by
  let _ : NeZero (2 ^ k) := ⟨by omega⟩
  have hk : 0 < k := by
    by_contra! hh
    have : k = 0 := by omega
    simp [this] at hn
  left
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hk]
  intro hd
  have hc := congrArg (ZMod.castHom d (ZMod 2)) (ZMod.natCast_zmod_val a)
  rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd, ha] at hc
  exact zero_ne_one hc

private theorem odd_class_of_twice_odd_prime (p : ℕ) (hp : p.Prime) (d : 2 ∣ 2*p)
    (a : ZMod (2*p)) (ha : ZMod.castHom d (ZMod 2) a = 1) : PrimeClass (2*p) a := by
  let _ : NeZero (2*p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  have ha₂ : ¬ 2 ∣ a.val := by
    intro hd
    have hc := congrArg (ZMod.castHom d (ZMod 2)) (ZMod.natCast_zmod_val a)
    rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd, ha] at hc
    exact zero_ne_one hc
  by_cases h : p ∣ a.val
  · have hv := ZMod.val_lt a
    obtain ⟨k, hk⟩ := h
    have hkp : k < 2 := by
      have hh : k * p < 2 * p := by rwa [Nat.mul_comm, ← hk]
      exact Nat.lt_of_mul_lt_mul_right hh
    have he : k = 1 := by
      by_contra! hk₁
      have hzero : k = 0 := by omega
      exact ha₂ (by simp [hk, hzero])
    refine Or.inr ⟨p, hp, dvd_mul_left p 2, ?_⟩
    simpa only [hk, he, mul_one] using ZMod.natCast_zmod_val a
  · left
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr ha₂).symm, (hp.coprime_iff_not_dvd.mpr h).symm⟩

theorem Conjectures.Goldbach.R32QnClassification : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      (∀ c : ZMod n, ∃ x y : ZMod n, Q n x ∧ Q n y ∧ x + y = c) ↔
      (Odd n ∨ ∃ k : ℕ, n = 2 ^ k ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p)) := by
  dsimp only
  intro n _
  change (2 ≤ n → ∀ c : ZMod n, ∃ x y : ZMod n, PrimeClass n x ∧ PrimeClass n y ∧ x + y = c) ↔ _
  by_cases hn : 2 ≤ n
  · constructor
    · intro h
      by_cases d : 2 ∣ n
      · have hform := even_cover_forces_form n hn d (odd_classes_of_two_cover d (h hn))
        rcases hform with ⟨k, hk⟩ | ⟨p, hp, ho, he⟩
        · exact Or.inr ⟨k, Or.inl hk⟩
        · exact Or.inr ⟨0, Or.inr ⟨p, hp, ho, he⟩⟩
      · exact Or.inl (Nat.not_even_iff_odd.mp (fun h => d (even_iff_two_dvd.mp h)))
    · rintro (hOdd | ⟨k, hEq | ⟨p, hp, _, he⟩⟩) _ c
      · obtain ⟨x, y, hx, hy, hxy⟩ := two_units n hn c (fun d =>
          (Nat.not_even_iff_odd.mpr hOdd (even_iff_two_dvd.mpr d)).elim)
        exact ⟨x, y, Or.inl hx, Or.inl hy, hxy⟩
      · subst n
        have hk : k ≠ 0 := by rintro rfl; norm_num at hn
        have d := dvd_pow_self 2 hk
        exact two_cover_of_odd_classes hn d (odd_class_of_pow_two k hn d) c
      · subst n
        have d := dvd_mul_right 2 p
        exact two_cover_of_odd_classes hn d (odd_class_of_twice_odd_prime p hp d) c
  · have hne := NeZero.ne n
    have he : n = 1 := by omega
    exact ⟨fun _ => Or.inl (he.symm ▸ odd_one), fun _ h => (hn h).elim⟩
