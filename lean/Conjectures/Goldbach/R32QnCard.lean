import Mathlib

theorem Conjectures.Goldbach.R32QnCard : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      (Finset.univ.filter (Q n)).card = Nat.totient n + n.primeFactors.card) := by
  dsimp only
  classical
  intro n _ hn
  have hset : (Finset.univ.filter (fun x : ZMod n =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x)) =
      Finset.univ.filter (fun x : ZMod n => IsUnit x) ∪
        n.primeFactors.image (fun p : ℕ => (p : ZMod n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Nat.mem_primeFactors]
    constructor
    · rintro (h | ⟨p, hp, hpn, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, ⟨hp, hpn, by omega⟩, rfl⟩
    · rintro (h | ⟨p, ⟨hp, hpn, _⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, hpn, rfl⟩
  have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod n => IsUnit x))
      (n.primeFactors.image (fun p : ℕ => (p : ZMod n))) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Nat.mem_primeFactors] at hx2
    obtain ⟨p, ⟨hp, hpn, _⟩, rfl⟩ := hx2
    rw [ZMod.isUnit_iff_coprime] at hx
    have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hpn
    rw [hx] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hunits : (Finset.univ.filter (fun x : ZMod n => IsUnit x)).card = Nat.totient n := by
    rw [Nat.totient]
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, ?_⟩
      have := (ZMod.isUnit_iff_coprime x.val n).mp (by rwa [ZMod.natCast_zmod_val])
      exact this.symm
    · intro a _ b _ h
      exact ZMod.val_injective n h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b : ZMod n), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ZMod.isUnit_iff_coprime b n).mpr hb.2.symm
      · exact ZMod.val_cast_of_lt hb.1
  have himg : (n.primeFactors.image (fun p : ℕ => (p : ZMod n))).card = n.primeFactors.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq h
    simp only [Finset.mem_coe, Nat.mem_primeFactors] at hp hq
    have hpl : p ≤ n := Nat.le_of_dvd (by omega) hp.2.1
    have hql : q ≤ n := Nat.le_of_dvd (by omega) hq.2.1
    have h' := (ZMod.natCast_eq_natCast_iff' p q n).mp h
    rcases hpl.lt_or_eq with hpl | hpl <;> rcases hql.lt_or_eq with hql | hql
    · rwa [Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hql] at h'
    · subst hql; rw [Nat.mod_self, Nat.mod_eq_of_lt hpl] at h'
      exact absurd h' hp.1.ne_zero
    · subst hpl; rw [Nat.mod_self, Nat.mod_eq_of_lt hql] at h'
      exact absurd h'.symm hq.1.ne_zero
    · omega
  rw [← hunits, ← himg, ← Finset.card_union_of_disjoint hdisj, ← hset]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

