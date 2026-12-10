import Mathlib

private theorem bozek_component {W : Finset ℕ} {R : ℕ → ℕ → Prop}
    (hne : W.Nonempty) (hclosed : ∀ b ∈ W, ∀ a, R a b → a ∈ W)
    (hpred : ∀ b ∈ W, ∃ a ∈ W, a ≠ b ∧ R a b) :
    ∃ C : Finset ℕ, C ⊆ W ∧ 2 ≤ C.card ∧
      (∀ p ∈ C, ∀ q ∈ C,
        Relation.ReflTransGen (fun a b : ℕ => a ∈ C ∧ b ∈ C ∧ R a b) p q) ∧
      (∀ p ∈ C, ∀ q : ℕ, q ∉ C → ¬R q p) := by
  classical
  let ancestors (v : ℕ) := W.filter (fun u => Relation.ReflTransGen R u v)
  obtain ⟨z, hz, hmin⟩ := W.exists_min_image (fun v => (ancestors v).card) hne
  let C := ancestors z
  have memC {p : ℕ} : p ∈ C ↔ p ∈ W ∧ Relation.ReflTransGen R p z :=
    Finset.mem_filter
  have hzC : z ∈ C := memC.mpr ⟨hz, .refl⟩
  have closedC (b : ℕ) (hb : b ∈ C) (a : ℕ) (hab : R a b) : a ∈ C :=
    memC.mpr ⟨hclosed b (memC.mp hb).1 a hab, (memC.mp hb).2.head hab⟩
  have same (q : ℕ) (hq : q ∈ C) : ancestors q = C := by
    apply Finset.eq_of_subset_of_card_le _ (hmin q (memC.mp hq).1)
    intro p hp
    obtain ⟨hpW, hpq⟩ := Finset.mem_filter.mp hp
    exact memC.mpr ⟨hpW, hpq.trans (memC.mp hq).2⟩
  have restrict {a b : ℕ} (path : Relation.ReflTransGen R a b) :
      b ∈ C → Relation.ReflTransGen (fun u v : ℕ => u ∈ C ∧ v ∈ C ∧ R u v) a b := by
    induction path with
    | refl => exact fun _ => .refl
    | @tail u v _ edge ih =>
      intro hv
      have hu := closedC v hv u edge
      exact (ih hu).tail ⟨hu, hv, edge⟩
  refine ⟨C, fun _ hp => (memC.mp hp).1, ?_, ?_, ?_⟩
  · obtain ⟨a, _, haz, har⟩ := hpred z hz
    exact Finset.one_lt_card.mpr ⟨a, closedC z hzC a har, z, hzC, haz⟩
  · intro p hp q hq
    have hpq : p ∈ ancestors q := (same q hq).symm ▸ hp
    exact restrict (Finset.mem_filter.mp hpq).2 hq
  · exact fun p hp q hq edge => hq (closedC p hp q edge)

private def bozekV (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (n - 2)).filter Nat.Prime

private def bozekW (n : ℕ) : Finset ℕ :=
  (bozekV n).filter (fun p => ¬p ∣ n)

private def bozekR (n a b : ℕ) : Prop :=
  a ∈ bozekV n ∧ b ∈ bozekV n ∧ a ∣ (n - b)

private theorem bozek_closed (n : ℕ) :
    ∀ b ∈ bozekW n, ∀ a, bozekR n a b → a ∈ bozekW n := by
  intro b hb a harc
  obtain ⟨hbV, hbn⟩ := Finset.mem_filter.mp hb
  obtain ⟨haV, _, hd⟩ := harc
  have hb_le : b ≤ n :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hbV).1).2.trans (Nat.sub_le n 2)
  refine Finset.mem_filter.mpr ⟨haV, ?_⟩
  intro han
  have hab : a ∣ b := (Nat.dvd_sub_iff_right hb_le han).mp hd
  have heq : a = b := (Nat.prime_dvd_prime_iff_eq
    (Finset.mem_filter.mp haV).2 (Finset.mem_filter.mp hbV).2).mp hab
  exact hbn (heq ▸ han)

private theorem bozek_predecessor (n : ℕ) :
    ∀ b ∈ bozekW n, ∃ a ∈ bozekW n, a ≠ b ∧ bozekR n a b := by
  intro b hb
  obtain ⟨hbV, hbn⟩ := Finset.mem_filter.mp hb
  obtain ⟨hblo, hbhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hbV).1
  have hdiff : 2 ≤ n - b := by omega
  let a := (n - b).minFac
  have hprime : a.Prime := Nat.minFac_prime (by omega)
  have hd : a ∣ n - b := Nat.minFac_dvd _
  have hamax : a ≤ n - b := Nat.minFac_le (by omega)
  have haV : a ∈ bozekV n :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, by omega⟩, hprime⟩
  have harc : bozekR n a b := ⟨haV, hbV, hd⟩
  refine ⟨a, bozek_closed n b hb a harc, ?_, harc⟩
  intro heq
  have hbb : b ∣ n - b := heq ▸ hd
  exact hbn ((Nat.dvd_sub_iff_left (by omega : b ≤ n) (dvd_refl b)).mp hbb)

private theorem bozek_seed (n : ℕ) (he : Even n) (hn : 4 ≤ n)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ p ∧ p ≤ n - 2 ∧ ¬p ∣ n := by
  obtain ⟨m, hm⟩ := he
  have hn' : n = 2 * m := by omega
  have hm4 : 4 ≤ m := by
    by_contra h
    rcases (show m = 2 ∨ m = 3 by omega) with h2 | h3
    · exact hno ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
    · exact hno ⟨3, 3, Nat.prime_three, Nat.prime_three, by omega⟩
  -- A small odd number coprime to m is also coprime to n = 2m.
  obtain ⟨k, hk, hkn, hcop⟩ :
      ∃ k : ℕ, 1 < k ∧ k ≤ n - 2 ∧ k.Coprime n := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ho : Odd (m + 1) := ⟨t, by omega⟩
      have hc : (m + 1).Coprime m := Nat.coprime_self_add_left.mpr (by simp)
      exact ⟨m + 1, by omega, by omega, hn' ▸ ho.coprime_two_right.mul_right hc⟩
    · have ho : Odd (m + 2) := ⟨t + 1, by omega⟩
      have hc : (m + 2).Coprime m :=
        Nat.coprime_self_add_left.mpr (Nat.coprime_two_left.mpr ⟨t, ht⟩)
      exact ⟨m + 2, by omega, by omega, hn' ▸ ho.coprime_two_right.mul_right hc⟩
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (n := k) (by omega)
  refine ⟨p, hp, hp.two_le, (Nat.le_of_dvd (by omega) hpk).trans hkn, ?_⟩
  intro hpn
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpk hpn)

theorem Conjectures.Goldbach.R32GBozekEac : (by
    classical
    have V : ℕ → Finset ℕ := fun n => (Finset.Icc 2 (n - 2)).filter (fun p : ℕ => p.Prime)
    have Arc : ℕ → ℕ → ℕ → Prop := fun n p q => p ∈ V n ∧ q ∈ V n ∧ p ∣ (n - q)
    exact ∀ n : ℕ, Even n → 4 ≤ n →
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
      ∃ C : Finset ℕ, C ⊆ V n ∧ 2 ≤ C.card ∧
        (∀ p ∈ C, ∀ q ∈ C,
          Relation.ReflTransGen (fun a b : ℕ => a ∈ C ∧ b ∈ C ∧ Arc n a b) p q) ∧
        (∀ p ∈ C, ∀ q : ℕ, q ∉ C → ¬ Arc n q p)) := by
  intro V Arc n he hn hno
  obtain ⟨p, hp, hlo, hhi, hnd⟩ := bozek_seed n he hn hno
  have hpV : p ∈ bozekV n :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hp⟩
  have hW : (bozekW n).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hpV, hnd⟩⟩
  obtain ⟨C, hCW, hc, hconn, hclosed⟩ :=
    bozek_component (R := bozekR n) hW (bozek_closed n) (bozek_predecessor n)
  have hCV : C ⊆ bozekV n := fun _ ha => (Finset.mem_filter.mp (hCW ha)).1
  exact ⟨C, hCV, hc, hconn, hclosed⟩
