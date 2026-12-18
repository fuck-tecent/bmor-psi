import Mathlib

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

/- The function tauK k u counts ordered k-tuples of positive integers with product u.
The recursion also treats k = 0, which occurs after one factor is removed. -/
noncomputable def tauK (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun n => if n = 1 then 1 else 0)
    (fun _ prev n => ∑ d ∈ n.divisors, prev (n / d))
    k

set_option maxHeartbeats 4000000 in
lemma tauK_zero (n : ℕ) : tauK 0 n = if n = 1 then 1 else 0 := rfl

set_option maxHeartbeats 4000000 in
lemma tauK_succ (k n : ℕ) :
    tauK (k + 1) n = ∑ d ∈ n.divisors, tauK k (n / d) := rfl

set_option maxHeartbeats 4000000 in
lemma tauK_apply_zero (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK_zero]
  | succ k => simp [tauK_succ]

set_option maxHeartbeats 4000000 in
lemma tauK_apply_one (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK_zero]
  | succ k ih => simp [tauK_succ, ih]

set_option maxHeartbeats 4000000 in
lemma tauK_one (n : ℕ) : tauK 1 n = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · subst hn; simp [tauK_apply_zero]
  · rw [tauK_succ]
    simp only [hn, ↓reduceIte]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
    rw [Finset.sum_eq_single n]
    · simp [tauK_zero, Nat.div_self (Nat.pos_of_ne_zero hn)]
    · intro d hd hne
      rw [tauK_zero]
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdiv_ne : n / d ≠ 1 := by
        intro h1
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro hnot; exact absurd hmem hnot

set_option maxHeartbeats 4000000 in
lemma tauK_two (n : ℕ) : tauK 2 n = n.divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp [tauK_apply_zero]
  · rw [tauK_succ]
    have hcongr : ∀ d ∈ n.divisors, tauK 1 (n / d) = 1 := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (Nat.pos_of_mem_divisors hd)
      simp [tauK_one, Nat.ne_of_gt hpos]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]

set_option maxHeartbeats 4000000 in
lemma tauK_prime (k p : ℕ) (hp : p.Prime) : tauK k p = k := by
  induction k with
  | zero =>
    rw [tauK_zero]
    have : p ≠ 1 := hp.ne_one
    simp [this]
  | succ k ih =>
    rw [tauK_succ, Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
    rw [Nat.div_self hp.pos, Nat.div_one, tauK_apply_one, ih]

set_option maxHeartbeats 4000000 in
lemma divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hdvd, _⟩
    obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact ⟨(d₁, d₂), ⟨⟨hd1, ha⟩, ⟨hd2, hb⟩⟩, rfl⟩
  · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha hb⟩

set_option maxHeartbeats 4000000 in
lemma injOn_mul_divisors_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(a.divisors ×ˢ b.divisors) := by
  intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx1, hy1⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx2, hy2⟩
  have hcop1 : Nat.Coprime x₁ y₂ :=
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1)).coprime_dvd_right (Nat.dvd_of_mem_divisors hy2)
  have hcop2 : Nat.Coprime x₂ y₁ :=
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx2)).coprime_dvd_right (Nat.dvd_of_mem_divisors hy1)
  have hx : x₁ = x₂ := Nat.dvd_antisymm
    (hcop1.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩)
    (hcop2.dvd_of_dvd_mul_right ⟨y₂, heq⟩)
  subst hx
  have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx1) heq
  subst hy; rfl

set_option maxHeartbeats 4000000 in
lemma tauK_mul_of_coprime (k : ℕ) :
    ∀ {a b : ℕ}, Nat.Coprime a b → tauK k (a * b) = tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b _
    simp only [tauK_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, hb, hab]
  | succ k ih =>
    intro a b hcop
    rw [tauK_succ, tauK_succ, tauK_succ]
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    rw [divisors_mul_of_coprime ha hb, Finset.sum_image (injOn_mul_divisors_of_coprime hcop),
      Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd2 => ?_
    have h1 := Nat.dvd_of_mem_divisors hd1
    have h2 := Nat.dvd_of_mem_divisors hd2
    have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      have hq1 := Nat.mul_div_cancel' h1
      have hq2 := Nat.mul_div_cancel' h2
      have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2)
      apply Nat.div_eq_of_eq_mul_right hpos
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [hq1, hq2]
        _ = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by ring
    have hcop_q : Nat.Coprime (a / d₁) (b / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    rw [hdiv_eq, ih hcop_q]

set_option maxHeartbeats 4000000 in
lemma tauK_prod_distinct_primes (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    tauK k (∏ p ∈ s, p) = k ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [tauK_apply_one]
  | @insert p t hp ih =>
    have hpP : p.Prime := hs p (Finset.mem_insert_self p t)
    have htP : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpP (htP q hq)).mpr (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp, tauK_mul_of_coprime k hcop, tauK_prime k p hpP, ih htP,
      Finset.card_insert_of_notMem hp, pow_succ']

set_option maxHeartbeats 4000000 in
lemma sum_divisors_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ d ∈ n.divisors, f d (n / d) = ∑ d ∈ n.divisors, f (n / d) d := by
  by_cases hn : n = 0
  · subst hn; simp
  · refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
    · intro d₁ hd1 d₂ hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
      have hpos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.dvd_of_mem_divisors hd1)) (Nat.pos_of_mem_divisors hd1)
      have hmul : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [h1, heq, h2]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    · intro d hd
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn]

set_option maxHeartbeats 4000000 in
lemma dirichlet_conv_assoc {R : Type*} [CommSemiring R] (f g h : ℕ → R) (n : ℕ) :
    (∑ d ∈ n.divisors, (∑ a ∈ d.divisors, f a * g (d / a)) * h (n / d)) =
      ∑ a ∈ n.divisors, f a * (∑ b ∈ (n / a).divisors, g b * h ((n / a) / b)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, a⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, ha⟩
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have had : a ∣ d := Nat.dvd_of_mem_divisors ha
      have han : a ∣ n := dvd_trans had hdn
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨han, hn⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
      · obtain ⟨c, hc⟩ := hdn
        obtain ⟨b, hb⟩ := had
        refine ⟨c, ?_⟩
        have hda : d / a = b := by rw [hb, Nat.mul_div_cancel_left b ha_pos]
        have hna : n / a = b * c := by
          rw [hc, hb, mul_assoc, Nat.mul_div_cancel_left (b * c) ha_pos]
        rw [hda, hna]
      · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn_pos han) ha_pos)
    · intro ⟨d₁, a₁⟩ hp1 ⟨d₂, a₂⟩ hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨_, ha1⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨_, ha2⟩
      have ha_eq : a₁ = a₂ := congrArg Sigma.fst heq
      subst ha_eq
      have hdiv_eq : d₁ / a₁ = d₂ / a₁ := by
        simpa using congrArg Sigma.snd heq
      have hd_eq : d₁ = d₂ := by
        calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha1)).symm
          _ = a₁ * (d₂ / a₁) := by rw [hdiv_eq]
          _ = d₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha2)
      subst hd_eq; rfl
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
      have han : a ∣ n := Nat.dvd_of_mem_divisors ha
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      have hbna : b ∣ n / a := Nat.dvd_of_mem_divisors hb
      have habn : a * b ∣ n := by
        obtain ⟨c, hc⟩ := hbna
        exact ⟨c, by rw [← Nat.mul_div_cancel' han, hc, mul_assoc]⟩
      have hab0 : a * b ≠ 0 := mul_ne_zero (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt (Nat.pos_of_mem_divisors hb))
      refine ⟨⟨a * b, a⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨habn, hn⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right a b, hab0⟩⟩, ?_⟩
      ext
      · rfl
      · dsimp only
        rw [Nat.mul_div_cancel_left b ha_pos]
    · intro ⟨d, a⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, ha⟩
      have had : a ∣ d := Nat.dvd_of_mem_divisors ha
      have hdiv2 : (n / a) / (d / a) = n / d := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' had]
      rw [hdiv2, mul_assoc]

/- Concatenation of factorizations gives a convolution identity. It yields the
divisor moment estimates used when applying Cauchy–Schwarz to the window weights. -/
set_option maxHeartbeats 4000000 in
lemma tauK_add (a b n : ℕ) :
    ∑ d ∈ n.divisors, tauK a d * tauK b (n / d) = tauK (a + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    · rw [zero_add]
      have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn
      rw [Finset.sum_eq_single 1]
      · simp [tauK_zero]
      · intro d _ hne; simp [tauK_zero, hne]
      · intro hnot; exact absurd hmem hnot
  | succ a ih =>
    rw [Nat.succ_add, tauK_succ]
    have hstep : ∀ d ∈ n.divisors, tauK (a + 1) d = ∑ x ∈ d.divisors, (1 : ℕ) * tauK a (d / x) := by
      intro d _; rw [tauK_succ]; simp
    calc
      ∑ d ∈ n.divisors, tauK (a + 1) d * tauK b (n / d)
          = ∑ d ∈ n.divisors, (∑ x ∈ d.divisors, (1 : ℕ) * tauK a (d / x)) * tauK b (n / d) :=
            Finset.sum_congr rfl fun d hd => by rw [hstep d hd]
      _ = ∑ x ∈ n.divisors, (1 : ℕ) * ∑ y ∈ (n / x).divisors, tauK a y * tauK b ((n / x) / y) :=
            dirichlet_conv_assoc (fun _ => (1 : ℕ)) (tauK a) (tauK b) n
      _ = ∑ x ∈ n.divisors, tauK (a + b) (n / x) := by
            refine Finset.sum_congr rfl fun x _ => by rw [one_mul, ih (n / x)]

set_option maxHeartbeats 4000000 in
lemma tauK_mul_le (k : ℕ) : ∀ a b : ℕ, tauK k (a * b) ≤ tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b
    simp only [tauK_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [hab]
  | succ k ih =>
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [tauK_apply_zero]
    by_cases hb : b = 0
    · subst hb; simp [tauK_apply_zero]
    rw [tauK_succ, tauK_succ, tauK_succ]
    have hmap : ∀ d ∈ (a * b).divisors,
        ∃ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 = d := by
      intro d hd
      obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
      exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, ha⟩,
        Nat.mem_divisors.mpr ⟨hd2, hb⟩⟩, rfl⟩
    have hstep1 : ∑ d ∈ (a * b).divisors, tauK k (a * b / d) ≤
        ∑ p ∈ a.divisors ×ˢ b.divisors, tauK k (a * b / (p.1 * p.2)) := by
      classical
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := a.divisors ×ˢ b.divisors)
        (t := (a * b).divisors)
        (g := fun p : ℕ × ℕ => p.1 * p.2)
        (f := fun p : ℕ × ℕ => tauK k (a * b / (p.1 * p.2)))
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
            (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha hb⟩)
      rw [← hfib]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨p₀, hp₀, hpeq⟩ := hmap d hd
      have hmem : p₀ ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d) :=
        Finset.mem_filter.mpr ⟨hp₀, hpeq⟩
      calc
        tauK k (a * b / d) = tauK k (a * b / (p₀.1 * p₀.2)) := by rw [hpeq]
        _ ≤ ∑ p ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d),
              tauK k (a * b / (p.1 * p.2)) :=
            Finset.single_le_sum (f := fun p : ℕ × ℕ => tauK k (a * b / (p.1 * p.2)))
              (fun _ _ => Nat.zero_le _) hmem
    refine hstep1.trans ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun d₁ hd1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₂ hd2 => ?_
    have h1 := Nat.dvd_of_mem_divisors hd1
    have h2 := Nat.dvd_of_mem_divisors hd2
    have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2)
    have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      apply Nat.div_eq_of_eq_mul_right hpos
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by
            rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
        _ = d₁ * d₂ * ((a / d₁) * (b / d₂)) := by ring
    rw [hdiv_eq]
    exact ih (a / d₁) (b / d₂)

set_option maxHeartbeats 4000000 in
lemma tauK_mul_tauK_le (a b n : ℕ) : tauK a n * tauK b n ≤ tauK (a * b) n := by
  induction a generalizing n with
  | zero =>
    rw [zero_mul, tauK_zero]
    by_cases hn : n = 1
    · subst hn; simp [tauK_apply_one]
    · simp [hn]
  | succ a ih =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    rw [tauK_succ, Finset.sum_mul]
    have hstep : ∑ d ∈ n.divisors, tauK a (n / d) * tauK b n ≤
        ∑ d ∈ n.divisors, tauK b d * tauK (a * b) (n / d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hmul : tauK b n ≤ tauK b d * tauK b (n / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        exact tauK_mul_le b d (n / d)
      calc
        tauK a (n / d) * tauK b n
            ≤ tauK a (n / d) * (tauK b d * tauK b (n / d)) := Nat.mul_le_mul_left _ hmul
        _ = tauK b d * (tauK a (n / d) * tauK b (n / d)) := by ring
        _ ≤ tauK b d * tauK (a * b) (n / d) := Nat.mul_le_mul_left _ (ih (n / d))
    refine hstep.trans_eq ?_
    rw [tauK_add b (a * b) n]
    congr 1
    ring

set_option maxHeartbeats 4000000 in
lemma tauK_pow_le (k m n : ℕ) (hn : 1 ≤ n) : tauK k n ^ m ≤ tauK (k ^ m) n := by
  induction m with
  | zero =>
    have hn0 : n ≠ 0 := by omega
    simp [tauK_one, hn0]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (tauK_mul_tauK_le k (k ^ m) n)

set_option maxHeartbeats 4000000 in
lemma harmonic_le_log_add_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max N 1 : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hinv : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        rw [inv_div, hinv] at hlog
        exact hlog
      have hmax1 : max ((k + 1 : ℕ) : ℝ) 1 = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hmax2 : max ((k + 1 + 1 : ℕ) : ℝ) 1 = ((k + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

set_option maxHeartbeats 4000000 in
lemma sum_tauK_le (k N : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 N, (tauK k n : ℝ) ≤ (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    have h1 : ∀ n ∈ Finset.Icc 1 N, (tauK 1 n : ℝ) = 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [tauK_one, hn0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hstep : ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d), (tauK m q : ℝ) := by
      have h1 : ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) =
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK m (n / d) : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => by rw [tauK_succ, Nat.cast_sum]
      rw [h1, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨n, d⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hn1 hdn).trans hnN⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos, Nat.div_le_div_right hnN⟩⟩
      · intro ⟨n₁, d₁⟩ hp1 ⟨n₂, d₂⟩ hp2 heq
        have hd1 := (Finset.mem_sigma.mp hp1).2
        have hd2 := (Finset.mem_sigma.mp hp2).2
        have hde : d₁ = d₂ := congrArg Sigma.fst heq
        subst hde
        have hqe : n₁ / d₁ = n₂ / d₁ := by simpa using congrArg Sigma.snd heq
        have hne : n₁ = n₂ := by
          calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)).symm
            _ = d₁ * (n₂ / d₁) := by rw [hqe]
            _ = n₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
        subst hne; rfl
      · intro ⟨d, q⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hd, hq⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqN : q ≤ N / d := (Finset.mem_Icc.mp hq).2
        have hdqN : d * q ≤ N := by
          calc d * q ≤ d * (N / d) := Nat.mul_le_mul_left d hqN
            _ ≤ N := Nat.mul_div_le N d
        refine ⟨⟨d * q, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1, hdqN⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_of_gt (Nat.mul_pos hd1 hq1)⟩⟩, ?_⟩
        ext
        · rfl
        · dsimp only; rw [Nat.mul_div_cancel_left q hd1]
      · intro _ _; rfl
    rw [hstep]
    have hlog_nn : 0 ≤ Real.log (max N 1 : ℝ) + 1 := by
      have : (1 : ℝ) ≤ max (N : ℝ) 1 := le_max_right _ _
      linarith [Real.log_nonneg this]
    calc
      ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d), (tauK m q : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * (Real.log (max (N / d : ℕ) 1 : ℝ) + 1) ^ (m - 1) :=
            Finset.sum_le_sum fun d _ => ih (N / d)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
            have hmax : (max (N / d : ℕ) 1 : ℝ) ≤ (max N 1 : ℝ) := by
              have h1 : (N / d : ℕ) ≤ N := Nat.div_le_self N d
              exact max_le_max_right 1 (by exact_mod_cast h1)
            have hlog_le : Real.log (max (N / d : ℕ) 1 : ℝ) + 1 ≤ Real.log (max N 1 : ℝ) + 1 := by
              have h1 : (0 : ℝ) < (max (N / d : ℕ) 1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              linarith [Real.log_le_log h1 hmax]
            have hnn_d : 0 ≤ Real.log (max (N / d : ℕ) 1 : ℝ) + 1 := by
              have : (1 : ℝ) ≤ (max (N / d : ℕ) 1 : ℝ) := le_max_right _ _
              linarith [Real.log_nonneg this]
            exact mul_le_mul hdiv (pow_le_pow_left₀ hnn_d hlog_le (m - 1)) (by positivity) (by positivity)
      _ = (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ (m - 1) * (Real.log (max N 1 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_le_log_add_one N) (by positivity)
      _ = (N : ℝ) * (Real.log (max N 1 : ℝ) + 1) ^ m := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

set_option maxHeartbeats 4000000 in
lemma prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

set_option maxHeartbeats 4000000 in
lemma divisors_card_div_rpow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P₀, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hfac, prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    rw [hcard_prod, hn_prod, Finset.prod_div_distrib]
  have hfactor_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < P₀ then B else 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set e := n.factorization p
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ δ) ^ e := by positivity
    split_ifs with hlt
    · have hbase : 1 + c ≤ (p : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
        linarith
      have hbern : 1 + (e : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ e := by
        have h1 : 1 + (e : ℝ) * c ≤ (1 + c) ^ e := one_add_mul_le_pow (by linarith) e
        exact h1.trans (pow_le_pow_left₀ (by linarith) hbase e)
      rw [div_le_iff₀ hpow_pos]
      have hB_ge_inv : 1 / c ≤ B := le_max_right _ _
      have hBc : 1 ≤ B * c := by
        have := mul_le_mul_of_nonneg_right hB_ge_inv hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      calc
        (e : ℝ) + 1 ≤ B * 1 + (e : ℝ) * (B * c) := by nlinarith
        _ = B * (1 + (e : ℝ) * c) := by ring
        _ ≤ B * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hbase2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rw [div_le_one hpow_pos]
      have he2 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        linarith
      exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase2 e)
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤ B ^ P₀ := by
    rw [hratio]
    calc
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B else 1) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P₀), B := by
            rw [← Finset.prod_filter]
      _ = B ^ (n.primeFactors.filter (fun p => p < P₀)).card := by
            rw [Finset.prod_const]
      _ ≤ B ^ P₀ := by
            refine pow_le_pow_right₀ hB1 ?_
            have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) δ)] at hprod_le

set_option maxHeartbeats 4000000 in
lemma tauK_le_divisors_pow (k n : ℕ) : tauK k n ≤ n.divisors.card ^ k := by
  induction k generalizing n with
  | zero =>
    rw [tauK_zero, pow_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [tauK_apply_zero]
    rw [tauK_succ, pow_succ']
    calc
      ∑ d ∈ n.divisors, tauK k (n / d)
          ≤ ∑ d ∈ n.divisors, (n / d).divisors.card ^ k := Finset.sum_le_sum fun d _ => ih (n / d)
      _ ≤ ∑ _d ∈ n.divisors, n.divisors.card ^ k := by
            refine Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left ?_ k
            refine Finset.card_le_card fun x hx => Nat.mem_divisors.mpr ⟨?_, hn⟩
            exact dvd_trans (Nat.dvd_of_mem_divisors hx) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = n.divisors.card * n.divisors.card ^ k := by rw [Finset.sum_const, smul_eq_mul]

set_option maxHeartbeats 4000000 in
lemma tauK_div_rpow_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (tauK k n : ℝ) ≤ M * (n : ℝ) ^ δ := by
  cases k with
  | zero =>
    refine ⟨1, le_refl 1, fun n hn => ?_⟩
    rw [tauK_zero, one_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
    split_ifs <;> simp <;> linarith
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨M₀, hM₀, hbd⟩ := divisors_card_div_rpow_le (δ / ((k + 1 : ℕ) : ℝ)) (div_pos hδ hk_pos)
    refine ⟨M₀ ^ (k + 1), one_le_pow₀ hM₀, fun n hn => ?_⟩
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      (tauK (k + 1) n : ℝ) ≤ ((n.divisors.card : ℝ)) ^ (k + 1) := by
            exact_mod_cast tauK_le_divisors_pow (k + 1) n
      _ ≤ (M₀ * (n : ℝ) ^ (δ / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hbd n hn) (k + 1)
      _ = M₀ ^ (k + 1) * ((n : ℝ) ^ (δ / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := mul_pow _ _ _
      _ = M₀ ^ (k + 1) * (n : ℝ) ^ δ := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_nn,
              div_mul_cancel₀ δ hk_pos.ne']

noncomputable def factorizationSet (k r : ℕ) : Finset (Fin k → Fin (r + 1)) :=
  Finset.univ.filter fun m => (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r

set_option maxHeartbeats 4000000 in
lemma tauK_eq_card_factorizationSet (k r : ℕ) :
    tauK k r = (factorizationSet k r).card := by
  induction k generalizing r with
  | zero =>
    rw [tauK_zero, factorizationSet]
    by_cases hr : r = 1
    · subst hr
      have h1 : (Finset.univ.filter fun m : Fin 0 → Fin 2 =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = 1) = Finset.univ := by
        ext m; simp
      rw [h1]; simp
    · have h1 : (Finset.univ.filter fun m : Fin 0 → Fin (r + 1) =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro _; rw [Finset.univ_eq_empty, Finset.prod_empty]; exact Ne.symm hr
      rw [h1]; simp [hr]
  | succ k ih =>
    by_cases hr : r = 0
    · subst hr
      rw [tauK_apply_zero, factorizationSet]
      have hemp : (Finset.univ.filter fun m : Fin (k + 1) → Fin 1 =>
          (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = 0) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hpos, _⟩
        have := hpos 0
        have := (m 0).isLt
        omega
      rw [hemp, Finset.card_empty]
    · rw [tauK_succ]
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have hsum_card : ∑ d ∈ r.divisors, tauK k (r / d) =
          (r.divisors.sigma fun d => factorizationSet k (r / d)).card := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun d _ => ih (r / d)
      rw [hsum_card]
      refine Finset.card_bij
        (fun p hp =>
          let hd := (Finset.mem_sigma.mp hp).1
          Fin.cons ⟨p.1, Nat.lt_succ_of_le (Nat.le_of_dvd hr_pos (Nat.dvd_of_mem_divisors hd))⟩
            (fun i => ⟨(p.2 i : ℕ), Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (p.2 i).isLt).trans (Nat.div_le_self r p.1))⟩))
        ?_ ?_ ?_
      · intro ⟨d, m⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hd, hm⟩
        rcases Finset.mem_filter.mp hm with ⟨_, hpos, hprod⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact Nat.pos_of_mem_divisors hd
          · intro j; exact hpos j
        · rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (congrArg (d * ·) hprod).trans (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
      · intro ⟨d₁, m₁⟩ hp1 ⟨d₂, m₂⟩ hp2 heq
        have hd_eq : d₁ = d₂ := by
          have h0 := congrArg (fun f : Fin (k + 1) → Fin (r + 1) => (f 0 : ℕ)) heq
          simpa using h0
        subst hd_eq
        congr 1
        funext i
        have hi := congrArg (fun f : Fin (k + 1) → Fin (r + 1) => (f i.succ : ℕ)) heq
        exact Fin.ext (by simpa using hi)
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨_, hpos, hprod⟩
        have hprod' : (f 0 : ℕ) * ∏ i : Fin k, (f i.succ : ℕ) = r := by
          simpa [Fin.prod_univ_succ] using hprod
        have hdvd : (f 0 : ℕ) ∣ r := ⟨∏ i : Fin k, (f i.succ : ℕ), hprod'.symm⟩
        have hdiv_eq : r / (f 0 : ℕ) = ∏ i : Fin k, (f i.succ : ℕ) :=
          Nat.div_eq_of_eq_mul_right (hpos 0) hprod'.symm
        have hle_i : ∀ i : Fin k, (f i.succ : ℕ) ≤ r / (f 0 : ℕ) := by
          intro i
          rw [hdiv_eq]
          have hne0 : 0 < ∏ j : Fin k, (f j.succ : ℕ) := Finset.prod_pos fun j _ => hpos j.succ
          exact Nat.le_of_dvd hne0 (Finset.dvd_prod_of_mem (fun j : Fin k => (f j.succ : ℕ)) (Finset.mem_univ i))
        let m : Fin k → Fin (r / (f 0 : ℕ) + 1) := fun i => ⟨(f i.succ : ℕ), Nat.lt_succ_of_le (hle_i i)⟩
        refine ⟨⟨(f 0 : ℕ), m⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hpos i.succ, hdiv_eq.symm⟩⟩, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.ext (by simp)
        · intro j; exact Fin.ext (by simp [m])

set_option maxHeartbeats 4000000 in
lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have h1 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h3 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 h2)
  rwa [Real.log_exp] at h3

set_option maxHeartbeats 4000000 in
lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hbd⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hbd⟩

set_option maxHeartbeats 4000000 in
lemma tauK_le_of_dvd {k d n : ℕ} (hk : 1 ≤ k) (hdn : d ∣ n) (hn : 1 ≤ n) :
    tauK k d ≤ tauK k n := by
  induction k, hk using Nat.le_induction generalizing d n with
  | base =>
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
    rw [tauK_one d, tauK_one n]
    simp [show d ≠ 0 by omega, show n ≠ 0 by omega]
  | succ m hm ih =>
    rw [tauK_succ, tauK_succ]
    calc ∑ e ∈ d.divisors, tauK m (d / e)
        ≤ ∑ e ∈ d.divisors, tauK m (n / e) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hed : e ∣ d := (Nat.mem_divisors.mp he).1
          have hen : e ∣ n := dvd_trans hed hdn
          have hdiv : d / e ∣ n / e := Nat.div_dvd_div hed hdn
          have hne_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hn hen) (Nat.pos_of_dvd_of_pos hen hn)
          exact ih hdiv hne_pos
      _ ≤ ∑ e ∈ n.divisors, tauK m (n / e) :=
          Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd (by omega) hdn)

set_option maxHeartbeats 4000000 in
lemma finset_prod_dvd_of_nat_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (m : ℕ)
    (hpair : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ m :=
      ih (hpair.mono (Finset.subset_insert a s)) fun i hi => hdvd i (Finset.mem_insert_of_mem hi)
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

set_option maxHeartbeats 4000000 in
lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp

set_option maxHeartbeats 4000000 in
lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

set_option maxHeartbeats 4000000 in
lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

set_option maxHeartbeats 4000000 in
lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hstep : Real.log ((k + 1 : ℕ).factorial : ℝ) =
        Real.log (k + 1 : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hlog_diff : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have hdiv : Real.log ((k + 1 : ℝ) / (k : ℝ)) ≤ (k + 1 : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hk_pos.le
      have hsimp : (k : ℝ) * ((k + 1 : ℝ) / (k : ℝ) - 1) = 1 := by
        field_simp [hk_pos.ne']; ring
      linarith
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

set_option maxHeartbeats 4000000 in
lemma primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      by_cases heven : Even (k + 3)
      · have hnotp : ¬ Nat.Prime (k + 3) := by
          intro hp
          obtain ⟨m, hm⟩ := heven
          have h2 : 2 ∣ k + 3 := ⟨m, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have hsub : (Finset.Icc 1 (k + 3)).filter Nat.Prime =
            (Finset.Icc 1 (k + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have heq : p = k + 3 := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (k + 2) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · obtain ⟨m, hm⟩ : ∃ m, k + 3 = 2 * m + 1 := by
          refine ⟨(k + 3) / 2, ?_⟩
          have hmod : (k + 3) % 2 = 1 := by
            by_contra h0; apply heven; exact ⟨(k + 3) / 2, by omega⟩
          omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hm, hsplit, Finset.prod_union hdisj]
        have hlow : (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * m + 1) m := by
          refine Finset.prod_primes_dvd _ ?_ ?_
          · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIoc, hpPrime⟩
            rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
            have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub_eq] at hfac_eq
            have hdvd_num : p ∣ (2 * m + 1).factorial := hpPrime.dvd_factorial.mpr hhi
            rw [← hfac_eq] at hdvd_num
            have hndvd1 : ¬ p ∣ m.factorial := by rw [hpPrime.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by rw [hpPrime.dvd_factorial]; omega
            have h1 := (hpPrime.dvd_mul.mp hdvd_num).resolve_right hndvd2
            exact (hpPrime.dvd_mul.mp h1).resolve_right hndvd1
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hmem1 : m ∈ Finset.range (2 * m + 2) := by simp only [Finset.mem_range]; omega
          have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by simp only [Finset.mem_range]; omega
          have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
              ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc
              Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
                  = ∑ i ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) i := by
                    rw [Finset.sum_pair (by omega : m ≠ m + 1)]
              _ ≤ ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
                    Finset.sum_le_sum_of_subset hsub
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub_eq] at this
          rw [hsym, hsum] at hpair
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ', pow_mul]; norm_num
          omega
        have hhigh : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 4 ^ m :=
          (Nat.le_of_dvd hchoose_pos hdvd).trans hchoose_le
        calc
          (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
              ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhigh
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

set_option maxHeartbeats 4000000 in
lemma theta_le_two_mul (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hlog_prod : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2
  have hle : ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    push_cast; linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ))
        = Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := hlog_prod
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg n)
    _ = 2 * (n : ℝ) := by ring

set_option maxHeartbeats 4000000 in
lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

set_option maxHeartbeats 4000000 in
lemma sum_log_div_sq_tail (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
    exact Finset.mem_Icc.mpr ⟨hpPrime.two_le, (Finset.mem_Icc.mp hIcc).2⟩
  have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hle1 : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2N : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2N
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ m - 1 := by omega
      exact_mod_cast this
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      calc
        _ = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
        _ = 1 := by rw [hcast]; ring
    have hinv_diff : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      have h1 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsq_pos.ne', hsq1_pos.ne', hsum_pos.ne']; linarith
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hprod : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc
          Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
              ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hsum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
      nlinarith [mul_le_mul hprod hsum (by positivity) (by positivity)]
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := log_le_two_sqrt (m : ℝ) hm_pos
    have hden : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) := by
      refine div_le_div₀ (by positivity) hlog (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden hm_pos.le
    have hstep2 : (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) =
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsq_pos.ne']; nlinarith
    have hstep3 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
        8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
    linarith
  have hteles : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc 2 N,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) ≤ 1 := by
    intro N
    by_cases hN : N < 2
    · have hE : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]; norm_num
    · have hsum_eq : ∀ M : ℕ, 1 ≤ M →
          (∑ m ∈ Finset.Icc 2 (M + 1),
            (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have h2 : Finset.Icc 2 2 = {2} := by decide
          rw [h2, Finset.sum_singleton]; norm_num
        | succ r hr ihr =>
          have hIr : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp only [Finset.mem_Icc]; omega
          rw [hIr, Finset.sum_insert hnm, ihr]
          have hsub1 : r + 2 - 1 = r + 1 := by omega
          rw [hsub1]; ring
      have hNeq : N = (N - 1) + 1 := by omega
      rw [hNeq, hsum_eq (N - 1) (by omega)]
      have : (0 : ℝ) ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := hle1
    _ ≤ ∑ m ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := Finset.sum_le_sum hterm
    _ = 8 * ∑ m ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hteles n) (by norm_num)
    _ = 8 := by ring

set_option maxHeartbeats 4000000 in
lemma factorization_factorial_bounds (n p : ℕ) (hp : Nat.Prime p) (hpn : p ≤ n) :
    ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) ∧
    (n.factorial.factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hlt : n < p ^ (n + 1) := by
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hlog_lt : Nat.log p n < n + 1 := Nat.log_lt_of_lt_pow (by have := hp.two_le; omega) hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact multiplicity_factorial hlog_lt
  have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := by simp only [Finset.mem_Ico]; have := hp.two_le; omega
  constructor
  · rw [hleg]
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    rw [pow_one] at hle; exact_mod_cast hle
  · rw [hleg, Nat.cast_sum]
    have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hp.two_le; omega
    have hnm : 1 ∉ Finset.Ico 2 (n + 1) := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnm, pow_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have htail : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hle_sum : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h := (Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ))
        simpa [Nat.cast_pow] using h
      have hgeom : (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i) ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
        have hsub : Finset.Ico 2 (n + 1) ⊆ (Finset.range (n + 1)).image (fun k => k + 2) := by
          intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨h2, hhi⟩
          exact Finset.mem_image.mpr ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i)
              ≤ ∑ i ∈ (Finset.range (n + 1)).image (fun k => k + 2), ((1 : ℝ) / (p : ℝ)) ^ i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ (k + 2) := by
                rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ = ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add, mul_comm]
          _ ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [geom_sum_eq hr_lt.ne]
                have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
                have heq : (((1 : ℝ) / (p : ℝ)) ^ (n + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                    (1 - ((1 : ℝ) / (p : ℝ)) ^ (n + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                  rw [← neg_div_neg_eq]; ring
                rw [heq]
                refine div_le_div_of_nonneg_right ?_ hpos.le
                have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (n + 1) := by positivity
                linarith
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      calc
        (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ))
            ≤ ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := hle_sum
        _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [one_div_pow, mul_one_div]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith

set_option maxHeartbeats 4000000 in
lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hsupp : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩; exact ⟨⟨hp.one_lt.le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization, hsupp, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro p _; rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl; intro p _; rw [Real.log_pow]
  · intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hpPrime.ne_zero)

/- The sieve needs explicit reciprocal prime sums on intervals. Start with
the logarithmically weighted sum and use summation by parts to remove the weight. -/
noncomputable def mertens1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

set_option maxHeartbeats 4000000 in
lemma mertens1_abs_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |mertens1 n - Real.log (n : ℝ)| ≤ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hleg := log_factorial_eq_sum_factorization n
  have hlow_fac := log_factorial_ge n hn
  have hhi_fac := log_factorial_le n
  have hsum_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by
    rw [hleg]
    calc
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpPrime := (Finset.mem_filter.mp hp).2
            have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).2
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
            exact mul_le_mul_of_nonneg_right hbd hlog_nn
      _ = (n : ℝ) * mertens1 n +
            (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            simp only [mertens1, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (n : ℝ) * mertens1 n + (n : ℝ) * 8 := by
            linarith [mul_le_mul_of_nonneg_left (sum_log_div_sq_tail n) hn_pos.le]
      _ = (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by ring
  have hsum_lower : (n : ℝ) * mertens1 n - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hleg]
    have hdiff : (n : ℝ) * mertens1 n -
        (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      simp only [mertens1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hpPrime := (Finset.mem_filter.mp hp).2
      have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
      have hfloor : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hlt : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpPrime.pos
          nlinarith
        have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
      have h1 : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) -
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - (n.factorial.factorization p : ℝ)) * Real.log (p : ℝ) := by ring
      rw [h1]; nlinarith
    linarith [theta_le_two_mul n]
  rw [abs_le]
  constructor
  · have h2 : (n : ℝ) * (Real.log (n : ℝ) - 10) ≤ (n : ℝ) * mertens1 n := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos; linarith
  · have h2 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + 10) := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos; linarith

set_option maxHeartbeats 4000000 in
lemma mertens1_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    mertens1 m - mertens1 (m - 1) =
      if Nat.Prime m then Real.log (m : ℝ) / (m : ℝ) else 0 := by
  unfold mertens1
  have hI : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by intro h; exact hnm (Finset.mem_filter.mp h).1)]; ring
  · ring

set_option maxHeartbeats 4000000 in
lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (f m - f (m - 1)) * g m) =
      f b * g b - f a * g (a + 1) +
        ∑ m ∈ Finset.Ioo a b, f m * (g m - g (m + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioo a (a + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]; ring
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm1 : k + 1 ∉ Finset.Ioc a k := by simp only [Finset.mem_Ioc]; omega
    have hIoo : Finset.Ioo a (k + 1) = insert k (Finset.Ioo a k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm2 : k ∉ Finset.Ioo a k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoc, Finset.sum_insert hnm1, hIoo, Finset.sum_insert hnm2, ih]
    simp only [Nat.add_sub_cancel]; ring

set_option maxHeartbeats 4000000 in
lemma tele_inv_log (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) =
    1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih]; ring

set_option maxHeartbeats 4000000 in
lemma tele_loglog (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) =
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih]; ring

set_option maxHeartbeats 4000000 in
lemma tele_rec_le_one (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
  have hEq : (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
      1 / (N₁ : ℝ) - 1 / ((N₂ - 1 : ℕ) : ℝ) := by
    induction N₂, hN using Nat.le_induction with
    | base =>
      have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hE, Finset.sum_empty, Nat.succ_sub_one]; ring
    | succ k hk ih =>
      have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hIoo, Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega), ih, Nat.succ_sub_one]; ring
  rw [hEq]
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have h1 : 1 / (N₁ : ℝ) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
  have h2 : (0 : ℝ) ≤ 1 / ((N₂ - 1 : ℕ) : ℝ) := by positivity
  linarith

set_option maxHeartbeats 4000000 in
lemma log_mul_inv_diff_bounds (N₁ m : ℕ) (hN₁ : 3 ≤ N₁) (hmN1 : N₁ < m) :
    Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) -
      (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
      Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  constructor
  · have hlm_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hN1_pos (by exact_mod_cast hmN1.le)
    have hlm1_ge : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlm1 hlm)
    rw [Real.log_div hlm1.ne' hlm.ne'] at h1
    have hdiff_log : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', Nat.cast_add, Nat.cast_one] at h
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [Nat.cast_add, Nat.cast_one]; linarith only [h, h2]
    have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      linarith [Real.log_le_log hm_pos (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1))]
    have hgap : (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1) -
        Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by field_simp [hlm.ne', hlm1.ne']
    have hsq_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        exact_mod_cast this
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hrec : 1 / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        have hEq : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; linarith
        rw [hEq]
        apply one_div_le_one_div_of_le (by positivity)
        rw [hcast]; nlinarith
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by nlinarith
        _ = 1 / ((m : ℝ) ^ 2) := by ring
        _ ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := hrec
    have hden_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by nlinarith
    have hdiv_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
        (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
        (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
            ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) /
                (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
        _ ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log (N₁ : ℝ) :=
              div_le_div_of_nonneg_left (by linarith [sq_nonneg (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))])
                hlogN1_pos hden_ge
        _ = (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by ring
    linarith only [h1, hgap, hdiv_le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hlm hlm1)
    rw [Real.log_div hlm.ne' hlm1.ne'] at h1
    have h2 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) := by field_simp [hlm.ne', hlm1.ne']
    linarith only [h1, h2]

set_option maxHeartbeats 4000000 in
lemma reciprocal_prime_sum_interval (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) - 25 / Real.log (N₁ : ℝ) ≤
      (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) + 25 / Real.log (N₁ : ℝ) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlogN1p1_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ + 1))
  have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₂))
  have hlog_mono_1 : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_le_log hN1_pos (by exact_mod_cast (by omega : N₁ ≤ N₁ + 1))
  have hsum_eq : (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ m ∈ Finset.Ioc N₁ N₂, (mertens1 m - mertens1 (m - 1)) * (1 / Real.log (m : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_gt : N₁ < m := (Finset.mem_Ioc.mp hm).1
    rw [mertens1_succ_sub m (by omega)]
    split_ifs with hp
    · have hlm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      field_simp [hlm]
    · simp
  rw [hsum_eq, sum_by_parts_Ioc mertens1 (fun m => 1 / Real.log (m : ℝ)) N₁ N₂ hN]
  have htele_inv := tele_inv_log N₁ N₂ hN
  have htele_loglog := tele_loglog N₁ N₂ hN
  have htele_rec := tele_rec_le_one N₁ N₂ hN₁ hN
  have hm1_N1 := abs_le.mp (mertens1_abs_sub_log_le N₁ (by omega))
  have hm1_N2 := abs_le.mp (mertens1_abs_sub_log_le N₂ (by omega))
  have hlog_step_N1 : Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ) ≤ 1 / (N₁ : ℝ) := by
    have hN1p_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN1p_pos hN1_pos)
    rw [Real.log_div hN1p_pos.ne' hN1_pos.ne', Nat.cast_add, Nat.cast_one] at h1
    have h2 : ((N₁ : ℝ) + 1) / (N₁ : ℝ) - 1 = 1 / (N₁ : ℝ) := by field_simp [hN1_pos.ne']; ring
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, h2]
  have hll_N1 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      1 / Real.log (N₁ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogN1p1_pos hlogN1_pos)
    rw [Real.log_div hlogN1p1_pos.ne' hlogN1_pos.ne'] at h1
    have h2 : Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log (N₁ : ℝ) - 1 =
        (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by
      field_simp [hlogN1_pos.ne']
    have h3 : 1 / (N₁ : ℝ) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
    calc
      Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ))
          ≤ (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by linarith only [h1, h2]
      _ ≤ (1 / (N₁ : ℝ)) / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right hlog_step_N1 hlogN1_pos.le
      _ ≤ 1 / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right h3 hlogN1_pos.le
  have hterm_diff_nn : ∀ m ∈ Finset.Ioo N₁ N₂,
      0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))
    linarith only [one_div_le_one_div_of_le hlm hle]
  have hinv_le : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log (N₁ : ℝ) :=
    one_div_le_one_div_of_le hlogN1_pos hlog_mono_1
  have hinv_pos : 0 < 1 / Real.log (N₁ : ℝ) := one_div_pos.mpr hlogN1_pos
  have hten1 : 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) = 10 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by ring
  have hten2 : 10 / Real.log (N₂ : ℝ) = 10 * (1 / Real.log (N₂ : ℝ)) := by ring
  have hten3 : 25 / Real.log (N₁ : ℝ) = 25 * (1 / Real.log (N₁ : ℝ)) := by ring
  constructor
  · have hsum_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).1
      have hdnn := hterm_diff_nn m hm
      have hml := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).1
      nlinarith only [hmbd, hdnn, hml]
    have hsplit_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) -
        (1 / Real.log (N₁ : ℝ)) * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) -
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_lb, htele_loglog, htele_inv] at hsum_lb
    have hrec_mul : (1 / Real.log (N₁ : ℝ)) *
        (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 / Real.log (N₁ : ℝ) := by
      nlinarith only [htele_rec, hinv_pos]
    have hN2_end : 1 - 10 / Real.log (N₂ : ℝ) ≤ mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) := by
      have h1 : Real.log (N₂ : ℝ) - 10 ≤ mertens1 N₂ := by linarith only [hm1_N2.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) - 10) * (1 / Real.log (N₂ : ℝ)) = 1 - 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) ≤
        1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      have h1 : mertens1 N₁ ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) + 10 := by linarith only [hm1_N1.2, hlog_mono_1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log ((N₁ + 1 : ℕ) : ℝ) + 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by field_simp [hlogN1p1_pos.ne']
      linarith only [h2, h3]
    linarith only [hsum_lb, hrec_mul, hN2_end, hN1_end, hll_N1, hinv_le, hinv_pos, hten1, hten2, hten3]
  · have hsum_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).2
      have hdnn := hterm_diff_nn m hm
      have hmu := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).2
      nlinarith only [hmbd, hdnn, hmu]
    have hsplit_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) +
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_ub, htele_loglog, htele_inv] at hsum_ub
    have hN2_end : mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) ≤ 1 + 10 / Real.log (N₂ : ℝ) := by
      have h1 : mertens1 N₂ ≤ Real.log (N₂ : ℝ) + 10 := by linarith only [hm1_N2.2]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) + 10) * (1 / Real.log (N₂ : ℝ)) = 1 + 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : 1 - 1 / Real.log (N₁ : ℝ) - 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
        mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (N₁ : ℝ) - 10 ≤ mertens1 N₁ := by linarith only [hm1_N1.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log (N₁ : ℝ) - 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 - (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) -
            10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by field_simp [hlogN1p1_pos.ne']; ring
      have h4 : (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
          1 / Real.log (N₁ : ℝ) := by
        have hN1_ge1 : (1 : ℝ) / (N₁ : ℝ) ≤ 1 := by
          rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
        calc
          (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ)
              ≤ (1 / (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog_step_N1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hN1_ge1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log (N₁ : ℝ) := hinv_le
      linarith only [h2, h3, h4]
    have hll_mono : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN1_pos hlog_mono_1
    linarith only [hsum_ub, hN2_end, hN1_end, hll_mono, hinv_le, hinv_pos, hten1, hten2, hten3]

set_option maxHeartbeats 4000000 in
lemma reciprocal_prime_sum_Icc_bounds (N : ℕ) (hN : 4 ≤ N) :
    Real.log (Real.log (N : ℝ)) - 30 ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log (N : ℝ)) + 30 := by
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      (Finset.Icc 1 3).filter Nat.Prime ∪ (Finset.Ioc 3 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h3 : p ≤ 3
      · left; exact ⟨⟨h1, h3⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 3).filter Nat.Prime) ((Finset.Ioc 3 N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsmall : ∑ p ∈ (Finset.Icc 1 3).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = 5 / 6 := by
    have hset : (Finset.Icc 1 3).filter Nat.Prime = {2, 3} := by decide
    rw [hset, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]; norm_num
  have hrec := reciprocal_prime_sum_interval 3 N (le_refl 3) (by omega)
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog3_le2 : Real.log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hll3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) := Real.log_nonneg hlog3_ge1
  have hll3_le1 : Real.log (Real.log (3 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (3 : ℝ)); linarith
  have h25 : 25 / Real.log (3 : ℝ) ≤ 25 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [hsmall]
  constructor <;> linarith [hrec.1, hrec.2]

set_option maxHeartbeats 4000000 in
lemma interval_reciprocal_prime_bounds (lam : ℝ) (hlam : 100 ≤ lam) :
    Real.log 2 - 55 / lam ≤
      (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log 2 + 55 / lam := by
  set N₁ := ⌊Real.exp lam⌋₊
  set N₂ := ⌊Real.exp (2 * lam)⌋₊
  have hexp_ge : 100 ≤ Real.exp lam := by have := Real.add_one_le_exp lam; linarith
  have hexp2_ge : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hN1_le : (N₁ : ℝ) ≤ Real.exp lam := Nat.floor_le (Real.exp_pos lam).le
  have hN1_gt : Real.exp lam - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor (Real.exp lam)
  have hN2_le : (N₂ : ℝ) ≤ Real.exp (2 * lam) := Nat.floor_le (Real.exp_pos (2 * lam)).le
  have hN2_gt : Real.exp (2 * lam) - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor (Real.exp (2 * lam))
  have hN1_ge3 : 3 ≤ N₁ := Nat.le_floor (by linarith : (3 : ℝ) ≤ Real.exp lam)
  have hN1_lt_N2 : N₁ < N₂ := by
    have hlt : ((N₁ + 1 : ℕ) : ℝ) ≤ Real.exp (2 * lam) := by push_cast; nlinarith
    have h1 : N₁ + 1 ≤ N₂ := Nat.le_floor hlt; omega
  have hN1_half : Real.exp lam / 2 ≤ (N₁ : ℝ) := by linarith
  have hN2_half : Real.exp (2 * lam) / 2 ≤ (N₂ : ℝ) := by nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogN1_le : Real.log (N₁ : ℝ) ≤ lam := by
    calc Real.log (N₁ : ℝ) ≤ Real.log (Real.exp lam) := Real.log_le_log (by linarith) hN1_le
      _ = lam := Real.log_exp lam
  have hlogN1_ge : lam - 1 ≤ Real.log (N₁ : ℝ) := by
    have h1 : lam - Real.log 2 ≤ Real.log (N₁ : ℝ) := by
      calc lam - Real.log 2 = Real.log (Real.exp lam / 2) := by
            rw [Real.log_div (Real.exp_pos lam).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (by positivity) hN1_half
    linarith
  have hlogN2_le : Real.log (N₂ : ℝ) ≤ 2 * lam := by
    calc Real.log (N₂ : ℝ) ≤ Real.log (Real.exp (2 * lam)) := Real.log_le_log (by nlinarith) hN2_le
      _ = 2 * lam := Real.log_exp (2 * lam)
  have hlogN2_ge : 2 * lam - 1 ≤ Real.log (N₂ : ℝ) := by
    have h1 : 2 * lam - Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      calc 2 * lam - Real.log 2 = Real.log (Real.exp (2 * lam) / 2) := by
            rw [Real.log_div (Real.exp_pos (2 * lam)).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₂ : ℝ) := Real.log_le_log (by positivity) hN2_half
    linarith
  have h25_le : 25 / Real.log (N₁ : ℝ) ≤ 50 / lam := by
    have hhalf : lam / 2 ≤ Real.log (N₁ : ℝ) := by linarith
    calc 25 / Real.log (N₁ : ℝ) ≤ 25 / (lam / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hhalf
      _ = 50 / lam := by ring
  have hll_upper : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤ Real.log 2 + 2 / lam := by
    have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log (2 * lam) := Real.log_le_log (by linarith) hlogN2_le
    have h2 : Real.log (lam - 1) ≤ Real.log (Real.log (N₁ : ℝ)) := Real.log_le_log (by linarith) hlogN1_ge
    have h3 : Real.log (2 * lam) - Real.log (lam - 1) = Real.log 2 + Real.log (lam / (lam - 1)) := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
    have h4 : Real.log (lam / (lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < lam) (by linarith : 0 < lam - 1))
      have hb : lam / (lam - 1) - 1 = 1 / (lam - 1) := by field_simp [(show lam - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (lam - 1) ≤ 2 / lam := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    linarith
  have hll_lower : Real.log 2 - 2 / lam ≤ Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) := by
    have h1 : Real.log (2 * lam - 1) ≤ Real.log (Real.log (N₂ : ℝ)) := Real.log_le_log (by linarith) hlogN2_ge
    have h2 : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log lam := Real.log_le_log (by linarith) hlogN1_le
    have h3 : Real.log (2 * lam - 1) - Real.log lam = Real.log 2 - Real.log ((2 * lam) / (2 * lam - 1)) := by
      rw [Real.log_div (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]; ring
    have h4 : Real.log ((2 * lam) / (2 * lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 * lam) (by linarith : 0 < 2 * lam - 1))
      have hb : (2 * lam) / (2 * lam - 1) - 1 = 1 / (2 * lam - 1) := by
        field_simp [(show 2 * lam - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (2 * lam - 1) ≤ 2 / lam := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    linarith
  have hrec := reciprocal_prime_sum_interval N₁ N₂ hN1_ge3 hN1_lt_N2
  have h52 : 50 / lam + 2 / lam ≤ 55 / lam := by
    have : 50 / lam + 2 / lam = 52 / lam := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  constructor <;> linarith only [hrec.1, hrec.2, hll_lower, hll_upper, h25_le, h52]

/- Removing the prime divisors of H keeps H invertible at each sieving
prime. Their product divides H, giving a uniform bound above any exponential cutoff. -/
set_option maxHeartbeats 4000000 in
lemma excised_primes_sum_le (H : ℕ) (hH : 4 ≤ H) (u : ℝ) (hu : 1 ≤ u) :
    (∑ p ∈ (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ)),
      (1 : ℝ) / (p : ℝ)) ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) := by
  set E := (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ))
  have hprod_dvd : (∏ p ∈ E, p) ∣ H := by
    refine Finset.prod_primes_dvd H ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2.1
  have hprod_le : ((∏ p ∈ E, p : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < H) hprod_dvd
  have hcard_bound : (E.card : ℝ) * u ≤ Real.log (H : ℝ) := by
    have h1 : (Real.exp u) ^ E.card ≤ ((∏ p ∈ E, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos u).le) ?_
      intro p hp; exact (Finset.mem_filter.mp hp).2.2.2.le
    have h2 : Real.exp ((E.card : ℝ) * u) ≤ (H : ℝ) := by
      rw [mul_comm, Real.exp_mul, Real.rpow_natCast]; exact h1.trans hprod_le
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hcard_le : (E.card : ℝ) ≤ Real.log (H : ℝ) / u := by rwa [le_div_iff₀ (by linarith)]
  calc
    (∑ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤ ∑ _p ∈ E, Real.exp (-u) := by
      apply Finset.sum_le_sum; intro p hp
      have hgt : Real.exp u < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos u) hgt.le
    _ = (E.card : ℝ) * Real.exp (-u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) := mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma tail_series_bound (Λ : ℝ) (r M : ℕ) (hΛ_nn : 0 ≤ Λ) (hr : 5 * Λ ≤ (2 * r : ℝ)) :
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ)) ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hterm : ∀ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ) ≤ ((3 : ℝ) / 5) ^ m := by
    intro m hm
    have hm_gt : 2 * r < m := (Finset.mem_Ioc.mp hm).1
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hst : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := by
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
      have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := hsingle.trans hexp
      rwa [div_le_iff₀ hfac_pos] at hle
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    have hfac_ge : ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by rwa [← hexp_eq]
        _ ≤ 3 ^ m * (m.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le he m) hfac_pos.le
        _ = (m.factorial : ℝ) * 3 ^ m := by ring
    have h5Λ : 5 * Λ ≤ (m : ℝ) := by
      have : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hratio : Λ / ((m : ℝ) / 3) ≤ 3 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc
      Λ ^ m / (m.factorial : ℝ) ≤ Λ ^ m / ((m : ℝ) / 3) ^ m :=
        div_le_div_of_nonneg_left (pow_nonneg hΛ_nn m) (by positivity) hfac_ge
      _ = (Λ / ((m : ℝ) / 3)) ^ m := (div_pow _ _ _).symm
      _ ≤ ((3 : ℝ) / 5) ^ m := pow_le_pow_left₀ (by positivity) hratio m
  calc
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Ioc (2 * r) M, ((3 : ℝ) / 5) ^ m := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun k => k + (2 * r + 1)), ((3 : ℝ) / 5) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_image.mpr ⟨m - (2 * r + 1), Finset.mem_range.mpr (by omega), by omega⟩
    _ = ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ (k + (2 * r + 1)) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ = ((3 : ℝ) / 5) ^ (2 * r + 1) * ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add, mul_comm]
    _ ≤ ((3 : ℝ) / 5) ^ (2 * r + 1) * (5 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (3 : ℝ) / 5 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (M + 1) := by positivity
          have heq : (((3 : ℝ) / 5) ^ (M + 1) - 1) / ((3 : ℝ) / 5 - 1) =
              (5 / 2) * (1 - ((3 : ℝ) / 5) ^ (M + 1)) := by ring
          linarith
    _ ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (2 * r) := by positivity
          linarith

set_option maxHeartbeats 4000000 in
lemma card_subsets_lt (B m : ℕ) :
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hpow, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hlt,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩⟩
  calc
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card
        ≤ ((Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, B.choose j := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := by
          apply Finset.sum_le_sum; intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          calc B.choose j ≤ B ^ j := Nat.choose_le_pow B j
            _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
            _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos B) hjlt.le
    _ = m * (B + 1) ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

set_option maxHeartbeats 4000000 in
lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) = ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast; ring
    rw [hpascal, pow_succ]; ring

/- The even truncation of inclusion–exclusion bounds the indicator that
none of the forbidden divisibilities occurs. -/
set_option maxHeartbeats 4000000 in
lemma bonferroni_even_upper {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℝ) ^ t.card := by
  by_cases hs : s = ∅
  · subst hs
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * r) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]
      intro rfl; simp
    rw [h1, Finset.sum_singleton]; simp
  · rw [ite_eq_right (fun h => (hs h).elim)]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩; exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩; exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) = ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), pow_mul]
    norm_num

end ShiftedPrimeWindow
