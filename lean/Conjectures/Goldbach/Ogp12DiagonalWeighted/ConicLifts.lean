import Conjectures.Goldbach.Ogp12DiagonalWeighted.LocalDensity

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

lemma cross_dvd {q a b c : ℤ} (hd : q ∣ a * c) (hg : a.gcd q = b.gcd q) : q ∣ b * c := by
  have h : q ∣ (b.gcd q : ℤ) * c := by
    rw [← hg, Int.gcd_eq_gcd_ab, add_mul, mul_right_comm a]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨m, hm⟩ := Int.gcd_dvd_left b q
  rw [hm, mul_right_comm]
  exact dvd_mul_of_dvd_left h _

lemma root_doubling {q r a b : ℕ} (hr : r.Coprime q) (ha : Nat.ModEq q (r ^ 2) (a ^ 2))
    (hb : Nat.ModEq q (r ^ 2) (b ^ 2))
    (hg : Int.gcd ((a : ℤ) - r) q = Int.gcd ((b : ℤ) - r) q) : Nat.ModEq q (2 * a) (2 * b) := by
  have hd {x : ℕ} (h : Nat.ModEq q (r ^ 2) (x ^ 2)) :
      (q : ℤ) ∣ ((x : ℤ) - r) * (x + r : ℤ) := by
    rw [mul_comm, ← sq_sub_sq]; simpa using Nat.modEq_iff_dvd.mp h
  apply Nat.ModEq.cancel_left_of_coprime hr.symm
  rw [Nat.modEq_iff_dvd]
  push_cast
  convert dvd_sub (cross_dvd (hd ha) hg) (cross_dvd (hd hb) hg.symm) using 1
  ring

lemma div_mod_inj {q a b : ℕ} (hd : a / q = b / q) (hm : Nat.ModEq q a b) : a = b := by
  have h := Nat.div_add_mod a q
  rw [hd, show a % q = b % q from hm, Nat.div_add_mod] at h
  exact h.symm

theorem unit_square_fiber {ι : Type*} (S : Finset ι) (x : ι → ℕ) {q : ℕ} (hq : 0 < q)
    (hx : Set.InjOn x S) (hb : ∀ i ∈ S, x i < q) (hu : ∀ i ∈ S, (x i).Coprime q)
    (he : ∀ i ∈ S, ∀ j ∈ S, Nat.ModEq q (x i ^ 2) (x j ^ 2)) :
    S.card ≤ 2 * q.divisors.card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  let index := fun i => (2 * x i / q, Int.gcd ((x i : ℤ) - x r) q)
  refine (card_le_card_of_injOn (t := range 2 ×ˢ q.divisors) index ?_ ?_).trans_eq (by simp)
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (Nat.mul_lt_mul_of_pos_left
      (hb i hi) (by decide : 0 < 2))), Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), hq.ne'⟩⟩
  · intro i hi j hj hij
    apply hx hi hj
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (div_mod_inj (congrArg Prod.fst hij)
      (root_doubling (hu r hr) (he r hr i hi) (he r hr j hj) (congrArg Prod.snd hij)))

lemma unit_lifts {ι : Type*} (a b : ℕ) (S : Finset ι) (x y : ι → ℕ) {q h c r : ℕ} (hq : 0 < q)
    (hh : h ∣ q) (haq : a.Coprime q) (hinj : Set.InjOn (fun i => (x i, y i)) S)
    (hx : ∀ i ∈ S, x i < q) (hy : ∀ i ∈ S, y i < q) (hu : ∀ i ∈ S, (x i).Coprime q)
    (hm : ∀ i ∈ S, Nat.ModEq h (y i) r) (he : ∀ i ∈ S, Nat.ModEq q (form a b (x i) (y i)) c) :
    S.card ≤ q / h * (2 * q.divisors.card) := by
  have hp := Nat.pos_of_dvd_of_pos hh hq
  have hs : Set.MapsTo (fun i => y i / h) S (range (q / h)) := fun i hi =>
    mem_range.mpr ((Nat.div_lt_div_right hp.ne' hh).mpr (hy i hi))
  rw [card_eq_sum_card_fiberwise hs]
  refine (sum_le_sum (g := fun _ => 2 * q.divisors.card) fun n _ => ?_).trans_eq (by simp)
  let F := S.filter fun i => y i / h = n
  have hf : F ⊆ S := filter_subset _ _
  have hy' (i : ι) (hi : i ∈ F) (j : ι) (hj : j ∈ F) : y i = y j :=
    div_mod_inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      ((hm i (hf hi)).trans (hm j (hf hj)).symm)
  apply unit_square_fiber F x hq _ (fun i hi => hx i (hf hi)) (fun i hi => hu i (hf hi))
  · intro i hi j hj
    have h := (he i (hf hi)).trans (he j (hf hj)).symm
    simp only [form, hy' i hi j hj] at h
    exact Nat.ModEq.cancel_left_of_coprime haq.symm (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h)
  · intro i hi j hj heq
    exact hinj (hf hi) (hf hj) (Prod.ext heq (hy' i hi j hj))

def conicLift (a b q h c : ℕ) (δ : ℕ × ℕ) := (range q ×ˢ range q).filter fun i =>
  Nat.ModEq q (form a b i.1 i.2) c ∧ Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2

lemma mem_conicLift {a b q h c : ℕ} {δ i : ℕ × ℕ} : i ∈ conicLift a b q h c δ ↔
    (i.1 < q ∧ i.2 < q) ∧ Nat.ModEq q (form a b i.1 i.2) c ∧
      Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
  simp only [conicLift, mem_filter, mem_product, mem_range]

lemma prime_lifts {a b q h c p e : ℕ} (hab : a.Coprime b) (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) (hh : h ∣ q) (hc : c.Coprime q) (δ : ℕ × ℕ) :
    (conicLift a b q h c δ).card * h ≤ q.divisors.card ^ 3 * q := by
  have hq' : 0 < q := hq.symm ▸ pow_pos hp.pos e
  have hcard : 2 ≤ q.divisors.card := by
    rw [hq, Nat.divisors_prime_pow hp, card_map, card_range]; omega
  have hcast (x : ℕ) : x.Coprime q ↔ ¬ p ∣ x := by
    rw [hq, Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  let S := conicLift a b q h c δ
  by_cases hpa : p ∣ a
  · have hnb : ¬ p ∣ b := fun hpb => hp.ne_one (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hpa hpb))
    have hbq : b.Coprime q := (hcast b).mpr hnb
    have hS : S.card ≤ q / h * (2 * q.divisors.card) := by
      apply unit_lifts b a S Prod.snd Prod.fst (r := δ.1) (c := c) hq' hh hbq
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      · exact fun _ hi => (mem_conicLift.mp hi).1.2
      · exact fun _ hi => (mem_conicLift.mp hi).1.1
      · intro i hi
        have heq := (mem_conicLift.mp hi).2.1
        have hcop : (form a b i.1 i.2).Coprime q := heq.gcd_eq.trans hc
        apply (hcast i.2).mpr
        intro hd'
        exact (hcast _).mp hcop (dvd_add (dvd_mul_of_dvd_left hpa _)
          (dvd_mul_of_dvd_right (dvd_pow hd' (by decide : 2 ≠ 0)) _))
      · exact fun _ hi => (mem_conicLift.mp hi).2.2.1
      · intro i hi
        rw [show form b a i.2 i.1 = form a b i.1 i.2 by simp [form, add_comm]]
        exact (mem_conicLift.mp hi).2.1
    change S.card * h ≤ _
    refine (Nat.mul_le_mul_right h hS).trans ?_
    calc
      _ = 2 * q.divisors.card * (q / h * h) := by ring
      _ ≤ _ := by
        rw [Nat.div_mul_cancel hh, pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
  · by_cases hpb : p ∣ b
    · have haq : a.Coprime q := (hcast a).mpr hpa
      have hS : S.card ≤ q / h * (2 * q.divisors.card) := by
        apply unit_lifts a b S Prod.fst Prod.snd (r := δ.2) (c := c) hq' hh haq
          (fun _ _ _ _ h => h)
        · exact fun _ hi => (mem_conicLift.mp hi).1.1
        · exact fun _ hi => (mem_conicLift.mp hi).1.2
        · intro i hi
          have heq := (mem_conicLift.mp hi).2.1
          have hcop : (form a b i.1 i.2).Coprime q := heq.gcd_eq.trans hc
          apply (hcast i.1).mpr
          intro hd'
          exact (hcast _).mp hcop (dvd_add (dvd_mul_of_dvd_right (dvd_pow hd' (by decide : 2 ≠ 0)) _)
            (dvd_mul_of_dvd_left hpb _))
        · exact fun _ hi => (mem_conicLift.mp hi).2.2.2
        · exact fun _ hi => (mem_conicLift.mp hi).2.1
      change S.card * h ≤ _
      refine (Nat.mul_le_mul_right h hS).trans ?_
      calc
        _ = 2 * q.divisors.card * (q / h * h) := by ring
        _ ≤ _ := by
          rw [Nat.div_mul_cancel hh, pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
    · have haq : a.Coprime q := (hcast a).mpr hpa
      have hbq : b.Coprime q := (hcast b).mpr hpb
      let P (i : ℕ × ℕ) := i.1.Coprime q
      have h₁ : (S.filter P).card ≤ q / h * (2 * q.divisors.card) := by
        apply unit_lifts a b _ Prod.fst Prod.snd (r := δ.2) (c := c) hq' hh haq
          (fun _ _ _ _ h => h)
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).1.1
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).1.2
        · exact fun _ hi => (mem_filter.mp hi).2
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).2.2.2
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).2.1
      have h₂ : (S.filter fun i => ¬ P i).card ≤ q / h * (2 * q.divisors.card) := by
        apply unit_lifts b a _ Prod.snd Prod.fst (r := δ.1) (c := c) hq' hh hbq
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).1.2
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).1.1
        · intro i hi
          obtain ⟨h, h'⟩ := mem_filter.mp hi
          have heq := (mem_conicLift.mp h).2.1
          have hcop : (form a b i.1 i.2).Coprime q := heq.gcd_eq.trans hc
          have hd := not_not.mp (mt (hcast i.1).mpr h')
          apply (hcast i.2).mpr
          intro hd'
          exact (hcast _).mp hcop (dvd_add
            (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
            (dvd_mul_of_dvd_right (dvd_pow hd' (by decide : 2 ≠ 0)) _))
        · exact fun _ hi => (mem_conicLift.mp (mem_filter.mp hi).1).2.2.1
        · intro i hi
          rw [show form b a i.2 i.1 = form a b i.1 i.2 by simp [form, add_comm]]
          exact (mem_conicLift.mp (mem_filter.mp hi).1).2.1
      change S.card * h ≤ _
      rw [← card_filter_add_card_filter_not P]
      refine (Nat.mul_le_mul_right h (Nat.add_le_add h₁ h₂)).trans ?_
      calc
        _ = 4 * q.divisors.card * (q / h * h) := by ring
        _ ≤ _ := by
          rw [Nat.div_mul_cancel hh, pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))

lemma lift_restrict {a b q h c m : ℕ} (hm : 0 < m) (hd : m ∣ q) {δ i : ℕ × ℕ}
    (hi : i ∈ conicLift a b q h c δ) : residue m i ∈ conicLift a b m (h.gcd m) c δ := by
  obtain ⟨_, he, hx, hy⟩ := mem_conicLift.mp hi
  have h₁ : Nat.ModEq m (i.1 % m) i.1 := Nat.mod_mod _ _
  have h₂ : Nat.ModEq m (i.2 % m) i.2 := Nat.mod_mod _ _
  refine mem_conicLift.mpr ⟨⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩, ?_,
    (h₁.of_dvd (Nat.gcd_dvd_right _ _)).trans (hx.of_dvd (Nat.gcd_dvd_left _ _)),
    (h₂.of_dvd (Nat.gcd_dvd_right _ _)).trans (hy.of_dvd (Nat.gcd_dvd_left _ _))⟩
  refine Nat.ModEq.trans ?_ (he.of_dvd hd)
  exact ((h₁.pow 2).mul_left a).add ((h₂.pow 2).mul_left b)

theorem conic_lifts {a b q h c : ℕ} (hab : a.Coprime b) (hq : 0 < q) (hh : h ∣ q)
    (hc : c.Coprime q) (δ : ℕ × ℕ) :
    (conicLift a b q h c δ).card * h ≤ q.divisors.card ^ 3 * q := by
  induction q using Nat.recOnPosPrimePosCoprime generalizing h with
  | zero => omega
  | one =>
    have he := Nat.eq_one_of_dvd_one hh
    subst h; simpa [conicLift] using (card_filter_le (range 1 ×ˢ range 1) (fun i =>
      Nat.ModEq 1 (form a b i.1 i.2) c ∧ Nat.ModEq 1 i.1 δ.1 ∧ Nat.ModEq 1 i.2 δ.2))
  | prime_pow p e hp he => exact prime_lifts hab hp he rfl hh hc δ
  | coprime q₁ q₂ hq₁ hq₂ hq₁₂ ia ib =>
    let A := conicLift a b q₁ (h.gcd q₁) c δ
    let B := conicLift a b q₂ (h.gcd q₂) c δ
    have hcard : (conicLift a b (q₁ * q₂) h c δ).card ≤ (A ×ˢ B).card := by
      refine card_le_card_of_injOn (fun i => (residue q₁ i, residue q₂ i)) ?_ ?_
      · intro i hi
        exact mem_product.mpr ⟨lift_restrict (by omega) (dvd_mul_right _ _) hi,
          lift_restrict (by omega) (dvd_mul_left _ _) hi⟩
      · intro i hi j hj he
        have hi' := (mem_conicLift.mp hi).1
        have hj' := (mem_conicLift.mp hj).1
        simp only [residue, Prod.mk.injEq] at he
        exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hi'.1 hj'.1)
          (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hi'.2 hj'.2)
    obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
    have h₁ := ia (by omega) (Nat.gcd_dvd_right h q₁) hc₁
    have h₂ := ib (by omega) (Nat.gcd_dvd_right h q₂) hc₂
    have hg := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hq₁₂).mpr hh
    refine (Nat.mul_le_mul_right _ hcard).trans ?_
    rw [card_product, ← hg, hq₁₂.card_divisors_mul, mul_pow, mul_mul_mul_comm A.card,
      mul_mul_mul_comm (q₁.divisors.card ^ 3)]
    exact Nat.mul_le_mul h₁ h₂

lemma unit_of_product {q c u v : ℕ} (hc : c.Coprime q) (hm : Nat.ModEq q (u * v) c) :
    u.Coprime q ∧ v.Coprime q := Nat.coprime_mul_iff_left.mp (hm.gcd_eq.trans hc)

theorem mask_lifts {a b q h c m : ℕ} (hab : a.Coprime b) (hq : 0 < q) (hh : h ∣ q)
    (hc : c.Coprime q) (δ : ℕ × ℕ) {S : Finset (ℕ × ℕ)} (hs : S ⊆ range q ×ˢ range q)
    (hm : ∀ i ∈ S, Nat.ModEq q (m * form a b i.1 i.2) c)
    (hr : ∀ i ∈ S, Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2) :
    S.card * h ≤ q.divisors.card ^ 3 * q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  obtain ⟨hu, hv⟩ := unit_of_product hc (hm i hi)
  refine le_trans (Nat.mul_le_mul_right h (card_le_card ?_)) (conic_lifts hab hq hh hv δ)
  intro j hj
  exact mem_filter.mpr ⟨hs hj, Nat.ModEq.cancel_left_of_coprime hu.symm
    ((hm j hj).trans (hm i hi).symm), hr j hj⟩

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
