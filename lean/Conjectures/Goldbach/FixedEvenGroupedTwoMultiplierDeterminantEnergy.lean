import Mathlib

private theorem detOrderUnique {p q x y : ℕ}
    (hp : p.Prime) (hx : x.Prime) (hy : y.Prime)
    (hprod : p * q = x * y)
    (hord : (if p ≤ q then (0 : ℤ) else 1) = (if x ≤ y then 0 else 1)) :
    (p, q) = (x, y) := by
  have hd : p ∣ x * y := by rw [← hprod]; exact dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h | h
  · have hpx := (Nat.prime_dvd_prime_iff_eq hp hx).mp h
    subst x
    exact Prod.ext rfl (mul_left_cancel₀ hp.ne_zero hprod)
  · have hpy := (Nat.prime_dvd_prime_iff_eq hp hy).mp h
    subst y
    rw [mul_comm x p] at hprod
    have hqx := mul_left_cancel₀ hp.ne_zero hprod
    subst x
    have he : p = q := by
      split at hord <;> split at hord <;> omega
    rw [he]

private theorem detSmallUnique {H p q : ℕ} {a b c d : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hbig : 2 * H < p)
    (ha : -(H : ℤ) ≤ a ∧ a ≤ (H : ℤ)) (hc : -(H : ℤ) ≤ c ∧ c ≤ (H : ℤ))
    (he : a * (q : ℤ) - b * (p : ℤ) = c * (q : ℤ) - d * (p : ℤ)) :
    (a, b) = (c, d) := by
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Nat.coprime_primes hp hq).mpr hne
  have hd : (p : ℤ) ∣ (a - c) * (q : ℤ) := by
    refine ⟨b - d, ?_⟩
    linear_combination he
  have hz : a - c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hcop.dvd_of_dvd_mul_right hd) (by rw [Int.natAbs_natCast]; omega)
  have hac := sub_eq_zero.mp hz
  subst c
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbd : b * (p : ℤ) = d * (p : ℤ) := by omega
  exact Prod.ext rfl (mul_right_cancel₀ hpn hbd)

private theorem detEnergyBound {α : Type} (X : Finset α) (R : Finset ℕ) (Q : Finset ℤ)
    (u : α → ℕ) (w : α → ℤ) (a : α → ℂ) (B : ℕ)
    (ha : ∀ z ∈ X, ‖a z‖ ≤ 1)
    (hb : ∀ v ∈ R, ∀ n ∈ Q, (X.filter (fun z => u z = v ∧ w z = n)).card ≤ B) :
    (∑ v ∈ R, ∑ n ∈ Q, ‖∑ z ∈ X.filter (fun z => u z = v ∧ w z = n), a z‖ ^ 2) ≤
      (B : ℝ) * (↑(min (B * R.card * Q.card) X.card) : ℝ) := by
  classical
  let Z := fun v n => X.filter (fun z => u z = v ∧ w z = n)
  have ht : (∑ v ∈ R, ∑ n ∈ Q, (Z v n).card) ≤ min (B * R.card * Q.card) X.card := by
    refine le_min ?_ ?_
    · calc
        _ ≤ ∑ _v ∈ R, ∑ _n ∈ Q, B :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun n hn => hb v hv n hn
        _ = _ := by simp only [Finset.sum_const, smul_eq_mul]; ring
    · have he := Finset.sum_card_fiberwise_eq_card_filter X (R ×ˢ Q) (fun z => (u z, w z))
      rw [Finset.sum_product] at he
      simp only [Prod.mk.injEq] at he
      exact he.le.trans (Finset.card_filter_le _ _)
  calc
    _ ≤ ∑ v ∈ R, ∑ n ∈ Q, (B : ℝ) * ((Z v n).card : ℝ) := by
      refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun n hn => ?_
      have h1 : ‖∑ z ∈ Z v n, a z‖ ≤ ((Z v n).card : ℝ) := by
        calc
          _ ≤ ∑ z ∈ Z v n, ‖a z‖ := norm_sum_le _ _
          _ ≤ ∑ _z ∈ Z v n, (1 : ℝ) :=
            Finset.sum_le_sum fun z hz => ha z (Finset.mem_filter.mp hz).1
          _ = _ := by simp
      have h2 : ((Z v n).card : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hb v hv n hn)
      rw [sq]
      exact mul_le_mul (h1.trans h2) h1 (norm_nonneg _) (Nat.cast_nonneg _)
    _ = (B : ℝ) * (↑(∑ v ∈ R, ∑ n ∈ Q, (Z v n).card) : ℝ) := by
      simp only [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)

theorem Conjectures.Goldbach.FixedEvenGroupedTwoMultiplierDeterminantEnergy : (by
  classical
  exact ∀ (H D : ℕ) (P : Finset ℕ) (G F Q : Finset ℤ)
      (a : ((ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) → ℂ),
    (∀ i ∈ P, i.Prime ∧ 2*H < i) →
    0 ∉ G → 0 ∉ F → 0 ∉ Q → (∀ n ∈ Q, n.natAbs.divisors.card ≤ D) →
    let J := (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0
    let I := fun e : Bool => (P ×ˢ P).filter (fun i => (i.1=i.2 ↔ e=true))
    let r := fun (e : Bool) (i : ℕ × ℕ) => if e then i.1 else i.1*i.2
    let R := fun e : Bool => (I e).image (r e)
    let X := fun e : Bool => I e ×ˢ ((G ×ˢ F) ×ˢ (J ×ˢ J))
    (∀ e : Bool, ∀ z ∈ X e, ‖a z‖ ≤ 1) →
    ∀ e : Bool,
    let Δ := fun (i : ℕ × ℕ) (h : ℤ × ℤ) =>
      if e then h.1-h.2 else h.1*(i.2 : ℤ)-h.2*(i.1 : ℤ)
    let Z := fun v n => (X e).filter (fun z =>
      r e z.1 = v ∧ z.2.1.1*z.2.1.2*Δ z.1 z.2.2 = n)
    let B : ℕ := if e then 4*D^2*J.card else 8*D^2
    (∑ v ∈ R e, ∑ n ∈ Q, ‖∑ z ∈ Z v n, a z‖^2) ≤
      (B : ℝ) * (↑(min (B*(R e).card*Q.card) (X e).card) : ℝ)) := by
  classical
  intro H D P G F Q a hP hG hF hQ hD J I r R X ha e Δ Z B
  apply detEnergyBound (X e) (R e) Q (fun z => r e z.1)
    (fun z => z.2.1.1 * z.2.1.2 * Δ z.1 z.2.2) a B (ha e)
  intro v _hv n hn
  change (Z v n).card ≤ B
  have hn0 : n ≠ 0 := fun h => hQ (h ▸ hn)
  let L := n.natAbs.divisors
  let S : Finset ℤ := (L.image (fun t : ℕ => (t : ℤ))) ∪ (L.image (fun t : ℕ => -(t : ℤ)))
  have hS : S.card ≤ 2 * D := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (hD n hn))
        (Finset.card_image_le.trans (hD n hn)))
  have hmem : ∀ t : ℤ, t ∣ n → t ∈ S := by
    intro t ht
    have hm : t.natAbs ∈ L :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ht, Int.natAbs_ne_zero.mpr hn0⟩
    apply Finset.mem_union.mpr
    rcases le_total 0 t with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨t.natAbs, hm, by
        rw [Int.natCast_natAbs, abs_of_nonneg h]⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨t.natAbs, hm, by
        rw [Int.natCast_natAbs, abs_of_nonpos h, neg_neg]⟩)
  let T : Finset ℤ := if e then J else {0, 1}
  let tag := fun (i : ℕ × ℕ) (h : ℤ × ℤ) =>
    if e then h.1 else if i.1 ≤ i.2 then (0 : ℤ) else 1
  have ht : ((S ×ˢ S) ×ˢ T).card ≤ B := by
    rw [Finset.card_product, Finset.card_product]
    refine (Nat.mul_le_mul_right T.card (Nat.mul_le_mul hS hS)).trans ?_
    by_cases he : e = true
    · simp [T, B, he]
      exact le_of_eq (by ring)
    · have hT : T.card = 2 := by simp [T, he]
      rw [hT]
      simp [B, he]
      exact le_of_eq (by ring)
  refine le_trans ?_ ht
  refine Finset.card_le_card_of_injOn
    (fun z : (ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) => (z.2.1, tag z.1 z.2.2)) ?_ ?_
  · intro z hz
    obtain ⟨hx, _, heq⟩ := Finset.mem_filter.mp (show z ∈ Z v n from hz)
    have hm := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hmem _ ?_, hmem _ ?_⟩, ?_⟩
    · rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · by_cases he : e = true
      · simpa [tag, T, he] using (Finset.mem_product.mp hm).1
      · by_cases ho : z.1.1 ≤ z.1.2 <;> simp [tag, T, he, ho]
  · rintro ⟨i, m, h⟩ hz ⟨j, m', k⟩ hz' hkey
    change (m, tag i h) = (m', tag j k) at hkey
    obtain ⟨hm, htag⟩ := Prod.mk.inj hkey
    subst m'
    change (i, m, h) ∈ Z v n at hz
    change (j, m, k) ∈ Z v n at hz'
    simp only [Z, X, I, Finset.mem_filter, Finset.mem_product] at hz hz'
    obtain ⟨⟨⟨⟨hip, hiq⟩, hei⟩, ⟨hmg, hmf⟩, h1, _⟩, hiv, hin⟩ := hz
    obtain ⟨⟨⟨⟨hjp, hjq⟩, hej⟩, _, hk1, _⟩, hjv, hjn⟩ := hz'
    have hr : r e i = r e j := hiv.trans hjv.symm
    have hij : i = j := by
      by_cases he : e = true
      · simp [r, he] at hr
        exact Prod.ext hr (((hei.mpr he).symm.trans hr).trans (hej.mpr he))
      · simp only [r, tag, he] at hr htag
        exact detOrderUnique (hP _ hip).1 (hP _ hjp).1 (hP _ hjq).1 hr htag
    subst j
    have hg : m.1 ≠ 0 := fun h0 => hG (h0 ▸ hmg)
    have hf : m.2 ≠ 0 := fun h0 => hF (h0 ▸ hmf)
    have hd : Δ i h = Δ i k := mul_left_cancel₀ (mul_ne_zero hg hf) (hin.trans hjn.symm)
    have hhk : h = k := by
      by_cases he : e = true
      · simp [Δ, tag, he] at hd htag
        exact Prod.ext htag (by omega)
      · simp only [Δ, he] at hd
        exact detSmallUnique (hP _ hip).1 (hP _ hiq).1 (fun hh => he (hei.mp hh))
          (hP _ hip).2 (Finset.mem_Icc.mp (Finset.mem_erase.mp h1).2)
          (Finset.mem_Icc.mp (Finset.mem_erase.mp hk1).2) hd
    rw [hhk]
