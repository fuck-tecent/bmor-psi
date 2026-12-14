import Mathlib

theorem Conjectures.Goldbach.Ms06PiltzArgumentSubmultAndAdjointApMajorant : (letI := Classical.propDecidable;
let d_piltz : ℕ → ℕ → ℕ := fun k n =>
  ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
    (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
(∀ (k a b : ℕ), 1 ≤ k → 1 ≤ a → 1 ≤ b →
  d_piltz k (a * b) ≤ d_piltz k a * d_piltz k b) ∧
(∀ (A : ℕ → ℝ) (d : ℕ),
  1 ≤ d → A 1 = 1 →
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → A (m * n) = A m * A n) →
  (∀ n : ℕ, 1 ≤ n → |A n| ≤ (d_piltz 3 n : ℝ)) →
  let f_d : ℕ → ℝ := fun m =>
    let m0 : ℕ := (m.primeFactors.filter (fun p => p ∣ d)).prod (fun p => p ^ (m.factorization p))
    let m1 : ℕ := m / m0
    (d_piltz 3 m0 : ℝ) * |A m1|
  f_d 1 = 1 ∧
  (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → Nat.Coprime u v → f_d (u * v) = f_d u * f_d v) ∧
  (∀ m : ℕ, 1 ≤ m → 0 ≤ f_d m ∧ f_d m ≤ (d_piltz 3 m : ℝ)) ∧
  (∀ m : ℕ, 1 ≤ m → |A (d * m)| ≤ (d_piltz 3 d : ℝ) * f_d m))) := by
  intro d_piltz
  classical
  have hconv : ∀ k n, d_piltz k n = ((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter
      (fun x => ∏ i, x i = n)).card := by
    intro k n
    have hd' : d_piltz k n = ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
        (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card := by
      simp only [d_piltz]
      convert rfl
    rw [hd']
    apply Finset.card_bij (fun f _ => fun j => ((f j : Finset.Icc 1 n) : ℕ))
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Fintype.mem_piFinset.2 fun j => (f j).2, ?_⟩
      convert hf.2
    · intro f1 _ f2 _ h
      funext j
      exact Subtype.ext (congrFun h j)
    · intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      refine ⟨fun j => ⟨x j, hx.1 j⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      convert hx.2
  have memE : ∀ k n, 1 ≤ n → ∀ x : Fin k → ℕ, x ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter
      (fun x => ∏ i, x i = n) ↔ ∏ i, x i = n := by
    intro k n hn x
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    have hd : x i ∣ n := h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : x i ≠ 0 := by
      intro h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at h
      omega
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_of_dvd hn hd⟩
  have hsurj : ∀ k (a b : ℕ) (x : Fin k → ℕ), 1 ≤ a → 1 ≤ b → ∏ i, x i = a * b →
      ∃ y z : Fin k → ℕ, ∏ i, y i = a ∧ ∏ i, z i = b ∧ x = y * z := by
    intro k
    induction k with
    | zero =>
      intro a b x ha hb h
      simp at h
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right h.symm
      have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left h.symm
      refine ⟨fun _ => 1, fun _ => 1, by simp [ha1], by simp [hb1], funext fun i => i.elim0⟩
    | succ k ih =>
      intro a b x ha hb h
      rw [Fin.prod_univ_succ] at h
      set g := Nat.gcd (x 0) a with hg
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ ha
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_left (x 0) a
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right (x 0) a
      have hcop : Nat.Coprime c a' := by
        have := Nat.coprime_div_gcd_div_gcd (m := x 0) (n := a) hg0
        rw [← hg] at this
        convert this using 1
        · rw [hc, Nat.mul_div_cancel_left _ hg0]
        · rw [ha', Nat.mul_div_cancel_left _ hg0]
      have h2 : c * ∏ i : Fin k, x i.succ = a' * b := by
        have : g * (c * ∏ i : Fin k, x i.succ) = g * (a' * b) := by
          rw [← mul_assoc, ← hc, h, ha', mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hg0 this
      have hcb : c ∣ b := hcop.dvd_of_dvd_mul_left ⟨_, h2.symm⟩
      obtain ⟨b', hb'⟩ := hcb
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hb'; omega
        · exact h0
      have h3 : ∏ i : Fin k, x i.succ = a' * b' := by
        rw [hb'] at h2
        have : c * ∏ i : Fin k, x i.succ = c * (a' * b') := by rw [h2]; ring
        exact Nat.eq_of_mul_eq_mul_left hc0 this
      have ha'0 : 1 ≤ a' := by
        rcases Nat.eq_zero_or_pos a' with h0 | h0
        · rw [h0] at ha'; omega
        · exact h0
      have hb'0 : 1 ≤ b' := by
        rcases Nat.eq_zero_or_pos b' with h0 | h0
        · rw [h0] at hb'; omega
        · exact h0
      obtain ⟨ys, zs, hys, hzs, hxs⟩ := ih a' b' (fun i => x i.succ) ha'0 hb'0 h3
      refine ⟨Fin.cons g ys, Fin.cons c zs, ?_, ?_, ?_⟩
      · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hys, ha']
      · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hzs, hb']
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.mul_apply, Fin.cons_zero]; exact hc
        · simp only [Pi.mul_apply, Fin.cons_succ]; exact congrFun hxs j
  have hsubimg : ∀ k (a b : ℕ), 1 ≤ a → 1 ≤ b →
      (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (a * b)).filter (fun x => ∏ i, x i = a * b) ⊆
      (((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 a).filter (fun x => ∏ i, x i = a)) ×ˢ
       ((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 b).filter (fun x => ∏ i, x i = b))).image
        (fun yz => yz.1 * yz.2) := by
    intro k a b ha hb x hx
    rw [memE _ _ (Nat.one_le_iff_ne_zero.2 (by positivity))] at hx
    obtain ⟨y, z, hy, hz, rfl⟩ := hsurj k a b x ha hb hx
    rw [Finset.mem_image]
    exact ⟨(y, z), Finset.mem_product.2 ⟨(memE _ _ ha _).2 hy, (memE _ _ hb _).2 hz⟩, rfl⟩
  have hle : ∀ k a b, 1 ≤ a → 1 ≤ b → d_piltz k (a * b) ≤ d_piltz k a * d_piltz k b := by
    intro k a b ha hb
    rw [hconv, hconv, hconv]
    exact (Finset.card_le_card (hsubimg k a b ha hb)).trans
      (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hmul : ∀ k a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      d_piltz k (a * b) = d_piltz k a * d_piltz k b := by
    intro k a b ha hb hab
    rw [hconv, hconv, hconv, ← Finset.card_product]
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
    have himg : (((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 a).filter (fun x => ∏ i, x i = a)) ×ˢ
       ((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 b).filter (fun x => ∏ i, x i = b))).image
        (fun yz => yz.1 * yz.2) ⊆
        (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (a * b)).filter (fun x => ∏ i, x i = a * b) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨⟨y, z⟩, hyz, rfl⟩ := hx
      rw [Finset.mem_product, memE _ _ ha, memE _ _ hb] at hyz
      rw [memE _ _ hab1]
      simp only [Pi.mul_apply]
      rw [Finset.prod_mul_distrib, hyz.1, hyz.2]
    rw [Finset.Subset.antisymm (hsubimg k a b ha hb) himg]
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, memE _ _ ha, memE _ _ hb] at hp hq
    have key : ∀ (y z : Fin k → ℕ), ∏ i, y i = a → ∏ i, z i = b → ∀ i, y i = Nat.gcd (y i * z i) a := by
      intro y z hy hz i
      have hyi : y i ∣ a := hy ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hzi : z i ∣ b := hz ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hc : Nat.Coprime (z i) a := Nat.Coprime.coprime_dvd_left hzi hab.symm
      rw [Nat.Coprime.gcd_mul_right_cancel (y i) hc, Nat.gcd_eq_left hyi]
    have hpq' : ∀ i, p.1 i * p.2 i = q.1 i * q.2 i := fun i => congrFun hpq i
    have h1 : p.1 = q.1 := by
      funext i
      rw [key p.1 p.2 hp.1 hp.2 i, key q.1 q.2 hq.1 hq.2 i, hpq' i]
    have h2 : p.2 = q.2 := by
      funext i
      have hp0 : 0 < p.1 i := by
        rcases Nat.eq_zero_or_pos (p.1 i) with h0 | h0
        · have := hp.1
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at this
          omega
        · exact h0
      have := hpq' i
      rw [h1] at this
      rw [h1] at hp0
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    exact Prod.ext h1 h2
  have hone : ∀ k, d_piltz k 1 = 1 := by
    intro k
    have h := hmul k 1 1 le_rfl le_rfl (Nat.coprime_one_left 1)
    have hpos : 0 < d_piltz k 1 := by
      rw [hconv]
      apply Finset.card_pos.2
      exact ⟨fun _ => 1, (memE _ _ le_rfl _).2 (by simp)⟩
    simp only [mul_one] at h
    have : d_piltz k 1 * 1 = d_piltz k 1 * d_piltz k 1 := by rw [mul_one]; exact h
    exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
  refine ⟨fun k a b _ ha hb => hle k a b ha hb, ?_⟩
  intro A d hd hA1 hAm hAb f_d
  have hd0 : d ≠ 0 := by omega
  let g : ℕ → ℕ := fun m => (d.primeFactors).prod (fun p => p ^ (m.factorization p))
  have hgm : ∀ m, m ≠ 0 → (m.primeFactors.filter (fun p => p ∣ d)).prod
      (fun p => p ^ (m.factorization p)) = g m := by
    intro m hm
    apply Finset.prod_subset
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact Nat.mem_primeFactors.2 ⟨hp.1.1, hp.2, hd0⟩
    · intro p hp hpn
      have : p ∉ m.primeFactors := by
        intro h
        exact hpn (Finset.mem_filter.2 ⟨h, Nat.dvd_of_mem_primeFactors hp⟩)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
      rw [this, pow_zero]
  have hf : ∀ m, 1 ≤ m → f_d m = (d_piltz 3 (g m) : ℝ) * |A (m / g m)| := by
    intro m hm
    simp only [f_d]
    rw [Finset.filter_congr_decidable, hgm m (by omega)]
  have hg1 : g 1 = 1 := by simp [g]
  have hgmul : ∀ m n, m ≠ 0 → n ≠ 0 → g (m * n) = g m * g n := by
    intro m n hm hn
    simp only [g]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add]
  have hgd : g d = d := by
    simp only [g]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hgdvd : ∀ m, m ≠ 0 → g m ∣ m := by
    intro m hm
    have e1 : g m = (d.primeFactors ∩ m.primeFactors).prod (fun p => p ^ (m.factorization p)) := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro p _ hpn
      have : p ∉ m.primeFactors := by
        intro h
        exact hpn (Finset.mem_inter.2 ⟨by assumption, h⟩)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
      rw [this, pow_zero]
    rw [e1]
    calc _ ∣ (m.primeFactors).prod (fun p => p ^ (m.factorization p)) :=
          Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
      _ = m := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hm
  have hgcop : ∀ m, m ≠ 0 → Nat.Coprime (g m) (m / g m) := by
    intro m hm
    apply Nat.coprime_of_dvd
    intro q hq hqg hqm
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hqg
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)
    subst hqeq
    have h1 : q ^ (m.factorization q) ∣ g m := Finset.dvd_prod_of_mem _ hp
    have h2 : q ^ (m.factorization q) * q ∣ g m * (m / g m) := mul_dvd_mul h1 hqm
    rw [Nat.mul_div_cancel' (hgdvd m hm), ← pow_succ] at h2
    exact Nat.pow_succ_factorization_not_dvd hm hq h2
  have hgpos : ∀ m, m ≠ 0 → 1 ≤ g m := fun m hm =>
    Nat.one_le_iff_ne_zero.2 (fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hgdvd m hm)))
  have hqpos : ∀ m, m ≠ 0 → 1 ≤ m / g m := fun m hm =>
    Nat.div_pos (Nat.le_of_dvd (by omega) (hgdvd m hm)) (hgpos m hm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf 1 le_rfl, hg1, hone 3, Nat.div_one, hA1]
    simp
  · intro u v hu hv huv
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    rw [hf _ (Nat.one_le_iff_ne_zero.2 (by positivity)), hf u hu, hf v hv, hgmul u v hu0 hv0,
      ← Nat.div_mul_div_comm (hgdvd u hu0) (hgdvd v hv0)]
    have c1 : Nat.Coprime (g u) (g v) :=
      Nat.Coprime.coprime_dvd_left (hgdvd u hu0) (Nat.Coprime.coprime_dvd_right (hgdvd v hv0) huv)
    have c2 : Nat.Coprime (u / g u) (v / g v) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (hgdvd u hu0))
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (hgdvd v hv0)) huv)
    rw [hmul 3 _ _ (hgpos u hu0) (hgpos v hv0) c1, hAm _ _ (hqpos u hu0) (hqpos v hv0) c2, abs_mul]
    push_cast
    ring
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    rw [hf m hm]
    refine ⟨by positivity, ?_⟩
    have e : d_piltz 3 m = d_piltz 3 (g m) * d_piltz 3 (m / g m) := by
      rw [← hmul 3 _ _ (hgpos m hm0) (hqpos m hm0) (hgcop m hm0), Nat.mul_div_cancel' (hgdvd m hm0)]
    rw [e]
    push_cast
    exact mul_le_mul_of_nonneg_left (hAb _ (hqpos m hm0)) (by positivity)
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    have hdm0 : d * m ≠ 0 := by positivity
    rw [hf m hm]
    have e1 : d * m = g (d * m) * (d * m / g (d * m)) := (Nat.mul_div_cancel' (hgdvd _ hdm0)).symm
    have e2 : g (d * m) = d * g m := by rw [hgmul d m hd0 hm0, hgd]
    have e3 : d * m / g (d * m) = m / g m := by
      rw [e2, Nat.mul_div_mul_left _ _ (by omega)]
    rw [e1, hAm _ _ (hgpos _ hdm0) (hqpos _ hdm0) (hgcop _ hdm0), abs_mul, e3, e2]
    have h1 : |A (d * g m)| ≤ (d_piltz 3 d : ℝ) * d_piltz 3 (g m) := by
      refine (hAb _ (Nat.one_le_iff_ne_zero.2 (by have := hgpos m hm0; positivity))).trans ?_
      exact_mod_cast hle 3 d (g m) hd (hgpos m hm0)
    calc |A (d * g m)| * |A (m / g m)| ≤ ((d_piltz 3 d : ℝ) * d_piltz 3 (g m)) * |A (m / g m)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
