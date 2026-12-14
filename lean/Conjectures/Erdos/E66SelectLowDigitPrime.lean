import Mathlib

private theorem digit_diff (a b p h : ℕ) (he : a % p = b % p) :
    (a : ℤ) - b = p * (((a / p % h : ℕ) : ℤ) - (b / p % h : ℕ)) +
      ((p * h : ℕ) : ℤ) * (((a / (p * h) : ℕ) : ℤ) - (b / (p * h) : ℕ)) := by
  have expand (x : ℕ) : (x : ℤ) = ((x % p : ℕ) : ℤ) + p * ((x / p % h : ℕ) : ℤ)
      + ((p * h : ℕ) : ℤ) * ((x / (p * h) : ℕ) : ℤ) := by
    rw [← Nat.div_div_eq_div_mul]
    exact_mod_cast (show x = x % p + p * (x / p % h) + p * h * (x / p / h) by
      rw [mul_assoc p h, add_assoc, ← mul_add, Nat.mod_add_div, Nat.mod_add_div])
  have ha := expand a
  rw [he] at ha
  linear_combination ha - expand b

private theorem lag_card (N p h d : ℕ) (hh : 0 < h) (A : Finset ℤ)
    (ha : ∀ z ∈ A, z ≠ 0 ∧ ∃ a b : ℕ, a < N ∧ b < N ∧ z = (a : ℤ) - b ∧
      (∀ i : Fin d, ((a / (p * h) ^ i.val : ℕ) : ZMod p) =
        ((b / (p * h) ^ i.val : ℕ) : ZMod p))) :
    A.card ≤ (2 * h - 1) ^ d * (2 * ((N - 1) / (p * h) ^ d) + 1) - 1 := by
  classical
  let q := p * h
  let D := (N - 1) / q ^ d
  let I := Finset.Icc (1 - (h : ℤ)) ((h : ℤ) - 1)
  let J := Finset.Icc (-(D : ℤ)) (D : ℤ)
  let C := (Fintype.piFinset (fun _ : Fin d => I)) ×ˢ J
  let evalCode := fun v : (Fin d → ℤ) × ℤ =>
    (∑ i : Fin d, (q : ℤ) ^ i.val * ((p : ℤ) * v.1 i)) + (q : ℤ) ^ d * v.2
  have hIC : I.card = 2 * h - 1 := by unfold I; rw [Int.card_Icc]; omega
  have hJC : J.card = 2 * D + 1 := by unfold J; rw [Int.card_Icc]; omega
  have hC : C.card = (2 * h - 1) ^ d * (2 * D + 1) := by
    simp only [C, Finset.card_product, Fintype.card_piFinset, hIC, hJC,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hzero : 0 ∈ C.image evalCode := by
    refine Finset.mem_image.mpr ⟨(fun _ => 0, 0), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
    · intro i
      apply Finset.mem_Icc.mpr
      dsimp
      omega
    · dsimp
      omega
    · simp [evalCode]
  have hs : A ⊆ (C.image evalCode).erase 0 := by
    intro z hz
    obtain ⟨hne, a, b, h₁, h₂, rfl, he⟩ := ha z hz
    let F := fun i : ℕ => ((a / q ^ i : ℕ) : ℤ) - (b / q ^ i : ℕ)
    let V := fun i : ℕ => ((a / q ^ i / p % h : ℕ) : ℤ) - (b / q ^ i / p % h : ℕ)
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr
      ⟨(fun i => V i.val, F d), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩⟩
    · intro i
      apply Finset.mem_Icc.mpr
      dsimp only [V]
      have := Nat.mod_lt (a / q ^ i.val / p) hh
      have := Nat.mod_lt (b / q ^ i.val / p) hh
      omega
    · apply Finset.mem_Icc.mpr
      dsimp only [F, D]
      have h₃ := Nat.div_le_div_right (c := q ^ d) (show a ≤ N - 1 by omega)
      have h₄ := Nat.div_le_div_right (c := q ^ d) (show b ≤ N - 1 by omega)
      have ha₀ : 0 ≤ ((a / q ^ d : ℕ) : ℤ) := Int.natCast_nonneg _
      have hb₀ : 0 ≤ ((b / q ^ d : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
    · let G := fun i : ℕ => (q : ℤ) ^ i * F i
      change (∑ i : Fin d, (q : ℤ) ^ i.val * ((p : ℤ) * V i.val)) + G d = _
      rw [Fin.sum_univ_eq_sum_range (fun i => (q : ℤ) ^ i * ((p : ℤ) * V i))]
      have step (i : ℕ) (hi : i ∈ Finset.range d) :
          (q : ℤ) ^ i * ((p : ℤ) * V i) = G i - G (i + 1) := by
        have hm : a / q ^ i % p = b / q ^ i % p :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (he ⟨i, Finset.mem_range.mp hi⟩)
        have hd : F i = (p : ℤ) * V i + (q : ℤ) * F (i + 1) := by
          dsimp only [F, V]
          rw [pow_succ, ← Nat.div_div_eq_div_mul a (q ^ i) q, ← Nat.div_div_eq_div_mul b (q ^ i) q]
          exact digit_diff _ _ p h hm
        dsimp only [G]
        rw [pow_succ, hd]
        ring
      rw [Finset.sum_congr rfl step, Finset.sum_range_sub', sub_add_cancel]
      simp [G, F]
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hzero] at h
  exact h.trans (Nat.sub_le_sub_right (Finset.card_image_le.trans hC.le) _)

private theorem prime_budget (N P ρ : ℕ) (ps : Finset ℕ) (n : ℕ)
    (hn : n ≠ 0) (hN : n < N) (hP : 2 ≤ P) (hcap : N ≤ P ^ (ρ + 1))
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ P ≤ p ∧ p ∣ n) : ps.card ≤ ρ := by
  have hsub : ps ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨h₁, _, h₂⟩ := hps p hp
    exact Nat.mem_primeFactors.mpr ⟨h₁, h₂, hn⟩
  have hd := (Finset.prod_dvd_prod_of_subset ps n.primeFactors (fun p => p) hsub).trans
    (Nat.prod_primeFactors_dvd n)
  have hle : P ^ ps.card ≤ ∏ p ∈ ps, p := by
    simpa using (Finset.prod_le_prod (s := ps) (f := fun _ => P) (g := fun p => p)
      (fun p hp => (hps p hp).2.1))
  by_contra! hc
  exact hN.not_ge (hcap.trans ((Nat.pow_le_pow_right (by omega) hc).trans
    (hle.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd))))

private theorem incidence_bound (ps : Finset ℕ) (D : Finset ℤ)
    (A : ℕ → Finset ℤ) (w : ℤ → ℕ) (L R : ℕ → ℕ) (ρ : ℕ)
    (hR : ∀ p ∈ ps, R p ≤ ∑ z ∈ D, if z ∈ A p then w z else 0)
    (hL : ∀ p ∈ ps, (A p).card ≤ L p)
    (hρ : ∀ z ∈ D, (ps.filter (fun p => z ∈ A p)).card ≤ ρ) :
    (∑ p ∈ ps, R p) ^ 2 ≤ ρ * (∑ p ∈ ps, L p) * (∑ z ∈ D, w z ^ 2) := by
  classical
  let c := fun z : ℤ => (ps.filter (fun p => z ∈ A p)).card
  have hcs : (∑ z ∈ D, c z) ≤ ∑ p ∈ ps, L p := by
    unfold c
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [← Finset.card_filter]
    exact (Finset.card_le_card (show D.filter (fun z => z ∈ A p) ⊆ A p from
      fun _ h => (Finset.mem_filter.mp h).2)).trans (hL p hp)
  have hcsq : (∑ z ∈ D, c z ^ 2) ≤ ρ * ∑ p ∈ ps, L p := by
    apply le_trans _ (Nat.mul_le_mul_left ρ hcs)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => by rw [sq]; exact Nat.mul_le_mul_right _ (hρ z hz)
  have hsum : (∑ p ∈ ps, R p) ≤ ∑ z ∈ D, c z * w z := by
    apply (Finset.sum_le_sum hR).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact (Nat.pow_le_pow_left hsum 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq D c w).trans
    (Nat.mul_le_mul_right _ hcsq))


theorem Conjectures.Erdos.E66SelectLowDigitPrime : (by
  classical
  exact ∀ (N h d P ρ : ℕ) (U primes : Finset ℕ),
    let low := fun (p a : ℕ) (i : Fin d) =>
      ((a / (p * h) ^ i.val : ℕ) : ZMod p)
    let repeated := fun (V : Finset ℕ) (p : ℕ) =>
      V.filter (fun a => ∃ b ∈ V, b ≠ a ∧ low p b = low p a)
    let ordered := (U.product U).filter (fun ab => ab.1 ≠ ab.2)
    let lag := fun (ab : ℕ × ℕ) => (ab.1 : ℤ) - (ab.2 : ℤ)
    let energy := ∑ z ∈ ordered.image lag,
      ((ordered.filter (fun ab => lag ab = z)).card) ^ 2
    let lagBound := fun (p : ℕ) =>
      (2 * h - 1) ^ d * (2 * ((N - 1) / (p * h) ^ d) + 1) - 1
    0 < N → 0 < h → 0 < d → 2 ≤ P → N ≤ P ^ (ρ + 1) →
    U ⊆ Finset.range N → primes.Nonempty →
    (∀ p ∈ primes, Nat.Prime p ∧ P ≤ p) →
    ∃ p ∈ primes, ∀ V : Finset ℕ, V ⊆ U →
      primes.card ^ 2 * (repeated V p).card ^ 2 ≤ ρ * (primes.sum lagBound) * energy) := by
  classical
  intro N h d P ρ U primes low repeated ordered lag energy lagBound hN hh hd hP hcap hU hps hprop
  let D := ordered.image lag
  let w := fun z : ℤ => (ordered.filter (fun ab => lag ab = z)).card
  let E := fun p : ℕ => ordered.filter (fun ab => low p ab.1 = low p ab.2)
  let A := fun p : ℕ => (E p).image lag
  let R := fun p : ℕ => (repeated U p).card
  have order_info (ab : ℕ × ℕ) (hab : ab ∈ ordered) :
      ab.1 < N ∧ ab.2 < N ∧ ab.1 ≠ ab.2 := by
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨Finset.mem_range.mp (hU ha), Finset.mem_range.mp (hU hb), hne⟩
  have hR (p : ℕ) (_ : p ∈ primes) :
      R p ≤ ∑ z ∈ D, if z ∈ A p then w z else 0 := by
    have h₁ : R p ≤ (E p).card := by
      apply Finset.card_le_card_of_surjOn Prod.fst
      intro a ha
      obtain ⟨hau, b, hb, hne, he⟩ := Finset.mem_filter.mp ha
      exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hau, hb⟩, hne.symm⟩, he.symm⟩, rfl⟩
    have h₂ : Set.MapsTo lag ↑(E p) ↑D := by
      intro ab hab
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hab).1
    apply h₁.trans
    rw [Finset.card_eq_sum_card_fiberwise h₂]
    apply Finset.sum_le_sum
    intro z hz
    split_ifs with hmem
    · apply Finset.card_le_card
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hb⟩
    · have hemp : (E p).filter (fun ab => lag ab = z) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ab hab
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hab
        exact hmem (Finset.mem_image.mpr ⟨ab, ha, hb⟩)
      simp [hemp]
  have hL (p : ℕ) (_ : p ∈ primes) : (A p).card ≤ lagBound p := by
    apply lag_card N p h d hh
    intro z hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb,hne⟩ := order_info _ hm
    refine ⟨?_, a, b, ha, hb, rfl, fun i => congrFun he i⟩
    change (a : ℤ) - b ≠ 0
    change a ≠ b at hne
    omega
  have hρ (z : ℤ) (hz : z ∈ D) :
      (primes.filter (fun p => z ∈ A p)).card ≤ ρ := by
    have hbnd : z.natAbs ≠ 0 ∧ z.natAbs < N := by
      obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp hz
      have hinfo : a < N ∧ b < N ∧ a ≠ b := order_info _ hm
      dsimp only [lag]
      omega
    apply prime_budget N P ρ _ z.natAbs hbnd.1 hbnd.2 hP hcap
    intro p hp
    obtain ⟨hp', hz'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := hprop p hp'
    refine ⟨h₁,h₂,Int.natCast_dvd.mp ?_⟩
    obtain ⟨⟨a,b⟩, he, rfl⟩ := Finset.mem_image.mp hz'
    have hc := congrFun (Finset.mem_filter.mp he).2 (⟨0,hd⟩ : Fin d)
    have heq : (a : ZMod p) = (b : ZMod p) := by simpa [low] using hc
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [lag, Int.cast_sub, Int.cast_natCast, heq, sub_self]
  have total := incidence_bound primes D A w lagBound R ρ hR hL hρ
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image primes R hps
  refine ⟨p,hp,?_⟩
  intro V hV
  have hs : repeated V p ⊆ repeated U p := by
    intro a ha
    obtain ⟨ha', b, hb, hne, he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hV ha', b, hV hb, hne, he⟩
  have hsum : primes.card * (repeated V p).card ≤ ∑ r ∈ primes, R r := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.sum_le_sum (s := primes) (f := fun _ => (repeated V p).card) (g := R)
        (fun r hr => (Finset.card_le_card hs).trans (hmin r hr)))
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hsum 2).trans total
