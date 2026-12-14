import Mathlib

theorem Conjectures.GoldbachOther.ShortInterval : (by
  classical
  exact ∀ (n : ℕ) (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    let ρ : ℕ → ℕ := fun q => ((Finset.range q).filter (fun a => Nat.ModEq q n (2 * a ^ 2))).card
    let W : ℕ := ∏ q ∈ S, q
    let U : ℕ := ∏ q ∈ S, (q - ρ q)
    ∀ A : ℕ,
      let T := ((Finset.Icc 1 A).filter (fun a => ∀ q ∈ S, ¬ Nat.ModEq q n (2 * a ^ 2))).card
      |(W : ℤ) * T - (A : ℤ) * U| ≤ (W : ℤ) * ((∏ q ∈ S, (1 + (ρ q : ℤ))) - 1)) := by
  classical
  intro n S hS ρ W U A T
  let bad (q a : ℕ) : Prop := Nat.ModEq q n (2 * a ^ 2)
  have bad_congr : ∀ {q a b : ℕ}, Nat.ModEq q a b → (bad q a ↔ bad q b) := by
    intro q a b hab
    constructor
    · intro h; exact h.trans ((hab.pow 2).mul_left 2)
    · intro h; exact h.trans ((hab.symm.pow 2).mul_left 2)
  let Q (D : Finset ℕ) : ℕ := ∏ q ∈ D, q
  let R (D : Finset ℕ) : ℕ := ∏ q ∈ D, ρ q
  let roots (D : Finset ℕ) : Finset ℕ := (Finset.range (Q D)).filter (fun a => ∀ q ∈ D, bad q a)
  have hQ_pos : ∀ D ⊆ S, 0 < Q D := fun D hD =>
    Finset.prod_pos (fun q hq => (hS q (hD hq)).1.pos)
  -- CRT: cardinality of roots in [0, Q D) is R D
  have card_roots : ∀ D ⊆ S, (roots D).card = R D := by
    intro D hD
    induction D using Finset.induction_on with
    | empty =>
      simp [roots, Q, R]
    | @insert p D' hp ih =>
      have hD' : D' ⊆ S := fun q hq => hD (Finset.mem_insert_of_mem hq)
      have hpp : Nat.Prime p := (hS p (hD (Finset.mem_insert_self p D'))).1
      have hQD'_pos : 0 < Q D' := hQ_pos D' hD'
      have hco : Nat.Coprime p (Q D') := Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hpp (hS q (hD' hq)).1).mpr (fun eq => hp (eq.symm ▸ hq)))
      have hQins : Q (insert p D') = p * Q D' := Finset.prod_insert hp
      let Rp := (Finset.range p).filter (bad p)
      have hbij : (roots (insert p D')).card = (Rp ×ˢ roots D').card := by
        refine Finset.card_bij (fun a _ => (a % p, a % Q D')) ?_ ?_ ?_
        · intro a ha
          obtain ⟨ha_lt, ha_bad⟩ := Finset.mem_filter.mp ha
          apply Finset.mem_product.mpr
          constructor
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpp.pos),
              (bad_congr (Nat.mod_modEq a p)).mpr (ha_bad p (Finset.mem_insert_self p D'))⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQD'_pos), ?_⟩
            intro q hq
            have hdvd : q ∣ Q D' := Finset.dvd_prod_of_mem id hq
            exact (bad_congr (Nat.ModEq.of_dvd hdvd (Nat.mod_modEq a (Q D')))).mpr
              (ha_bad q (Finset.mem_insert_of_mem hq))
        · intro a ha b hb heq
          have la : a < p * Q D' := hQins ▸ Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have lb : b < p * Q D' := hQins ▸ Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          have h1 : Nat.ModEq p a b := congrArg Prod.fst heq
          have h2 : Nat.ModEq (Q D') a b := congrArg Prod.snd heq
          have ca := Nat.chineseRemainder_modEq_unique hco h1 h2
          have cb := Nat.chineseRemainder_modEq_unique hco (Nat.ModEq.refl b) (Nat.ModEq.refl b)
          exact (ca.trans cb.symm).eq_of_lt_of_lt la lb
        · rintro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          obtain ⟨al, af⟩ := Finset.mem_filter.mp ha
          obtain ⟨bl, bf⟩ := Finset.mem_filter.mp hb
          let c := Nat.chineseRemainder hco a b
          have ca : Nat.ModEq p c.val a := c.property.1
          have cb : Nat.ModEq (Q D') c.val b := c.property.2
          refine ⟨c.val, Finset.mem_filter.mpr ⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
          · rw [Finset.mem_range, hQins]
            exact Nat.chineseRemainder_lt_mul hco a b hpp.ne_zero hQD'_pos.ne'
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact (bad_congr ca).mpr af
            · have hdvd : q ∣ Q D' := Finset.dvd_prod_of_mem id hq'
              exact (bad_congr (Nat.ModEq.of_dvd hdvd cb)).mpr (bf q hq')
          · exact ((Nat.mod_modEq c.val p).trans ca).eq_of_lt_of_lt
              (Nat.mod_lt _ hpp.pos) (Finset.mem_range.mp al)
          · exact ((Nat.mod_modEq c.val (Q D')).trans cb).eq_of_lt_of_lt
              (Nat.mod_lt _ hQD'_pos) (Finset.mem_range.mp bl)
      rw [hbij, Finset.card_product, ih hD']
      change ρ p * R D' = R (insert p D')
      exact (Finset.prod_insert hp).symm
  -- Each full block Icc (k * Q D + 1) ((k + 1) * Q D) has exactly R D roots
  have card_block : ∀ D ⊆ S, ∀ k : ℕ,
      ((Finset.Icc (k * Q D + 1) ((k + 1) * Q D)).filter (fun a => ∀ q ∈ D, bad q a)).card = R D := by
    intro D hD k
    have hqpos : 0 < Q D := hQ_pos D hD
    rw [← card_roots D hD]
    refine Finset.card_bij (fun a _ => a % Q D) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_, habad⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hqpos), ?_⟩
      intro q hq
      have hdvd : q ∣ Q D := Finset.dvd_prod_of_mem id hq
      exact (bad_congr (Nat.ModEq.of_dvd hdvd (Nat.mod_modEq a (Q D)))).mpr (habad q hq)
    · intro a ha b hb heq
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hdiv : ∀ x, k * Q D + 1 ≤ x → x ≤ (k + 1) * Q D →
          x = if x % Q D = 0 then (k + 1) * Q D else k * Q D + x % Q D := by
        intro x hx1 hx2
        have hdm := Nat.div_add_mod x (Q D)
        by_cases h0 : x % Q D = 0
        · rw [ite_eq_left h0]
          rw [h0, add_zero] at hdm
          have hq1 : k < x / Q D := by nlinarith
          have hq2 : x / Q D ≤ k + 1 := by nlinarith
          have : x / Q D = k + 1 := by omega
          rw [this] at hdm; linarith
        · rw [ite_eq_right h0]
          have hmodlt : x % Q D < Q D := Nat.mod_lt x hqpos
          have hmodpos : 0 < x % Q D := Nat.pos_of_ne_zero h0
          have hq1 : k ≤ x / Q D := by nlinarith
          have hq2 : x / Q D < k + 1 := by nlinarith
          have : x / Q D = k := by omega
          rw [this] at hdm; linarith
      rw [hdiv a ha1 ha2, hdiv b hb1 hb2, heq]
    · intro x hx
      obtain ⟨hxlt, hxbad⟩ := Finset.mem_filter.mp hx
      have hxlt' : x < Q D := Finset.mem_range.mp hxlt
      by_cases hx0 : x = 0
      · refine ⟨(k + 1) * Q D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩, ?_⟩
        · intro q hq
          have hdvd : q ∣ Q D := Finset.dvd_prod_of_mem id hq
          have hmod : Nat.ModEq (Q D) ((k + 1) * Q D) x := by
            rw [hx0, Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod]
          exact (bad_congr (Nat.ModEq.of_dvd hdvd hmod)).mpr (hxbad q hq)
        · rw [hx0, Nat.mul_mod_left]
      · refine ⟨k * Q D + x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
        · intro q hq
          have hdvd : q ∣ Q D := Finset.dvd_prod_of_mem id hq
          have hmod : Nat.ModEq (Q D) (k * Q D + x) x := by
            rw [Nat.ModEq, Nat.mul_add_mod_self_right]
          exact (bad_congr (Nat.ModEq.of_dvd hdvd hmod)).mpr (hxbad q hq)
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxlt']
  -- Sum over m full blocks equals m * R D
  have card_full_blocks : ∀ D ⊆ S, ∀ m : ℕ,
      ((Finset.Icc 1 (m * Q D)).filter (fun a => ∀ q ∈ D, bad q a)).card = m * R D := by
    intro D hD m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 ((m + 1) * Q D) =
          Finset.Icc 1 (m * Q D) ∪ Finset.Icc (m * Q D + 1) ((m + 1) * Q D) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        have hqpos : 0 < Q D := hQ_pos D hD
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : x ≤ m * Q D
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by nlinarith⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Finset.Icc 1 (m * Q D)) (Finset.Icc (m * Q D + 1) ((m + 1) * Q D)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, card_block D hD m]
      ring
  -- Discrepancy bound for each D ⊆ S
  let cnt (D : Finset ℕ) : ℕ := ((Finset.Icc 1 A).filter (fun a => ∀ q ∈ D, bad q a)).card
  have disc_bound : ∀ D ⊆ S,
      |(Q D : ℤ) * (cnt D : ℤ) - (A : ℤ) * (R D : ℤ)| ≤ (Q D : ℤ) * (R D : ℤ) := by
    intro D hD
    have hqpos : 0 < Q D := hQ_pos D hD
    let m := A / Q D
    let r := A % Q D
    have hAr : A = m * Q D + r := by
      dsimp only [m, r]
      rw [mul_comm]
      exact (Nat.div_add_mod A (Q D)).symm
    have hrlt : r < Q D := Nat.mod_lt A hqpos
    have hsplit : Finset.Icc 1 A =
        Finset.Icc 1 (m * Q D) ∪ Finset.Icc (m * Q D + 1) A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hle : x ≤ m * Q D
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨by omega, h2⟩
    have hdisj : Disjoint (Finset.Icc 1 (m * Q D)) (Finset.Icc (m * Q D + 1) A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hcnt_eq : cnt D = m * R D + ((Finset.Icc (m * Q D + 1) A).filter (fun a => ∀ q ∈ D, bad q a)).card := by
      dsimp only [cnt]
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        card_full_blocks D hD m]
    have hrem_le : ((Finset.Icc (m * Q D + 1) A).filter (fun a => ∀ q ∈ D, bad q a)).card ≤ R D := by
      rw [← card_block D hD m]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, by nlinarith⟩
    have hlo : m * R D ≤ cnt D := by omega
    have hhi : cnt D ≤ (m + 1) * R D := by
      rw [hcnt_eq]; nlinarith
    have hloZ : (m : ℤ) * (R D : ℤ) ≤ (cnt D : ℤ) := by exact_mod_cast hlo
    have hhiZ : (cnt D : ℤ) ≤ ((m : ℤ) + 1) * (R D : ℤ) := by exact_mod_cast hhi
    have hAZ : (A : ℤ) = (m : ℤ) * (Q D : ℤ) + (r : ℤ) := by exact_mod_cast hAr
    have hqZ : (0 : ℤ) ≤ (Q D : ℤ) := Nat.cast_nonneg _
    have hrZ0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
    have hrZlt : (r : ℤ) < (Q D : ℤ) := by exact_mod_cast hrlt
    have hRZ : (0 : ℤ) ≤ (R D : ℤ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  -- Inclusion-exclusion for T
  have hT_ie : (T : ℤ) = ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card * (cnt D : ℤ) := by
    have hpt : ∀ a ∈ Finset.Icc 1 A,
        (if ∀ q ∈ S, ¬ bad q a then (1 : ℤ) else 0) =
        ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card * (if ∀ q ∈ D, bad q a then (1 : ℤ) else 0) := by
      intro a _
      have h1 : (if ∀ q ∈ S, ¬ bad q a then (1 : ℤ) else 0) =
          ∏ q ∈ S, (1 + (if bad q a then (-1 : ℤ) else 0)) := by
        by_cases hall : ∀ q ∈ S, ¬ bad q a
        · rw [ite_eq_left hall]
          symm
          apply Finset.prod_eq_one
          intro q hq
          rw [ite_eq_right (hall q hq), add_zero]
        · rw [ite_eq_right hall]
          push Not at hall
          rcases hall with ⟨q, hqS, hqbad⟩
          symm
          exact Finset.prod_eq_zero hqS (by rw [ite_eq_left hqbad]; ring)
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hDbad : ∀ q ∈ D, bad q a
      · rw [ite_eq_left hDbad, mul_one]
        calc ∏ q ∈ D, (if bad q a then (-1 : ℤ) else 0)
            = ∏ _q ∈ D, (-1 : ℤ) := Finset.prod_congr rfl fun q hq => ite_eq_left (hDbad q hq)
          _ = (-1 : ℤ) ^ D.card := Finset.prod_const _
      · rw [ite_eq_right hDbad, mul_zero]
        push Not at hDbad
        rcases hDbad with ⟨q, hqD, hqnbad⟩
        exact Finset.prod_eq_zero hqD (ite_eq_right hqnbad)
    have hTsum : (T : ℤ) = ∑ a ∈ Finset.Icc 1 A, (if ∀ q ∈ S, ¬ bad q a then (1 : ℤ) else 0) := by
      dsimp only [T]
      rw [Finset.sum_boole]
    rw [hTsum, Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [cnt]
    rw [Finset.sum_boole]
  -- Expand (U : ℤ) = ∑ D ⊆ S, (-1)^|D| * (∏_{q ∈ S \ D} q) * R D
  have hU_ie : (U : ℤ) = ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card * ((∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ)) := by
    have hρ_le : ∀ q : ℕ, ρ q ≤ q := fun q => by
      dsimp only [ρ]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hUcast : (U : ℤ) = ∏ q ∈ S, (-(ρ q : ℤ) + (q : ℤ)) := by
      dsimp only [U]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [Nat.cast_sub (hρ_le q)]
      ring
    rw [hUcast, Finset.prod_add]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hprodneg : (∏ q ∈ D, -(ρ q : ℤ)) = (-1 : ℤ) ^ D.card * (R D : ℤ) := by
      dsimp only [R]
      rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => by ring
    rw [hprodneg]
    ring
  -- Combine into difference sum
  have hdiff : (W : ℤ) * (T : ℤ) - (A : ℤ) * (U : ℤ) =
      ∑ D ∈ S.powerset.erase ∅,
        (-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ) - (A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ)) := by
    have hWT : (W : ℤ) * (T : ℤ) = ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ)) := by
      rw [hT_ie, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    have hAU : (A : ℤ) * (U : ℤ) =
        ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card * ((A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ)) := by
      rw [hU_ie, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hWT, hAU, ← Finset.sum_sub_distrib]
    have hsub : ∀ D ∈ S.powerset,
        (-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ)) -
          (-1 : ℤ) ^ D.card * ((A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ)) =
        (-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ) - (A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ)) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hsub]
    have hempty_mem : (∅ : Finset ℕ) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
    rw [← Finset.add_sum_erase _ _ hempty_mem]
    have hzero : (-1 : ℤ) ^ (∅ : Finset ℕ).card *
        ((W : ℤ) * (cnt ∅ : ℤ) - (A : ℤ) * (∏ q ∈ S \ ∅, (q : ℤ)) * (R ∅ : ℤ)) = 0 := by
      have hcnt0 : cnt ∅ = A := by
        dsimp only [cnt]
        simp
      simp [hcnt0, R, W]
      ring
    rw [hzero, zero_add]
  rw [hdiff]
  calc |∑ D ∈ S.powerset.erase ∅,
          (-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ) - (A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ))|
      ≤ ∑ D ∈ S.powerset.erase ∅,
          |(-1 : ℤ) ^ D.card * ((W : ℤ) * (cnt D : ℤ) - (A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ S.powerset.erase ∅, (W : ℤ) * (R D : ℤ) := by
        refine Finset.sum_le_sum fun D hDmem => ?_
        have hD : D ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hDmem)
        have hWsplit : (W : ℤ) = (∏ q ∈ S \ D, (q : ℤ)) * (Q D : ℤ) := by
          dsimp only [W, Q]
          rw [← Nat.cast_prod, ← Nat.cast_mul, Finset.prod_sdiff hD]
        have hcomp_nn : (0 : ℤ) ≤ ∏ q ∈ S \ D, (q : ℤ) :=
          Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hfact : (W : ℤ) * (cnt D : ℤ) - (A : ℤ) * (∏ q ∈ S \ D, (q : ℤ)) * (R D : ℤ) =
            (∏ q ∈ S \ D, (q : ℤ)) * ((Q D : ℤ) * (cnt D : ℤ) - (A : ℤ) * (R D : ℤ)) := by
          rw [hWsplit]; ring
        rw [hfact, abs_mul, abs_of_nonneg hcomp_nn, hWsplit, mul_assoc]
        exact mul_le_mul_of_nonneg_left (disc_bound D hD) hcomp_nn
    _ = (W : ℤ) * ((∏ q ∈ S, (1 + (ρ q : ℤ))) - 1) := by
        rw [← Finset.mul_sum]
        congr 1
        have hprod1 : (∏ q ∈ S, (1 + (ρ q : ℤ))) = ∑ D ∈ S.powerset, (R D : ℤ) := by
          rw [Finset.prod_one_add]
          refine Finset.sum_congr rfl fun D _ => ?_
          dsimp only [R]
          rw [Nat.cast_prod]
        have hempty_mem : (∅ : Finset ℕ) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
        rw [hprod1, ← Finset.add_sum_erase _ _ hempty_mem]
        simp [R]
