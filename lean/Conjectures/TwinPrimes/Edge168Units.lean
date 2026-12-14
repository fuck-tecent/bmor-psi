import Mathlib

theorem Conjectures.TwinPrimes.Edge168Units : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (ψ : ZMod p → ℂ),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    let U := (Finset.univ : Finset (ZMod p)).erase 0
    let K := fun z : ZMod p => (∑ a ∈ U, ∑ b ∈ U, ψ (a+b+z/(a*b))) / (p : ℂ)
    let C := fun A B : ZMod p => ∑ h ∈ U, K (A*h) * star (K (B*h))
    ∀ A B : ZMod p, A ≠ 0 → B ≠ 0 → C A B = (if A = B then (p : ℂ) else 0) - (1 + 1 / (p : ℂ) + 1 / (p : ℂ)^2)) := by
  classical
  intro p hp ψ hψ0 hψadd ⟨a₀, ha₀⟩ U K C A B hA hB
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hψ_pow : ∀ (n : ℕ) (x : ZMod p), ψ (n • x) = (ψ x) ^ n := by
    intro n x
    induction n with
    | zero => simp [hψ0]
    | succ n ih => rw [succ_nsmul, hψadd, ih, pow_succ]
  have hψ_star : ∀ x : ZMod p, star (ψ x) = ψ (-x) := by
    intro x
    have hp1 : (ψ x) ^ p = 1 := by
      rw [← hψ_pow p x]
      have h0 : p • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [h0, hψ0]
    have hnorm : ‖ψ x‖ = 1 := by
      have hnp : ‖ψ x‖ ^ p = 1 := by rw [← norm_pow, hp1, norm_one]
      have hpos : 0 ≤ ‖ψ x‖ := norm_nonneg _
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖ψ x‖ ^ p < 1 ^ p := pow_lt_pow_left₀ hlt hpos hp.out.ne_zero
        simp at this; linarith
      · have : 1 ^ p < ‖ψ x‖ ^ p := pow_lt_pow_left₀ hgt (by norm_num) hp.out.ne_zero
        simp at this; linarith
    have hmul1 : ψ x * star (ψ x) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
    have hmul2 : ψ x * ψ (-x) = 1 := by rw [← hψadd, add_neg_cancel, hψ0]
    have hne : ψ x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul2; exact zero_ne_one hmul2
    exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
  have hsum_all : ∑ x : ZMod p, ψ x = 0 := by
    have hshift : ψ a₀ * (∑ x : ZMod p, ψ x) = ∑ x : ZMod p, ψ x := by
      rw [Finset.mul_sum]
      simp_rw [← hψadd]
      exact Equiv.sum_comp (Equiv.addLeft a₀) ψ
    have hmul : (ψ a₀ - 1) * (∑ x : ZMod p, ψ x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha₀)
  have hsum_U : ∑ a ∈ U, ψ a = -1 := by
    have h1 := Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ (0 : ZMod p))
    rw [hψ0, hsum_all] at h1
    linear_combination h1
  have horth : ∀ α : ZMod p, ∑ h ∈ U, ψ (α * h) = (if α = 0 then (p : ℂ) else 0) - 1 := by
    intro α
    by_cases hα : α = 0
    · subst hα
      simp only [zero_mul, hψ0, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp.out.pos]
      simp
    · simp only [hα, ↓reduceIte, zero_sub]
      have hbij : ∑ h ∈ U, ψ (α * h) = ∑ x ∈ U, ψ x := by
        refine Finset.sum_bij (fun h _ => α * h) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro h hh
          rw [Finset.mem_erase] at hh ⊢
          exact ⟨mul_ne_zero hα hh.1, Finset.mem_univ _⟩
        · intro h₁ _ h₂ _ heq; exact mul_left_cancel₀ hα heq
        · intro x hx
          rw [Finset.mem_erase] at hx
          refine ⟨α⁻¹ * x, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hα) hx.1, Finset.mem_univ _⟩, ?_⟩
          exact mul_inv_cancel_left₀ hα x
      rw [hbij, hsum_U]
  have hC_expand :
      C A B =
        (∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U,
          ψ (a + b - c - d) * ∑ h ∈ U, ψ ((A / (a * b) - B / (c * d)) * h)) / (p : ℂ) ^ 2 := by
    have hstar_K : ∀ z : ZMod p,
        star (K z) = (∑ c ∈ U, ∑ d ∈ U, ψ (-c - d - z / (c * d))) / (p : ℂ) := by
      intro z
      simp only [K, Complex.star_def, map_div₀, map_sum, Complex.conj_natCast]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      rw [← Complex.star_def, hψ_star]
      congr 1; ring
    simp only [C, hstar_K, K, div_mul_div_comm, ← sq, ← Finset.sum_div]
    congr 1
    have hinner : ∀ h ∈ U,
        (∑ a ∈ U, ∑ b ∈ U, ψ (a + b + A * h / (a * b))) *
          (∑ c ∈ U, ∑ d ∈ U, ψ (-c - d - B * h / (c * d))) =
        ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U,
          ψ (a + b - c - d) * ψ ((A / (a * b) - B / (c * d)) * h) := by
      intro h _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← hψadd, ← hψadd]
      congr 1; ring
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  rw [hC_expand]
  simp_rw [horth, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hpart2 : ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, ψ (a + b - c - d) = 1 := by
    have hneg : ∑ x ∈ U, ψ (-x) = -1 := by
      have hbij : ∑ x ∈ U, ψ (-x) = ∑ y ∈ U, ψ y := by
        refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx; rw [Finset.mem_erase] at hx ⊢; exact ⟨neg_ne_zero.mpr hx.1, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact neg_inj.mp h
        · intro y hy; rw [Finset.mem_erase] at hy; exact ⟨-y, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hy.1, Finset.mem_univ _⟩, neg_neg y⟩
      rw [hbij, hsum_U]
    have hrew : ∀ a b c d : ZMod p, ψ (a + b - c - d) = ψ a * ψ b * ψ (-c) * ψ (-d) := by
      intro a b c d
      rw [show a + b - c - d = ((a + b) + (-c)) + (-d) by ring, hψadd, hψadd, hψadd]
    simp_rw [hrew]
    have h1 : ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, ψ a * ψ b * ψ (-c) * ψ (-d) =
        (∑ a ∈ U, ψ a) * (∑ b ∈ U, ψ b) * (∑ c ∈ U, ψ (-c)) * (∑ d ∈ U, ψ (-d)) := by
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
    rw [h1, hsum_U, hneg]; ring
  have hpart1 :
      ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U,
        ψ (a + b - c - d) * (if A / (a * b) - B / (c * d) = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ∑ u ∈ U,
        ((if 1 - (B / A) * u = 0 then (p : ℂ) else 0) - 1) *
          ((if u - 1 = 0 then (p : ℂ) else 0) - 1) := by
    have hcollapse :
        ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U,
          ψ (a + b - c - d) * (if A / (a * b) - B / (c * d) = 0 then (p : ℂ) else 0) =
        (p : ℂ) * ∑ a ∈ U, ∑ c ∈ U, ∑ b ∈ U, ψ (a + b - c - (B / A) * (a * b) / c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb).1
      let d₀ : ZMod p := (B / A) * (a * b) / c
      have hd₀_mem : d₀ ∈ U := Finset.mem_erase.mpr
        ⟨div_ne_zero (mul_ne_zero (div_ne_zero hB hA) (mul_ne_zero ha_ne hb_ne)) hc_ne, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single d₀]
      · have hcond : A / (a * b) - B / (c * d₀) = 0 := by
          simp only [d₀]
          field_simp [ha_ne, hb_ne, hc_ne, hA, hB]
          ring
        rw [if_pos hcond]; ring
      · intro d hd hne
        have hd_ne : d ≠ 0 := (Finset.mem_erase.mp hd).1
        have hcond : A / (a * b) - B / (c * d) ≠ 0 := by
          intro h0
          apply hne
          have h1 : A / (a * b) = B / (c * d) := sub_eq_zero.mp h0
          have h2 : A * (c * d) = B * (a * b) := by
            have := congrArg (fun x => x * (a * b) * (c * d)) h1
            field_simp [ha_ne, hb_ne, hc_ne, hd_ne] at this
            linear_combination this
          simp only [d₀]
          field_simp [hA, hc_ne]
          linear_combination h2
        rw [if_neg hcond, mul_zero]
      · intro hnot; exact absurd hd₀_mem hnot
    rw [hcollapse]
    congr 1
    have hchange :
        ∑ a ∈ U, ∑ c ∈ U, ∑ b ∈ U, ψ (a + b - c - (B / A) * (a * b) / c) =
        ∑ a ∈ U, ∑ c ∈ U, ∑ u ∈ U, ψ ((1 - (B / A) * u) * a) * ψ ((u - 1) * c) := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c hc => ?_))
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      refine Finset.sum_bij (fun b _ => b / c) ?_ ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_erase] at hb ⊢
        exact ⟨div_ne_zero hb.1 hc_ne, Finset.mem_univ _⟩
      · intro b₁ _ b₂ _ heq; exact (div_left_inj' hc_ne).mp heq
      · intro u hu
        rw [Finset.mem_erase] at hu
        exact ⟨u * c, Finset.mem_erase.mpr ⟨mul_ne_zero hu.1 hc_ne, Finset.mem_univ _⟩, mul_div_cancel_right₀ u hc_ne⟩
      · intro b _
        rw [← hψadd]
        congr 1
        field_simp [hc_ne]
        ring
    rw [hchange]
    have hswap :
        ∑ a ∈ U, ∑ c ∈ U, ∑ u ∈ U, ψ ((1 - (B / A) * u) * a) * ψ ((u - 1) * c) =
        ∑ u ∈ U, (∑ a ∈ U, ψ ((1 - (B / A) * u) * a)) * (∑ c ∈ U, ψ ((u - 1) * c)) := by
      trans ∑ a ∈ U, ∑ u ∈ U, ∑ c ∈ U, ψ ((1 - (B / A) * u) * a) * ψ ((u - 1) * c)
      · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [horth, horth]
  rw [hpart1, hpart2, sub_div]
  have hu_eval :
      ∑ u ∈ U,
        ((if 1 - (B / A) * u = 0 then (p : ℂ) else 0) - 1) *
          ((if u - 1 = 0 then (p : ℂ) else 0) - 1) =
      (if A = B then (p : ℂ) ^ 2 else 0) - (p : ℂ) - 1 := by
    have h1_mem : (1 : ZMod p) ∈ U := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    have hUcard : (U.card : ℂ) = (p : ℂ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp.out.pos]
      simp
    by_cases hAB : A = B
    · subst hAB
      rw [if_pos rfl, ← Finset.add_sum_erase _ _ h1_mem]
      have h1val :
          ((if 1 - (A / A) * (1 : ZMod p) = 0 then (p : ℂ) else 0) - 1) *
            ((if (1 : ZMod p) - 1 = 0 then (p : ℂ) else 0) - 1) = ((p : ℂ) - 1) ^ 2 := by
        rw [div_self hA, mul_one, sub_self, if_pos rfl, sq]
      have hrest :
          ∑ u ∈ U.erase 1,
            ((if 1 - (A / A) * u = 0 then (p : ℂ) else 0) - 1) *
              ((if u - 1 = 0 then (p : ℂ) else 0) - 1) = (p : ℂ) - 2 := by
        have hterm : ∀ u ∈ U.erase 1,
            ((if 1 - (A / A) * u = 0 then (p : ℂ) else 0) - 1) *
              ((if u - 1 = 0 then (p : ℂ) else 0) - 1) = 1 := by
          intro u hu
          have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
          rw [div_self hA, one_mul, if_neg (sub_ne_zero.mpr hu1.symm), if_neg (sub_ne_zero.mpr hu1)]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem h1_mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨1, h1_mem⟩), hUcard]
        norm_num
        ring
      rw [h1val, hrest]; ring
    · rw [if_neg hAB, ← Finset.add_sum_erase _ _ h1_mem]
      let u₀ : ZMod p := A / B
      have hu₀_ne1 : u₀ ≠ 1 := by
        intro h; apply hAB; exact (div_eq_one_iff_eq hB).mp h
      have hu₀_mem : u₀ ∈ U.erase 1 := Finset.mem_erase.mpr
        ⟨hu₀_ne1, Finset.mem_erase.mpr ⟨div_ne_zero hA hB, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hu₀_mem]
      have h1val :
          ((if 1 - (B / A) * (1 : ZMod p) = 0 then (p : ℂ) else 0) - 1) *
            ((if (1 : ZMod p) - 1 = 0 then (p : ℂ) else 0) - 1) = -((p : ℂ) - 1) := by
        have hne0 : 1 - (B / A) * (1 : ZMod p) ≠ 0 := by
          rw [mul_one]; intro h0; apply hAB; exact ((div_eq_one_iff_eq hA).mp (sub_eq_zero.mp h0).symm).symm
        rw [if_neg hne0, sub_self, if_pos rfl]; ring
      have hu0val :
          ((if 1 - (B / A) * u₀ = 0 then (p : ℂ) else 0) - 1) *
            ((if u₀ - 1 = 0 then (p : ℂ) else 0) - 1) = -((p : ℂ) - 1) := by
        have heq0 : 1 - (B / A) * u₀ = 0 := by
          simp only [u₀]; field_simp [hA, hB]; ring
        rw [if_pos heq0, if_neg (sub_ne_zero.mpr hu₀_ne1)]; ring
      have hrest :
          ∑ u ∈ (U.erase 1).erase u₀,
            ((if 1 - (B / A) * u = 0 then (p : ℂ) else 0) - 1) *
              ((if u - 1 = 0 then (p : ℂ) else 0) - 1) = (p : ℂ) - 3 := by
        have hterm : ∀ u ∈ (U.erase 1).erase u₀,
            ((if 1 - (B / A) * u = 0 then (p : ℂ) else 0) - 1) *
              ((if u - 1 = 0 then (p : ℂ) else 0) - 1) = 1 := by
          intro u hu
          rw [Finset.mem_erase, Finset.mem_erase] at hu
          have hne0 : 1 - (B / A) * u ≠ 0 := by
            intro h0; apply hu.1
            have h1 : (B / A) * u = 1 := (sub_eq_zero.mp h0).symm
            simp only [u₀]; field_simp [hA, hB] at h1 ⊢; linear_combination h1
          rw [if_neg hne0, if_neg (sub_ne_zero.mpr hu.2.1)]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hu₀_mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨u₀, hu₀_mem⟩),
          Finset.card_erase_of_mem h1_mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨1, h1_mem⟩), hUcard]
        norm_num
        ring
      rw [h1val, hu0val, hrest]; ring
  rw [hu_eval]
  split_ifs <;> field_simp [hp_ne] <;> ring
