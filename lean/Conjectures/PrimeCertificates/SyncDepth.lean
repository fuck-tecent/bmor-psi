import Mathlib

theorem Conjectures.PrimeCertificates.SyncDepth : (by
  classical
  exact
    ∀ (r : ℕ) (d s : Fin r → ℕ), 1 ≤ r →
      (∀ i, 1 ≤ d i ∧ 1 ≤ s i ∧ s i ∣ d i) →
      let A := (Finset.univ : Finset ((i : Fin r) → Fin (d i))).filter
        (fun x => ∃ t : ℕ, ∀ i, Nat.ModEq (s i) (x i).val t)
      A.card = (Finset.univ.lcm s) * ∏ i : Fin r, d i / s i) := by
  classical
  intro r d s _ hds A
  set L : ℕ := Finset.univ.lcm s
  have hs_pos : ∀ i : Fin r, 0 < s i := fun i => (hds i).2.1
  have hmul : ∀ i : Fin r, s i * (d i / s i) = d i := fun i => Nat.mul_div_cancel' (hds i).2.2
  have hL_pos : 0 < L := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact (hs_pos i).ne' (by simpa using hi)
  let B : Finset (Fin L × ((i : Fin r) → Fin (d i / s i))) := Finset.univ
  have hB : B.card = L * ∏ i : Fin r, (d i / s i) := by
    simp [B, Fintype.card_pi]
  rw [← hB]
  symm
  refine Finset.card_bij
    (fun (p : Fin L × ((i : Fin r) → Fin (d i / s i))) _ i =>
      ⟨p.1.val % s i + s i * (p.2 i).val, by
        have h1 : p.1.val % s i < s i := Nat.mod_lt _ (hs_pos i)
        have h2 : (p.2 i).val + 1 ≤ d i / s i := (p.2 i).isLt
        have h3 : s i * (p.2 i).val + s i ≤ d i := by
          calc
            s i * (p.2 i).val + s i = s i * ((p.2 i).val + 1) := by ring
            _ ≤ s i * (d i / s i) := Nat.mul_le_mul_left _ h2
            _ = d i := hmul i
        omega⟩) ?_ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.val, fun i => ?_⟩
    change (p.1.val % s i + s i * (p.2 i).val) % s i = p.1.val % s i
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · intro p₁ _ p₂ _ heq
    have hi_eq : ∀ i : Fin r,
        p₁.1.val % s i + s i * (p₁.2 i).val = p₂.1.val % s i + s i * (p₂.2 i).val :=
      fun i => congrArg Fin.val (congrFun heq i)
    have hmod : ∀ i : Fin r, p₁.1.val % s i = p₂.1.val % s i := by
      intro i
      have h := congrArg (· % s i) (hi_eq i)
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod] using h
    have hk : p₁.2 = p₂.2 := by
      funext i
      apply Fin.ext
      have h1 := hi_eq i
      rw [hmod i] at h1
      exact Nat.eq_of_mul_eq_mul_left (hs_pos i) (Nat.add_left_cancel h1)
    have ht : p₁.1 = p₂.1 := by
      apply Fin.ext
      have hdvd_sub : ∀ a b : ℕ, a < L → b < L → a ≤ b →
          (∀ i : Fin r, a % s i = b % s i) → a = b := by
        intro a b _ hb hab hm
        have hd : L ∣ b - a := Finset.lcm_dvd fun i _ => by
          exact (Nat.modEq_iff_dvd' hab).mp (hm i)
        have hlt : b - a < L := by omega
        have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
        omega
      rcases le_total p₁.1.val p₂.1.val with h | h
      · exact hdvd_sub p₁.1.val p₂.1.val p₁.1.isLt p₂.1.isLt h hmod
      · exact (hdvd_sub p₂.1.val p₁.1.val p₂.1.isLt p₁.1.isLt h (fun i => (hmod i).symm)).symm
    exact Prod.ext ht hk
  · intro x hx
    obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨(⟨t₀ % L, Nat.mod_lt _ hL_pos⟩, fun i => ⟨(x i).val / s i, ?_⟩), Finset.mem_univ _, ?_⟩
    · refine Nat.div_lt_of_lt_mul ?_
      rw [hmul i]
      exact (x i).isLt
    · funext i
      apply Fin.ext
      have hd : s i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
      have hm1 : t₀ % L % s i = t₀ % s i := Nat.mod_mod_of_dvd t₀ hd
      have hm2 : (x i).val % s i = t₀ % s i := ht₀ i
      dsimp
      rw [hm1, ← hm2, Nat.mod_add_div]
