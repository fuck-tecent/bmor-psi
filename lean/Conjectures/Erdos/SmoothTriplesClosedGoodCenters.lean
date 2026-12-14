import Mathlib

theorem Conjectures.Erdos.SmoothTriplesClosedGoodCenters : (by
  classical
  exact ∀ (M W : ℕ) [NeZero M], 0 < W →
    let D := Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))
    let dens := fun E : Finset (ZMod M) => (E.card : ℝ) / M
    let internal := fun E : Finset (ZMod M) =>
      (∑ a ∈ E, ((D.filter (fun r => a+r ∈ E)).card : ℝ)) / ((M : ℝ) * D.card)
    let spec : Prop := ∀ E, internal E ≤ dens E ^ 2 + dens E * (1 - dens E) / 2
    spec → ∀ bad : ZMod M → Finset (ZMod M),
    (∀ a, bad a ⊆ D) → 1000 * (∑ a, (bad a).card) ≤ M * D.card →
    ∃ C : Finset (ZMod M), C.Nonempty ∧
      (16 ≤ M → 3*M < 4*C.card) ∧
      ∀ a ∈ C, D.card ≤ 4 * (D.filter (fun r => r ∉ bad a ∧ a-r ∈ C ∧ a+r ∈ C)).card) := by
  classical
  intro M W _ hW D dens internal spec hspec bad hbad hsum
  have hDcard : D.card ≤ M := by
    calc D.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ D
    _ = M := by simp
  by_cases hd0 : D.card = 0
  · refine ⟨Finset.univ, Finset.univ_nonempty, fun _ => ?_, fun a _ => by simp [hd0]⟩
    have hcard : (Finset.univ : Finset (ZMod M)).card = M := by simp
    omega
  by_cases hM16 : M < 16
  · have htot : (∑ a, (bad a).card) = 0 := by
      have h1 : 1000 * (∑ a, (bad a).card) ≤ M * D.card := hsum
      have h2 : M * D.card < 1000 := by
        have h3 : M * D.card ≤ M * M := Nat.mul_le_mul_left M hDcard
        have h4 : M ≤ 15 := by omega
        have h5 : M * M ≤ 15 * 15 := Nat.mul_le_mul h4 h4
        omega
      omega
    refine ⟨Finset.univ, Finset.univ_nonempty, fun h => by omega, fun a _ => ?_⟩
    have hb0 : bad a = ∅ := Finset.card_eq_zero.mp (by
      have h1 : (bad a).card ≤ ∑ x, (bad x).card :=
        Finset.single_le_sum (f := fun x => (bad x).card) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      omega)
    have hf : (D.filter (fun r => r ∉ bad a ∧ a - r ∈ (Finset.univ : Finset (ZMod M)) ∧
        a + r ∈ (Finset.univ : Finset (ZMod M)))) = D := by
      ext r
      simp [hb0]
    rw [hf]
    omega
  · have hM : 16 ≤ M := Nat.le_of_not_lt hM16
    have hd1 : 1 ≤ D.card := Nat.one_le_iff_ne_zero.mpr hd0
    let degX : Finset (ZMod M) → ZMod M → ℕ := fun X a => (D.filter (fun r => a + r ∈ X)).card
    let degX' : Finset (ZMod M) → ZMod M → ℕ := fun X a => (D.filter (fun r => a - r ∈ X)).card
    let T : Finset (ZMod M) → ℕ := fun X => ∑ a ∈ X, degX X a
    let B : Finset (ZMod M) → ℕ := fun X => ∑ a ∈ X, (bad a).card
    let Ψ : Finset (ZMod M) → ℤ := fun X =>
      4 * (T X : ℤ) - 3 * (D.card : ℤ) * (X.card : ℤ) + 4 * (B X : ℤ)
    let viol : Finset (ZMod M) → ZMod M → Prop := fun X a =>
      3 * D.card < 4 * ((bad a).card + degX X a + degX' X a)
    have hTins : ∀ (X : Finset (ZMod M)) (a : ZMod M), a ∉ X →
        T X + degX X a + degX' X a ≤ T (insert a X) := by
      intro X a ha
      have h1 : T (insert a X) = (∑ x ∈ X, (D.filter (fun r => x + r ∈ insert a X)).card) +
          (D.filter (fun r => a + r ∈ insert a X)).card := by
        simp only [T, degX]
        rw [Finset.sum_insert ha]
        ring
      have h2 : ∀ x ∈ X, (D.filter (fun r => x + r ∈ X)).card +
          (D.filter (fun r => x + r = a)).card ≤
          (D.filter (fun r => x + r ∈ insert a X)).card := by
        intro x _
        have hsub : D.filter (fun r => x + r ∈ X) ∪ D.filter (fun r => x + r = a) ⊆
            D.filter (fun r => x + r ∈ insert a X) := by
          intro r hr
          simp only [Finset.mem_union, Finset.mem_filter] at hr ⊢
          rcases hr with ⟨hrD, hrX⟩ | ⟨hrD, hra⟩
          · exact ⟨hrD, Finset.mem_insert_of_mem hrX⟩
          · exact ⟨hrD, by rw [hra]; exact Finset.mem_insert_self a X⟩
        have hdisj : Disjoint (D.filter (fun r => x + r ∈ X)) (D.filter (fun r => x + r = a)) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_filter] at hr1 hr2
          exact ha (hr2.2 ▸ hr1.2)
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_union_of_disjoint hdisj] at hc
      have h3 : (∑ x ∈ X, (D.filter (fun r => x + r ∈ X)).card) +
          (∑ x ∈ X, (D.filter (fun r => x + r = a)).card) ≤
          ∑ x ∈ X, (D.filter (fun r => x + r ∈ insert a X)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum h2
      have h4 : (D.filter (fun r => a + r ∈ X)).card ≤
          (D.filter (fun r => a + r ∈ insert a X)).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, Finset.mem_insert_of_mem hr.2⟩
      have h5 : (∑ x ∈ X, (D.filter (fun r => x + r = a)).card) =
          (D.filter (fun r => a - r ∈ X)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hrew : X.filter (fun x => x + r = a) = X.filter (fun x => x = a - r) := by
          ext x
          simp only [Finset.mem_filter, ← eq_sub_iff_add_eq]
        rw [hrew, Finset.card_filter, Finset.sum_ite_eq']
      calc T X + degX X a + degX' X a
        _ = (∑ x ∈ X, (D.filter (fun r => x + r ∈ X)).card) +
              (D.filter (fun r => a + r ∈ X)).card +
              (D.filter (fun r => a - r ∈ X)).card := rfl
        _ = (∑ x ∈ X, (D.filter (fun r => x + r ∈ X)).card) +
              (∑ x ∈ X, (D.filter (fun r => x + r = a)).card) +
              (D.filter (fun r => a + r ∈ X)).card := by rw [h5]; ring
        _ ≤ (∑ x ∈ X, (D.filter (fun r => x + r ∈ insert a X)).card) +
              (D.filter (fun r => a + r ∈ insert a X)).card := by omega
        _ = T (insert a X) := h1.symm
    have hΨstep : ∀ (X : Finset (ZMod M)) (a : ZMod M), a ∉ X → viol X a → Ψ X ≤ Ψ (insert a X) := by
      intro X a ha hv
      have hTi : (T X : ℤ) + (degX X a : ℤ) + (degX' X a : ℤ) ≤ (T (insert a X) : ℤ) := by
        exact_mod_cast hTins X a ha
      have hcard : (insert a X).card = X.card + 1 := Finset.card_insert_of_notMem ha
      have hB : B (insert a X) = B X + (bad a).card := by
        simp only [B]
        rw [Finset.sum_insert ha]
        ring
      have hΨ : Ψ (insert a X) - Ψ X =
          4 * ((T (insert a X) : ℤ) - (T X : ℤ)) - 3 * (D.card : ℤ) + 4 * ((bad a).card : ℤ) := by
        simp only [Ψ, hcard, hB]
        push_cast
        ring
      have hv' : 3 * (D.card : ℤ) < 4 * ((bad a).card : ℤ) + 4 * (degX X a : ℤ) +
          4 * (degX' X a : ℤ) := by
        simp only [viol] at hv
        have h2 : 3 * (D.card : ℤ) < 4 * (((bad a).card + degX X a + degX' X a : ℕ) : ℤ) := by
          exact_mod_cast hv
        push_cast at h2
        linarith
      linarith
    have hspecX : ∀ X : Finset (ZMod M), 2 * M * T X ≤ D.card * X.card * (M + X.card) := by
      intro X
      have h := hspec X
      simp only [internal, dens] at h
      have hTeq : (∑ a ∈ X, ((D.filter (fun r => a + r ∈ X)).card : ℝ)) = (T X : ℝ) := by
        simp only [T, degX]
        push_cast
        rfl
      rw [hTeq] at h
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hdpos : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have h1 : (T X : ℝ) / ((M : ℝ) * D.card) ≤
          (X.card : ℝ) * ((M : ℝ) + X.card) / (2 * (M : ℝ) ^ 2) := by
        have h2 : ((X.card : ℝ) / (M : ℝ)) ^ 2 + ((X.card : ℝ) / (M : ℝ)) *
            (1 - (X.card : ℝ) / (M : ℝ)) / 2 =
            (X.card : ℝ) * ((M : ℝ) + X.card) / (2 * (M : ℝ) ^ 2) := by
          field_simp
          ring
        linarith
      rw [div_le_div_iff₀ (mul_pos hMpos hdpos) (mul_pos (by norm_num) (pow_pos hMpos 2))] at h1
      have h3 : (2 * (M : ℝ) * (T X : ℝ)) * (M : ℝ) ≤
          (D.card * (X.card : ℝ) * ((M : ℝ) + X.card)) * (M : ℝ) := by
        linarith [show (T X : ℝ) * (2 * (M : ℝ) ^ 2) = (2 * (M : ℝ) * (T X : ℝ)) * (M : ℝ) by ring,
          show (X.card : ℝ) * ((M : ℝ) + X.card) * ((M : ℝ) * D.card) =
            (D.card * (X.card : ℝ) * ((M : ℝ) + X.card)) * (M : ℝ) by ring]
      have h4 : 2 * (M : ℝ) * (T X : ℝ) ≤ D.card * (X.card : ℝ) * ((M : ℝ) + X.card) :=
        le_of_mul_le_mul_right h3 hMpos
      exact_mod_cast h4
    have hbound : ∀ X : Finset (ZMod M), 0 ≤ Ψ X → 4 * X.card < M → 125 * X.card < M := by
      intro X hΨ h4
      have hBX : 1000 * B X ≤ M * D.card := by
        have h1 : B X ≤ ∑ a, (bad a).card := Finset.sum_le_sum_of_subset (Finset.subset_univ X)
        have h2 : 1000 * (∑ a, (bad a).card) ≤ M * D.card := hsum
        omega
      have hΨ' : 3 * (D.card : ℤ) * (X.card : ℤ) ≤ 4 * (T X : ℤ) + 4 * (B X : ℤ) := by
        have : 0 ≤ 4 * (T X : ℤ) - 3 * (D.card : ℤ) * (X.card : ℤ) + 4 * (B X : ℤ) := hΨ
        linarith
      have hBX' : 1000 * (B X : ℤ) ≤ (M : ℤ) * (D.card : ℤ) := by exact_mod_cast hBX
      have hTX' : 2 * (M : ℤ) * (T X : ℤ) ≤
          (D.card : ℤ) * (X.card : ℤ) * ((M : ℤ) + (X.card : ℤ)) := by exact_mod_cast hspecX X
      have hA : 4000 * (M : ℤ) ^ 2 * (T X : ℤ) ≤
          2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) * ((M : ℤ) + (X.card : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hTX' (by positivity : (0 : ℤ) ≤ 2000 * (M : ℤ))
        linarith [show 2000 * (M : ℤ) * (2 * (M : ℤ) * (T X : ℤ)) =
            4000 * (M : ℤ) ^ 2 * (T X : ℤ) by ring,
          show 2000 * (M : ℤ) * ((D.card : ℤ) * (X.card : ℤ) * ((M : ℤ) + (X.card : ℤ))) =
            2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) * ((M : ℤ) + (X.card : ℤ)) by ring]
      have hB' : 3000 * (M : ℤ) ^ 2 * (D.card : ℤ) * (X.card : ℤ) ≤
          4000 * (M : ℤ) ^ 2 * (T X : ℤ) + 4000 * (M : ℤ) ^ 2 * (B X : ℤ) := by
        have h := mul_le_mul_of_nonneg_left hΨ' (by positivity : (0 : ℤ) ≤ 1000 * (M : ℤ) ^ 2)
        linarith [show 1000 * (M : ℤ) ^ 2 * (3 * (D.card : ℤ) * (X.card : ℤ)) =
            3000 * (M : ℤ) ^ 2 * (D.card : ℤ) * (X.card : ℤ) by ring,
          show 1000 * (M : ℤ) ^ 2 * (4 * (T X : ℤ) + 4 * (B X : ℤ)) =
            4000 * (M : ℤ) ^ 2 * (T X : ℤ) + 4000 * (M : ℤ) ^ 2 * (B X : ℤ) by ring]
      have hC : 4000 * (M : ℤ) ^ 2 * (B X : ℤ) ≤ 4 * (M : ℤ) ^ 3 * (D.card : ℤ) := by
        have h := mul_le_mul_of_nonneg_left hBX' (by positivity : (0 : ℤ) ≤ 4 * (M : ℤ) ^ 2)
        linarith [show 4 * (M : ℤ) ^ 2 * (1000 * (B X : ℤ)) = 4000 * (M : ℤ) ^ 2 * (B X : ℤ) by ring,
          show 4 * (M : ℤ) ^ 2 * ((M : ℤ) * (D.card : ℤ)) = 4 * (M : ℤ) ^ 3 * (D.card : ℤ) by ring]
      have hD : 1000 * (M : ℤ) ^ 2 * (D.card : ℤ) * (X.card : ℤ) ≤
          2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) ^ 2 + 4 * (M : ℤ) ^ 3 * (D.card : ℤ) := by
        linarith [hA, hB', hC,
          show 2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) * ((M : ℤ) + (X.card : ℤ)) =
            2000 * (M : ℤ) ^ 2 * (D.card : ℤ) * (X.card : ℤ) +
            2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) ^ 2 by ring]
      have hE : 250 * (M : ℤ) * (X.card : ℤ) ≤ 500 * (X.card : ℤ) ^ 2 + (M : ℤ) ^ 2 := by
        have hmul : (250 * (M : ℤ) * (X.card : ℤ)) * (4 * (M : ℤ) * (D.card : ℤ)) ≤
            (500 * (X.card : ℤ) ^ 2 + (M : ℤ) ^ 2) * (4 * (M : ℤ) * (D.card : ℤ)) := by
          linarith [hD,
            show (250 * (M : ℤ) * (X.card : ℤ)) * (4 * (M : ℤ) * (D.card : ℤ)) =
              1000 * (M : ℤ) ^ 2 * (D.card : ℤ) * (X.card : ℤ) by ring,
            show (500 * (X.card : ℤ) ^ 2 + (M : ℤ) ^ 2) * (4 * (M : ℤ) * (D.card : ℤ)) =
              2000 * (M : ℤ) * (D.card : ℤ) * (X.card : ℤ) ^ 2 +
              4 * (M : ℤ) ^ 3 * (D.card : ℤ) by ring]
        exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℤ) < 4 * (M : ℤ) * (D.card : ℤ))
      have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
      have hF : 125 * (X.card : ℤ) < (M : ℤ) := by
        by_cases hn0 : X.card = 0
        · have h1 : 125 * (X.card : ℤ) = 0 := by simp [hn0]
          linarith
        · have hn1 : (0 : ℤ) < (X.card : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have h4' : 4 * (X.card : ℤ) < (M : ℤ) := by exact_mod_cast h4
          have h1 : 500 * (X.card : ℤ) ^ 2 < 125 * (M : ℤ) * (X.card : ℤ) := by nlinarith
          have h2 : 125 * (M : ℤ) * (X.card : ℤ) < (M : ℤ) ^ 2 := by linarith
          have h3 : (M : ℤ) * (125 * (X.card : ℤ)) < (M : ℤ) * (M : ℤ) := by linarith
          exact lt_of_mul_lt_mul_left h3 (le_of_lt hMpos)
      exact_mod_cast hF
    have hgoodX : ∀ (X : Finset (ZMod M)) (a : ZMod M), D.card ≤
        (D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X)).card + (bad a).card +
        degX X a + degX' X a := by
      intro X a
      have hcover : D ⊆ D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X) ∪ bad a ∪
          D.filter (fun r => a + r ∈ X) ∪ D.filter (fun r => a - r ∈ X) := by
        intro r hr
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h1 : r ∈ bad a
        · left; left; right; exact h1
        · by_cases h2 : a + r ∈ X
          · left; right; exact ⟨hr, h2⟩
          · by_cases h3 : a - r ∈ X
            · right; exact ⟨hr, h3⟩
            · left; left; left; exact ⟨hr, h1, h3, h2⟩
      have hc := Finset.card_le_card hcover
      have u1 := Finset.card_union_le
        (D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X) ∪ bad a ∪
          D.filter (fun r => a + r ∈ X)) (D.filter (fun r => a - r ∈ X))
      have u2 := Finset.card_union_le
        (D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X) ∪ bad a)
        (D.filter (fun r => a + r ∈ X))
      have u3 := Finset.card_union_le
        (D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X)) (bad a)
      simp only [degX, degX']
      omega
    let F : Finset (Finset (ZMod M)) := Finset.univ.filter (fun X => 4 * X.card < M ∧ 0 ≤ Ψ X)
    have hFne : F.Nonempty := ⟨∅, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp
        omega
      · simp [Ψ, T, B]⟩
    obtain ⟨X, hXF, hXmax⟩ := Finset.exists_max_image F Finset.card hFne
    have hX4 : 4 * X.card < M := (Finset.mem_filter.mp hXF).2.1
    have hXΨ : 0 ≤ Ψ X := (Finset.mem_filter.mp hXF).2.2
    have hX125 : 125 * X.card < M := hbound X hXΨ hX4
    have hstable : ∀ a, a ∉ X → ¬ viol X a := by
      intro a ha hv
      have hins : insert a X ∈ F := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ha]
          omega
        · exact le_trans hXΨ (hΨstep X a ha hv)
      have hle := hXmax (insert a X) hins
      rw [Finset.card_insert_of_notMem ha] at hle
      omega
    refine ⟨Finset.univ \ X, ?_, ?_, ?_⟩
    · have hcard : (Finset.univ \ X).card = M - X.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp
      exact Finset.card_pos.mp (by omega)
    · intro _
      have hcard : (Finset.univ \ X).card = M - X.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp
      omega
    · intro a ha
      have haX : a ∉ X := (Finset.mem_sdiff.mp ha).2
      have hnv : ¬ viol X a := hstable a haX
      have hgood := hgoodX X a
      have hfilt : (D.filter (fun r => r ∉ bad a ∧ a - r ∈ Finset.univ \ X ∧
          a + r ∈ Finset.univ \ X)) =
          D.filter (fun r => r ∉ bad a ∧ a - r ∉ X ∧ a + r ∉ X) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hfilt]
      simp only [viol] at hnv
      omega
