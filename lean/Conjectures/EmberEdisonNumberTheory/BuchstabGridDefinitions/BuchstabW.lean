import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DelayEquation

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA

open MeasureTheory intervalIntegral Set

section BuchstabW

private theorem continuousOn_Icc_union_Icc {g : ℝ → ℝ} {a b c : ℝ}
    (h1 : ContinuousOn g (Set.Icc a b)) (h2 : ContinuousOn g (Set.Icc b c)) :
    ContinuousOn g (Set.Icc a c) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · have hunion : Set.Icc a c = Set.Icc a b ∪ Set.Icc b c :=
        (Set.Icc_union_Icc_eq_Icc hab hbc).symm
      rw [hunion]
      intro x hx
      refine .union ?_ ?_
      · by_cases hx1 : x ∈ Set.Icc a b
        · exact h1 x hx1
        · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
      · by_cases hx2 : x ∈ Set.Icc b c
        · exact h2 x hx2
        · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    · exact h1.mono fun x hx => ⟨hx.1, hx.2.trans (le_of_not_ge hbc)⟩
  · exact h2.mono fun x hx => ⟨(le_of_not_ge hab).trans hx.1, hx.2⟩

theorem buchstabWAux_eq_of_le :
    ∀ {m n : ℕ} {u : ℝ}, m ≤ n → u ≤ (m : ℝ) + 2 →
      buchstabWAux n u = buchstabWAux m u := by
  intro m n u hmn hum
  induction hmn with
  | refl => rfl
  | step hle ih =>
      rename_i k
      have hk : u ≤ (k : ℝ) + 2 :=
        hum.trans (by exact_mod_cast Nat.add_le_add_right hle 2)
      simp [buchstabWAux, hk, ih]

private theorem buchstabWAux_step_eq (n : ℕ) {u : ℝ} (hgt : (n : ℝ) + 2 < u) :
    buchstabWAux (n + 1) u =
      (((n : ℝ) + 2) * buchstabWAux n ((n : ℝ) + 2) +
        ∫ t in ((n : ℝ) + 2)..u, buchstabWAux n (t - 1)) / u := by
  have hnot : ¬ u ≤ (n : ℝ) + 2 := not_le.mpr hgt
  simp [buchstabWAux, hnot]

theorem buchstabW_eq_aux {n : ℕ} {u : ℝ} (hu1 : 1 < u) (hu : u ≤ (n : ℝ) + 2) :
    buchstabW u = buchstabWAux n u := by
  have hnot : ¬ u ≤ 1 := not_le.mpr hu1
  simp only [buchstabW, hnot, ite_false]
  rcases le_or_gt ⌊u - 1⌋₊ n with hle | hlt
  · exact (buchstabWAux_eq_of_le hle
      (by linarith [Nat.lt_floor_add_one (u - 1)])).symm
  · exact buchstabWAux_eq_of_le hlt.le hu

theorem buchstabW_le_one {u : ℝ} (hu : u ≤ 1) : buchstabW u = 0 := by
  simp [buchstabW, hu]

theorem buchstabW_on_one_two {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 2) :
    buchstabW u = 1 / u := by
  rw [buchstabW_eq_aux (n := 0) hu1 (by simpa using hu2)]
  simp [buchstabWAux]

theorem buchstabW_two : buchstabW 2 = 1 / 2 :=
  buchstabW_on_one_two (by norm_num) le_rfl

theorem buchstabW_on_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    buchstabW u = (1 + Real.log (u - 1)) / u := by
  rcases eq_or_lt_of_le hu2 with rfl | hgt
  · simp [buchstabW_two]; norm_num
  · rw [buchstabW_eq_aux (n := 1) (by linarith) (by norm_num; exact hu3)]
    rw [buchstabWAux_step_eq 0 (by simpa using hgt)]
    have hprev : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
    rw [hprev]
    have hbase : buchstabWAux 0 2 = 1 / 2 := by simp [buchstabWAux]
    rw [hbase]
    have hcongr : EqOn (fun t : ℝ => buchstabWAux 0 (t - 1)) (fun t : ℝ => (t - 1)⁻¹) (Set.uIcc 2 u) := by
      intro t _
      simp [buchstabWAux, one_div]
    rw [intervalIntegral.integral_congr hcongr]
    have hlog : ∫ t in (2 : ℝ)..u, (t - 1)⁻¹ = Real.log (u - 1) := by
      have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) u, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le hgt.le] at ht
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
        simpa using hsub.log (by linarith [ht.1])
      have hint : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume 2 u := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => ?_
        rw [Set.uIcc_of_le hgt.le] at ht
        show t - 1 ≠ 0
        linarith [ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num
    rw [hlog]
    ring

theorem buchstabW_step {k : ℕ} {u : ℝ} (hk : 1 ≤ k) (hlo : (k : ℝ) + 1 < u) (hhi : u ≤ (k : ℝ) + 2) :
    buchstabW u =
      (((k : ℝ) + 1) * buchstabW ((k : ℝ) + 1) +
        ∫ t in ((k : ℝ) + 1)..u, buchstabW (t - 1)) / u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hm1 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  have hlo' : (m : ℝ) + 2 < u := by linarith
  have hhi' : u ≤ ((m + 1 : ℕ) : ℝ) + 2 := by push_cast at hhi ⊢; linarith
  rw [buchstabW_eq_aux (n := m + 1) (by linarith) hhi']
  rw [buchstabWAux_step_eq m hlo']
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk1_gt1 : 1 < (m : ℝ) + 2 := by linarith
  have hk1_eq : buchstabW ((m : ℝ) + 2) = buchstabWAux m ((m : ℝ) + 2) :=
    buchstabW_eq_aux (n := m) hk1_gt1 le_rfl
  rw [hm1, ← hk1_eq]
  have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc ((m : ℝ) + 2) u →
      buchstabWAux m (t - 1) = buchstabW (t - 1) := by
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hlo'.le] at ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Ioc.mp ht
    exact (buchstabW_eq_aux (n := m) (by linarith [ht1, hm0]) (by push_cast at hhi'; linarith [ht2, hhi'])).symm
  rw [intervalIntegral.integral_congr_ae hcongr]

private theorem buchstabWAux_continuousOn_Icc :
    ∀ n : ℕ, ContinuousOn (buchstabWAux n) (Set.Icc 1 ((n : ℝ) + 2)) := by
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_add]
      refine continuousOn_const.div continuousOn_id ?_
      intro u hu
      exact (lt_of_lt_of_le zero_lt_one hu.1).ne'
  | succ k ih =>
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : ContinuousOn (buchstabWAux (k + 1)) (Set.Icc 1 ((k : ℝ) + 2)) := by
        refine ih.congr ?_
        intro u hu
        exact buchstabWAux_eq_of_le (Nat.le_succ k) hu.2
      let a : ℝ := (k : ℝ) + 2
      let b : ℝ := ((k + 1 : ℕ) : ℝ) + 2
      have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
      have hshift_cont : ContinuousOn (fun t : ℝ => buchstabWAux k (t - 1)) (Set.Icc a b) := by
        refine ih.comp (continuousOn_id.sub continuousOn_const) ?_
        intro t ht
        obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
        dsimp [a, b] at ht1 ht2
        push_cast at ht2
        exact ⟨by linarith [ht1, hk0], by linarith [ht2]⟩
      have hint : IntervalIntegrable (fun t : ℝ => buchstabWAux k (t - 1)) volume a b :=
        hshift_cont.intervalIntegrable_of_Icc hab
      have hprim : ContinuousOn (fun u : ℝ => ∫ t in a..u, buchstabWAux k (t - 1)) (Set.Icc a b) := by
        simpa [Set.uIcc_of_le hab] using
          intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
      have h2_expr : ContinuousOn
          (fun u => (a * buchstabWAux k a + ∫ t in a..u, buchstabWAux k (t - 1)) / u)
          (Set.Icc a b) := by
        refine (continuousOn_const.add hprim).div continuousOn_id ?_
        intro u hu
        have ha_pos : 0 < a := by dsimp [a]; linarith
        exact (lt_of_lt_of_le ha_pos hu.1).ne'
      have h2 : ContinuousOn (buchstabWAux (k + 1)) (Set.Icc a b) := by
        refine h2_expr.congr ?_
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · have hle : (k : ℝ) + 2 ≤ (k : ℝ) + 2 := le_rfl
          have hne : (k : ℝ) + 2 ≠ 0 := by linarith
          dsimp only [a]
          rw [buchstabWAux]
          simp only [hle, ite_true, intervalIntegral.integral_same, add_zero, mul_div_cancel_left₀ _ hne]
        · exact buchstabWAux_step_eq k hgt
      exact continuousOn_Icc_union_Icc h1 h2

theorem buchstabW_continuousOn : ContinuousOn buchstabW (Set.Ioi 1) := by
  intro u hu
  have hu1 : 1 < u := hu
  set n : ℕ := ⌊u⌋₊ + 1
  have hnb : u + 1 / 2 ≤ (n : ℝ) + 2 := by
    have := Nat.lt_floor_add_one u
    push_cast [n]; linarith
  have hmem : Set.Ioo 1 ((n : ℝ) + 2) ∈ nhdsWithin u (Set.Ioi 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioo 1 ((n : ℝ) + 2), isOpen_Ioo, ⟨hu1, by linarith⟩, fun _ hx => hx.1⟩
  have heq' : EqOn buchstabW (buchstabWAux n) (Set.Ioo 1 ((n : ℝ) + 2)) :=
    fun x hx => buchstabW_eq_aux hx.1 hx.2.le
  have haux' := (buchstabWAux_continuousOn_Icc n u ⟨hu1.le, by linarith⟩).mono
    (fun _ hx => ⟨hx.1.le, hx.2.le⟩ : Set.Ioo 1 ((n : ℝ) + 2) ⊆ Set.Icc 1 ((n : ℝ) + 2))
  exact (haux'.congr heq' (buchstabW_eq_aux hu1 (by linarith))).mono_of_mem_nhdsWithin hmem

private lemma buchstabW_shift_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => buchstabW (t - 1)) volume a b := by
  set n : ℕ := ⌊b⌋₊
  have hcont : ContinuousOn (fun t : ℝ => buchstabWAux n (t - 1)) (Set.Icc a b) := by
    refine (buchstabWAux_continuousOn_Icc n).comp (continuousOn_id.sub continuousOn_const) ?_
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have hb : b ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one b).le
    exact ⟨by linarith, by linarith⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.congr_fun ?_ measurableSet_Ioc
  intro t ht
  obtain ⟨ht1, ht2⟩ := Set.mem_Ioc.mp ht
  have hb : b ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one b).le
  exact (buchstabW_eq_aux (n := n) (by linarith) (by linarith)).symm

theorem buchstabW_integral_eq_from_two {u : ℝ} (hu : 2 ≤ u) :
    u * buchstabW u = 2 * buchstabW 2 + ∫ t in (2 : ℝ)..u, buchstabW (t - 1) := by
  have hN : ∀ n : ℕ, ∀ x : ℝ, 2 ≤ x → x ≤ (n : ℝ) + 2 →
      x * buchstabW x = 2 * buchstabW 2 + ∫ t in (2 : ℝ)..x, buchstabW (t - 1) := by
    intro n
    induction n with
    | zero =>
        intro x hx2 hxle
        rw [Nat.cast_zero, zero_add] at hxle
        have hxeq : x = 2 := le_antisymm hxle hx2
        subst hxeq; simp
    | succ k ih =>
        intro x hx2 hxle
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rcases le_or_gt x ((k : ℝ) + 2) with hle | hgt
        · exact ih x hx2 hle
        · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have hstep := buchstabW_step hk1 (by push_cast; linarith) (by push_cast at hxle ⊢; linarith)
          have hxpos : 0 < x := by linarith
          have hk1_cast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          have hmul : x * buchstabW x = ((k : ℝ) + 2) * buchstabW ((k : ℝ) + 2) +
              ∫ t in ((k : ℝ) + 2)..x, buchstabW (t - 1) := by
            rw [hstep, mul_div_cancel₀ _ hxpos.ne', hk1_cast]
          have ihk := ih ((k : ℝ) + 2) (by linarith) le_rfl
          have hi1 := buchstabW_shift_integrable le_rfl (by linarith : (2 : ℝ) ≤ (k : ℝ) + 2)
          have hi2 := buchstabW_shift_integrable (by linarith : 2 ≤ (k : ℝ) + 2) hgt.le
          rw [hmul, ihk, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact hN ⌊u⌋₊ u hu (by linarith [Nat.lt_floor_add_one u])

theorem buchstabW_integral_eq {a u : ℝ} (ha : 2 ≤ a) (hau : a ≤ u) :
    u * buchstabW u = a * buchstabW a + ∫ t in a..u, buchstabW (t - 1) := by
  have hu : 2 ≤ u := ha.trans hau
  have h1 := buchstabW_integral_eq_from_two ha
  have h2 := buchstabW_integral_eq_from_two hu
  have hi1 := buchstabW_shift_integrable le_rfl ha
  have hi2 := buchstabW_shift_integrable ha hau
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

theorem buchstabW_nonneg (u : ℝ) : 0 ≤ buchstabW u := by
  by_cases hu1 : u ≤ 1
  · rw [buchstabW_le_one hu1]
  · have h1u : 1 < u := lt_of_not_ge hu1
    have haux : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ (n : ℝ) + 2 → 0 ≤ buchstabWAux n x := by
      intro n
      induction n with
      | zero =>
          intro x hx1 _
          simp only [buchstabWAux]
          exact one_div_nonneg.mpr (by linarith)
      | succ k ih =>
          intro x hx1 hxle
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          by_cases hk2 : x ≤ (k : ℝ) + 2
          · simpa [buchstabWAux, hk2] using ih x hx1 hk2
          · have hgt : (k : ℝ) + 2 < x := lt_of_not_ge hk2
            rw [buchstabWAux_step_eq k hgt]
            refine div_nonneg (add_nonneg
              (mul_nonneg (by positivity) (ih _ (by linarith) le_rfl)) ?_) (by linarith)
            refine intervalIntegral.integral_nonneg hgt.le fun t ht => ?_
            obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
            push_cast at hxle
            exact ih (t - 1) (by linarith [ht1, hk0]) (by linarith [ht2, hxle])
    rw [buchstabW_eq_aux (n := ⌊u⌋₊) h1u (by linarith [Nat.lt_floor_add_one u])]
    exact haux ⌊u⌋₊ u h1u.le (by linarith [Nat.lt_floor_add_one u])

theorem buchstabW_tail_bounds {K : ℕ} (hK : 2 ≤ K) {m M : ℝ}
    (hbase : ∀ u ∈ Set.Icc (K : ℝ) ((K : ℝ) + 1), m ≤ buchstabW u ∧ buchstabW u ≤ M) :
    ∀ u : ℝ, (K : ℝ) ≤ u → m ≤ buchstabW u ∧ buchstabW u ≤ M := by
  have hstep : ∀ n : ℕ, ∀ u ∈ Set.Icc (K : ℝ) ((K : ℝ) + (n : ℝ) + 1),
      m ≤ buchstabW u ∧ buchstabW u ≤ M := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ k ih =>
        intro u hu
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        by_cases hle : u ≤ (K : ℝ) + (k : ℝ) + 1
        · exact ih u ⟨hu.1, hle⟩
        · set a : ℝ := (K : ℝ) + (k : ℝ) + 1
          have hau : a < u := lt_of_not_ge hle
          have ha2 : 2 ≤ a := by dsimp [a]; linarith
          have ha_mem : a ∈ Set.Icc (K : ℝ) ((K : ℝ) + (k : ℝ) + 1) :=
            ⟨by dsimp [a]; linarith, le_rfl⟩
          have ha_b := ih a ha_mem
          have heq := buchstabW_integral_eq ha2 hau.le
          have hi := buchstabW_shift_integrable ha2 hau.le
          have ht_bnd : ∀ t ∈ Set.Icc a u, m ≤ buchstabW (t - 1) ∧ buchstabW (t - 1) ≤ M := by
            intro t ht
            obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
            obtain ⟨_, hu2⟩ := Set.mem_Icc.mp hu
            push_cast at hu2
            refine ih (t - 1) ⟨?_, ?_⟩
            · dsimp [a] at ht1; linarith
            · linarith
          have hint_lo : (u - a) * m ≤ ∫ t in a..u, buchstabW (t - 1) := by
            have hc := intervalIntegral.integral_const (a := a) (b := u) m
            rw [smul_eq_mul] at hc
            rw [← hc]
            exact intervalIntegral.integral_mono_on hau.le intervalIntegrable_const hi
              fun t ht => (ht_bnd t ht).1
          have hint_hi : ∫ t in a..u, buchstabW (t - 1) ≤ (u - a) * M := by
            have hc := intervalIntegral.integral_const (a := a) (b := u) M
            rw [smul_eq_mul] at hc
            rw [← hc]
            exact intervalIntegral.integral_mono_on hau.le hi intervalIntegrable_const
              fun t ht => (ht_bnd t ht).2
          have hu_pos : 0 < u := by linarith
          constructor
          · nlinarith [ha_b.1]
          · nlinarith [ha_b.2]
  intro u hu
  have hle : u ≤ (K : ℝ) + (⌊u⌋₊ : ℝ) + 1 := by
    have : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith [Nat.cast_nonneg (α := ℝ) K]
  exact hstep ⌊u⌋₊ u ⟨hu, hle⟩

end BuchstabW

end OnePlusA
