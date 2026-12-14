import Mathlib

theorem Conjectures.CaccettaHaggkvist.TerminalInmassCap : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    (2 ≤ k → ∀ A x, Avoid A → Sat A → Split A → Atomic A → Flat A x → Radial A x)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse AddArc Sat Vec Mass Tot Hit Act Atomic Flat Split Rate Cap Radial
    hk2 A x hAvoid hSat hSplit hAtomic ⟨hxpos, hAct⟩ u
  let Within : V → V → ℕ → Prop := fun a b m => ∃ i ≤ m, Walk A i a b
  let Ball : V → ℕ → Finset V := fun a m => Finset.univ.filter (fun w => w ≠ a ∧ Within a w m)
  have hkq_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have htot_pos : 0 < Tot x :=
    Finset.sum_pos (fun v _ => hxpos v) ⟨u, Finset.mem_univ u⟩
  have hhit_eq : ∀ v, Hit A x v = (Tot x + 1) / (k : ℚ) := by
    intro v
    have hact := hAct v
    dsimp only [Act] at hact
    have hkne : (k : ℚ) ≠ 0 := hkq_pos.ne'
    field_simp [hkne]
    linarith
  have hball_one : Ball u 1 = Out A u := by
    ext w
    simp only [Ball, Out, Within, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwu, i, hi1, f, hf0, hfi, hfstep⟩
      have hi_pos : i = 1 := by
        by_contra hne
        have hi0 : i = 0 := by omega
        subst hi0
        exact hwu (hfi.symm.trans hf0)
      subst hi_pos
      simpa [hf0, hfi] using hfstep 0 (by omega)
    · intro hAuw
      have hwu : w ≠ u := by
        rintro rfl
        exact hAvoid w 1 (by omega) (by omega) ⟨fun _ => w, rfl, rfl, fun _ _ => hAuw⟩
      exact ⟨hwu, 1, le_rfl, fun t => if t = 0 then u else w, rfl, rfl, fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        exact hAuw⟩
  have hstep : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ k - 1 →
      Tot x + 1 - Mass x (Ball u (m + 1)) ≤ Rate * (Tot x + 1 - Mass x (Ball u m)) := by
    intro m hm1 hmk
    have hsub : Ball u m ⊆ Ball u (m + 1) := by
      intro w hw
      obtain ⟨hwu, i, hi, hw⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, i, by omega, hw⟩
    have hne_bm : (Ball u m).Nonempty := by
      have hne_out : (Out A u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hhit := hhit_eq u
        dsimp only [Hit, Mass] at hhit
        rw [hemp, Finset.sum_empty] at hhit
        have : 0 < (Tot x + 1) / (k : ℚ) := div_pos (by linarith) hkq_pos
        linarith
      obtain ⟨w, hw⟩ := hne_out
      refine ⟨w, ?_⟩
      have hw1 : w ∈ Ball u 1 := hball_one ▸ hw
      obtain ⟨hwu, i, hi, hwi⟩ := (Finset.mem_filter.mp hw1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, i, by omega, hwi⟩
    have hout_sub : ∀ y ∈ Ball u m, Out A y ⊆ Ball u (m + 1) := by
      intro y hy w hw
      have hAyw : A y w := (Finset.mem_filter.mp hw).2
      obtain ⟨_, i, hi, f, hf0, hfi, hfstep⟩ := (Finset.mem_filter.mp hy).2
      have hwalk_w : Walk A (i + 1) u w := by
        refine ⟨fun t => if t ≤ i then f t else w, ?_, ?_, ?_⟩
        · simp [hf0]
        · have hn : ¬ (i + 1 ≤ i) := by omega
          simp [hn]
        · intro t ht
          by_cases hti : t + 1 ≤ i
          · have ht0 : t ≤ i := by omega
            simp only [ht0, hti, ite_true]
            exact hfstep t (by omega)
          · have hteq : t = i := by omega
            subst hteq
            have hti0 : t ≤ t := le_rfl
            have hti1 : ¬ (t + 1 ≤ t) := by omega
            simp only [hti0, hti1, ite_true, ite_false, hfi]
            exact hAyw
      have hwu : w ≠ u := by
        intro heq
        subst heq
        exact hAvoid w (i + 1) (by omega) (by omega) hwalk_w
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, i + 1, by omega, hwalk_w⟩
    let z : Vec := fun i => if i ∈ Ball u m then x i else 0
    have hz_nonneg : ∀ i, 0 ≤ z i := fun i => by
      dsimp only [z]; split_ifs <;> [exact (hxpos i).le; exact le_rfl]
    have htot_z : 0 < Tot z := by
      obtain ⟨w, hw⟩ := hne_bm
      have hpos_w : 0 < z w := by dsimp only [z]; simp [hw, hxpos w]
      exact Finset.sum_pos' (fun i _ => hz_nonneg i) ⟨w, Finset.mem_univ w, hpos_w⟩
    have hnot_all : ¬ ∀ i, 0 < z i := by
      intro hall
      have hzu := hall u
      have hunot : u ∉ Ball u m := by simp [Ball]
      dsimp only [z] at hzu
      simp [hunot] at hzu
    have hex_bad : ∃ y, 0 < z y ∧ Act A z y ≤ 0 := by
      by_contra hno
      push Not at hno
      exact hnot_all (hAtomic z hz_nonneg htot_z fun i hi => hno i hi)
    obtain ⟨y, hy_pos, hy_act⟩ := hex_bad
    have hy_bm : y ∈ Ball u m := by
      by_contra hnot
      dsimp only [z] at hy_pos
      simp [hnot] at hy_pos
    have hy_out_sub := hout_sub y hy_bm
    have hy_split : Out A y ⊆ Ball u m ∪ (Ball u (m + 1) \ Ball u m) := by
      intro w hw
      have hw1 := hy_out_sub hw
      by_cases hwm : w ∈ Ball u m
      · exact Finset.mem_union_left _ hwm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw1, hwm⟩)
    have hhit_le : Hit A x y ≤ Hit A z y + Mass x (Ball u (m + 1) \ Ball u m) := by
      have hle1 : Hit A x y ≤ Mass x (Ball u m ∩ Out A y) + Mass x (Ball u (m + 1) \ Ball u m) := by
        dsimp only [Hit, Mass]
        have hpart : Out A y = (Out A y ∩ Ball u m) ∪ (Out A y \ Ball u m) := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (Out A y ∩ Ball u m) (Out A y \ Ball u m) :=
          disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
        conv_lhs => rw [hpart, Finset.sum_union hdisj, Finset.inter_comm (Out A y) (Ball u m)]
        refine add_le_add le_rfl ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => (hxpos w).le)
        intro w hw
        obtain ⟨hwo, hwnot⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_sdiff.mpr ⟨hy_out_sub hwo, hwnot⟩
      have hhit_z : Hit A z y = Mass x (Ball u m ∩ Out A y) := by
        dsimp only [Hit, Mass, z]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun w _ => rfl
        ext w; simp [Finset.mem_inter, and_comm]
      linarith
    have htot_z_eq : Tot z = Mass x (Ball u m) := by
      dsimp only [Tot, Mass, z]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun w _ => rfl
      ext w; simp
    have hact_y : (k : ℚ) * Hit A z y ≤ Mass x (Ball u m) := by
      dsimp only [Act] at hy_act
      linarith
    have hk_bound : Tot x + 1 ≤ Mass x (Ball u m) + (k : ℚ) * Mass x (Ball u (m + 1) \ Ball u m) := by
      have hhit_y := hhit_eq y
      have hky : (k : ℚ) * Hit A x y = Tot x + 1 := by
        rw [hhit_y]; field_simp [hkq_pos.ne']
      nlinarith
    have hdiff_eq : Mass x (Ball u (m + 1) \ Ball u m) = Mass x (Ball u (m + 1)) - Mass x (Ball u m) := by
      dsimp only [Mass]
      rw [← Finset.sum_sdiff hsub]
      ring
    rw [hdiff_eq] at hk_bound
    have hkne : (k : ℚ) ≠ 0 := hkq_pos.ne'
    dsimp only [Rate]
    have hmul : (k : ℚ) * (Tot x + 1 - Mass x (Ball u (m + 1))) ≤
        ((k : ℚ) - 1) * (Tot x + 1 - Mass x (Ball u m)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul hkq_pos.le
    calc Tot x + 1 - Mass x (Ball u (m + 1))
        = (k : ℚ) * (Tot x + 1 - Mass x (Ball u (m + 1))) / (k : ℚ) := by field_simp [hkne]
      _ ≤ ((k : ℚ) - 1) * (Tot x + 1 - Mass x (Ball u m)) / (k : ℚ) := hdiv
      _ = (1 - 1 / (k : ℚ)) * (Tot x + 1 - Mass x (Ball u m)) := by field_simp [hkne]
  have hbound : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
      Tot x + 1 - Mass x (Ball u m) ≤ (Tot x + 1) * Rate ^ m := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro hm1 hmk
      rcases Nat.eq_or_lt_of_le hm1 with h1 | hmgt
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [Nat.zero_add, pow_one, hball_one]
        have hhit := hhit_eq u
        dsimp only [Hit] at hhit
        rw [hhit]
        dsimp only [Rate]
        have hkne : (k : ℚ) ≠ 0 := hkq_pos.ne'
        field_simp [hkne]
        ring_nf; rfl
      · have ih' := ih (by omega) (by omega)
        have hs := hstep m (by omega) (by omega)
        have hrate_nn : 0 ≤ Rate := by
          dsimp only [Rate]
          have h1k : 1 / (k : ℚ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) hkq_pos.le
          linarith
        calc Tot x + 1 - Mass x (Ball u (m + 1))
            ≤ Rate * (Tot x + 1 - Mass x (Ball u m)) := hs
          _ ≤ Rate * ((Tot x + 1) * Rate ^ m) := mul_le_mul_of_nonneg_left ih' hrate_nn
          _ = (Tot x + 1) * Rate ^ (m + 1) := by ring
  have hwithin_of_notA : ∀ w, ¬ A w u → Within u w (k - 1) := by
    intro w hnA
    have hnot_avoid := hSat w u hnA
    have hex_closed : ∃ v₀ m, 0 < m ∧ m ≤ k ∧ Walk (AddArc A w u) m v₀ v₀ := by
      by_contra hno
      exact hnot_avoid fun v₀ m hm0 hmk hw => hno ⟨v₀, m, hm0, hmk, hw⟩
    obtain ⟨v₀, m, hm0, hmk, f₀, hf₀0, hf₀m, hf₀step⟩ := hex_closed
    have hex_bad : ∃ r < m, ¬ A (f₀ r) (f₀ (r + 1)) := by
      by_contra hgood
      push Not at hgood
      exact hAvoid v₀ m hm0 hmk ⟨f₀, hf₀0, hf₀m, hgood⟩
    obtain ⟨r, hr_lt, hnotA⟩ := hex_bad
    have hfr : f₀ r = w ∧ f₀ (r + 1) = u := by
      rcases hf₀step r hr_lt with hA | hEq
      · exact absurd hA hnotA
      · exact hEq
    let g : ℕ → V := fun j => if j < m - r then f₀ (r + j) else f₀ (j - (m - r))
    have hg_step : ∀ t < m, AddArc A w u (g t) (g (t + 1)) := by
      intro t ht
      by_cases h1 : t + 1 < m - r
      · have h0 : t < m - r := by omega
        dsimp only [g]
        simp only [h0, h1, ite_true]
        simpa [Nat.add_assoc] using hf₀step (r + t) (by omega)
      · by_cases h0 : t < m - r
        · have htmr : t + 1 = m - r := by omega
          dsimp only [g]
          simp only [h0, ite_true, htmr, Nat.sub_self, hf₀0, ← hf₀m]
          have hrt : r + t + 1 = m := by omega
          have hstep' := hf₀step (r + t) (by omega)
          rw [hrt] at hstep'
          simpa [h1] using hstep'
        · dsimp only [g]
          simp only [h0, h1, ite_false]
          have heq : t + 1 - (m - r) = t - (m - r) + 1 := by omega
          rw [heq]
          exact hf₀step (t - (m - r)) (by omega)
    have hwalk_add : Walk (AddArc A w u) (m - 1) u w := by
      refine ⟨fun j => g (j + 1), ?_, ?_, ?_⟩
      · dsimp only [g]
        by_cases h1 : 1 < m - r
        · simp [h1, hfr.2]
        · simp [hf₀0, ← hf₀m, (by omega : m = r + 1), hfr.2]
      · have hnm : ¬ (m - 1 + 1 < m - r) := by omega
        have hm1 : m - 1 + 1 - (m - r) = r := by omega
        dsimp only [g]
        simp [hnm, hm1, hfr.1]
      · intro j hj
        exact hg_step (j + 1) (by omega)
    have hstrip : ∀ n : ℕ, Walk (AddArc A w u) n u w → ∃ i ≤ n, Walk A i u w := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro ⟨f, hf0, hfn, hfstep⟩
        by_cases hgood : ∀ s < n, A (f s) (f (s + 1))
        · exact ⟨n, le_rfl, f, hf0, hfn, hgood⟩
        · push Not at hgood
          obtain ⟨s, hs_lt, hs_notA⟩ := hgood
          have hfs : f s = w := by
            rcases hfstep s hs_lt with hA | hEq
            · exact absurd hA hs_notA
            · exact hEq.1
          obtain ⟨i, hi_le, hi_walk⟩ := ih s hs_lt ⟨f, hf0, hfs, fun t ht => hfstep t (by omega)⟩
          exact ⟨i, hi_le.trans hs_lt.le, hi_walk⟩
    obtain ⟨i, hi_le, hi_walk⟩ := hstrip (m - 1) hwalk_add
    exact ⟨i, by omega, hi_walk⟩
  have hball_eq : Ball u (k - 1) = (Finset.univ.erase u) \ Out (Rev A) u := by
    ext w
    simp only [Ball, Out, Rev, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hwu, i, hi, hwi⟩
      refine ⟨hwu, ?_⟩
      intro hAwu
      exact (hSplit w u hAwu).2 i (by omega) hwi
    · rintro ⟨hwu, hnA⟩
      exact ⟨hwu, hwithin_of_notA w hnA⟩
  have hcomp_mass : x u + Hit (Rev A) x u = Tot x - Mass x (Ball u (k - 1)) := by
    have hunot : u ∉ Out (Rev A) u := by
      intro hmem
      have hAuu : A u u := (Finset.mem_filter.mp hmem).2
      exact hAvoid u 1 (by omega) (by omega) ⟨fun _ => u, rfl, rfl, fun _ _ => hAuu⟩
    have hdisj : Disjoint (Ball u (k - 1)) (insert u (Out (Rev A) u)) := by
      rw [hball_eq, Finset.disjoint_left]
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hw ⊢
      rintro (rfl | hwo)
      · exact hw.1.1 rfl
      · exact hw.2 hwo
    have hunion : Ball u (k - 1) ∪ insert u (Out (Rev A) u) = Finset.univ := by
      rw [hball_eq]
      ext w
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_univ, iff_true]
      tauto
    have htot_split : Tot x = Mass x (Ball u (k - 1)) + (x u + Hit (Rev A) x u) := by
      dsimp only [Tot, Mass, Hit]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hunot]
    linarith
  have hfinal := hbound (k - 1) (by omega) le_rfl
  dsimp only [Cap]
  linarith
