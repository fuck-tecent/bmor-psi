import Mathlib

namespace Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux

lemma wrap_nat {k a c : ℕ} (_hk : 2 ≤ k) (ha : a < k + 1) (hc : c ≤ k) :
    (a + c) % (k + 1) = if a + c < k + 1 then a + c else a + c - (k + 1) := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

lemma mod_circle_walk {V : Type} (k : ℕ) (hk : 2 ≤ k) (A : V → V → Prop) (f : ℕ → V)
    (hfcycle : f (k + 1) = f 0) (hfstep : ∀ i ≤ k, A (f i) (f (i + 1))) :
    ∀ s m : ℕ, ∃ g : ℕ → V,
      g 0 = f (s % (k + 1)) ∧ g m = f ((s + m) % (k + 1)) ∧ ∀ i < m, A (g i) (g (i + 1)) := by
  intro s m
  refine ⟨fun t => f ((s + t) % (k + 1)), rfl, rfl, fun t _ => ?_⟩
  dsimp only
  have hlt : (s + t) % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  have hmod : (s + (t + 1)) % (k + 1) = ((s + t) % (k + 1) + 1) % (k + 1) := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
  rw [wrap_nat hk hlt (by omega)] at hmod
  by_cases hlast : (s + t) % (k + 1) = k
  · have hnext : (s + (t + 1)) % (k + 1) = 0 := by
      rw [hmod]; split_ifs <;> omega
    rw [hlast, hnext, ← hfcycle]
    exact hfstep k le_rfl
  · have hlt_k : (s + t) % (k + 1) < k := by omega
    have hnext : (s + (t + 1)) % (k + 1) = (s + t) % (k + 1) + 1 := by
      rw [hmod]; split_ifs <;> omega
    rw [hnext]
    exact hfstep _ hlt_k.le

lemma ring_inj {V : Type} (k : ℕ) (hk : 2 ≤ k) (A : V → V → Prop) (f : ℕ → V)
    (hAvoid : ∀ v m, 0 < m → m ≤ k → ¬ ∃ g : ℕ → V, g 0 = v ∧ g m = v ∧ ∀ i < m, A (g i) (g (i + 1)))
    (hfcycle : f (k + 1) = f 0) (hfstep : ∀ i ≤ k, A (f i) (f (i + 1))) :
    Set.InjOn f (Finset.range (k + 1) : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  have hlt : ∀ {a b : ℕ}, a < k + 1 → b < k + 1 → a < b → f a = f b → False := by
    intro a b ha hb hab hfab
    obtain ⟨g, hg0, hgm, hgstep⟩ := mod_circle_walk k hk A f hfcycle hfstep a (b - a)
    have ha_mod : a % (k + 1) = a := Nat.mod_eq_of_lt ha
    have hb_mod : (a + (b - a)) % (k + 1) = b := by
      rw [Nat.add_sub_of_le hab.le]
      exact Nat.mod_eq_of_lt hb
    rw [ha_mod] at hg0
    rw [hb_mod, ← hfab] at hgm
    exact hAvoid (f a) (b - a) (by omega) (by omega) ⟨g, hg0, hgm, hgstep⟩
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact hlt hi hj hab heq
  · exact hlt hj hi hab heq.symm

lemma ring_chord {V : Type} (k : ℕ) (hk : 2 ≤ k) (A : V → V → Prop) (f : ℕ → V)
    (hAvoid : ∀ v m, 0 < m → m ≤ k → ¬ ∃ g : ℕ → V, g 0 = v ∧ g m = v ∧ ∀ i < m, A (g i) (g (i + 1)))
    (hfcycle : f (k + 1) = f 0) (hfstep : ∀ i ≤ k, A (f i) (f (i + 1)))
    {i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) (hA : A (f i) (f j)) :
    j = (i + 1) % (k + 1) := by
  let d : ℕ := if j ≤ i then i - j else i + (k + 1) - j
  have hd_le : d ≤ k := by dsimp only [d]; split_ifs <;> omega
  have hd_mod : (j + d) % (k + 1) = i := by
    dsimp only [d]
    split_ifs with hji
    · rw [Nat.add_sub_of_le hji, Nat.mod_eq_of_lt hi]
    · rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  obtain ⟨g, hg0, hgd, hgstep⟩ := mod_circle_walk k hk A f hfcycle hfstep j d
  rw [Nat.mod_eq_of_lt hj] at hg0
  rw [hd_mod] at hgd
  have hclosed : ∃ g' : ℕ → V, g' 0 = f i ∧ g' (d + 1) = f i ∧ ∀ t < d + 1, A (g' t) (g' (t + 1)) := by
    refine ⟨fun t => if t = 0 then f i else g (t - 1), rfl, ?_, ?_⟩
    · simp [hgd]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [hg0, hA]
      · simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        have heq : t + 1 - 1 = t - 1 + 1 := by omega
        rw [heq]
        exact hgstep (t - 1) (by omega)
  have hdk : k < d + 1 := by
    by_contra hle
    exact hAvoid (f i) (d + 1) (by omega) (by omega) hclosed
  rw [wrap_nat hk hi (by omega)] at ⊢
  dsimp only [d] at hdk hd_le
  split_ifs at hdk hd_le ⊢ <;> omega

lemma ext_contact_window {V : Type} (k : ℕ) (hk : 2 ≤ k) (A : V → V → Prop) (f : ℕ → V)
    (hAvoid : ∀ v m, 0 < m → m ≤ k → ¬ ∃ g : ℕ → V, g 0 = v ∧ g m = v ∧ ∀ i < m, A (g i) (g (i + 1)))
    (hfcycle : f (k + 1) = f 0) (hfstep : ∀ i ≤ k, A (f i) (f (i + 1)))
    (w : V) {j i : ℕ} (hj : j < k + 1) (hi : i < k + 1) (hjw : A (f j) w) (hwi : A w (f i)) :
    (j + 1) % (k + 1) = i ∨ (j + 2) % (k + 1) = i := by
  let d : ℕ := if i ≤ j then j - i else j + (k + 1) - i
  have hd_le : d ≤ k := by dsimp only [d]; split_ifs <;> omega
  have hd_mod : (i + d) % (k + 1) = j := by
    dsimp only [d]
    split_ifs with hij
    · rw [Nat.add_sub_of_le hij, Nat.mod_eq_of_lt hj]
    · rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  obtain ⟨g, hg0, hgd, hgstep⟩ := mod_circle_walk k hk A f hfcycle hfstep i d
  rw [Nat.mod_eq_of_lt hi] at hg0
  rw [hd_mod] at hgd
  have hclosed : ∃ g' : ℕ → V, g' 0 = f i ∧ g' (d + 2) = f i ∧ ∀ t < d + 2, A (g' t) (g' (t + 1)) := by
    refine ⟨fun t => if t ≤ d then g t else if t = d + 1 then w else f i, ?_, ?_, ?_⟩
    · simp [hg0]
    · have h1 : ¬ (d + 2 ≤ d) := by omega
      simp [h1]
    · intro t ht
      by_cases htd : t + 1 ≤ d
      · have ht0 : t ≤ d := by omega
        simp only [ht0, htd, ite_true]
        exact hgstep t (by omega)
      · by_cases htd' : t = d
        · rw [htd']
          have h0 : d ≤ d := le_rfl
          have h1 : ¬ (d + 1 ≤ d) := by omega
          simp only [h0, h1, ite_true, ite_false, hgd]
          exact hjw
        · have ht1 : t = d + 1 := by omega
          rw [ht1]
          have h0 : ¬ (d + 1 ≤ d) := by omega
          have h1 : ¬ (d + 1 + 1 ≤ d) := by omega
          have h2 : d + 1 + 1 ≠ d + 1 := by omega
          simp only [h0, h1, h2, ite_true, ite_false]
          exact hwi
  have hdk : k < d + 2 := by
    by_contra hle
    exact hAvoid (f i) (d + 2) (by omega) (by omega) hclosed
  rw [wrap_nat hk hj (by omega), wrap_nat hk hj hk]
  dsimp only [d] at hdk hd_le
  split_ifs at hdk hd_le ⊢ <;> omega

lemma ext_contact_bounds (k : ℕ) (hk : 2 ≤ k) (J I : Finset ℕ)
    (hJ : ∀ j ∈ J, j < k + 1) (hI : ∀ i ∈ I, i < k + 1)
    (hwin : ∀ j ∈ J, ∀ i ∈ I, (j + 1) % (k + 1) = i ∨ (j + 2) % (k + 1) = i) :
    J.card = 0 ∨ I.card = 0 ∨ (J.card ≤ 2 ∧ I.card ≤ 2 ∧ J.card + I.card ≤ 3) := by
  by_cases hJ0 : J.card = 0
  · exact Or.inl hJ0
  · by_cases hI0 : I.card = 0
    · exact Or.inr (Or.inl hI0)
    · right; right
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ0)
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hI0)
      have hIsub : I ⊆ {(j₀ + 1) % (k + 1), (j₀ + 2) % (k + 1)} := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hwin j₀ hj₀ i hi with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      have hIle2 : I.card ≤ 2 := (Finset.card_le_card hIsub).trans (Finset.card_le_two)
      have hJsub : J ⊆ {(i₀ + k) % (k + 1), (i₀ + (k - 1)) % (k + 1)} := by
        intro j hj
        have hjlt := hJ j hj
        have hi0lt := hI i₀ hi₀
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hw := hwin j hj i₀ hi₀
        rw [wrap_nat hk hjlt (by omega), wrap_nat hk hjlt hk] at hw
        rw [wrap_nat hk hi0lt le_rfl, wrap_nat hk hi0lt (by omega)]
        split_ifs at hw ⊢ <;> omega
      have hJle2 : J.card ≤ 2 := (Finset.card_le_card hJsub).trans (Finset.card_le_two)
      refine ⟨hJle2, hIle2, ?_⟩
      by_contra hgt
      have hJ2 : J.card = 2 := by omega
      have hI2 : I.card = 2 := by omega
      have hJ_erase := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₀, hJ2]; omega : 0 < (J.erase j₀).card)
      obtain ⟨j₁, hj₁er⟩ := hJ_erase
      have hj₁ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁er).1
      have hj₁ : j₁ ∈ J := (Finset.mem_erase.mp hj₁er).2
      have hIsub1 : I ⊆ {(j₁ + 1) % (k + 1), (j₁ + 2) % (k + 1)} := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hwin j₁ hj₁ i hi with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      have hj₀lt := hJ j₀ hj₀
      have hj₁lt := hJ j₁ hj₁
      have hpair0 : {(j₀ + 1) % (k + 1), (j₀ + 2) % (k + 1)} = I := by
        have hne : (j₀ + 1) % (k + 1) ≠ (j₀ + 2) % (k + 1) := by
          rw [wrap_nat hk hj₀lt (by omega), wrap_nat hk hj₀lt hk]
          split_ifs <;> omega
        exact (Finset.eq_of_subset_of_card_le hIsub (by rw [Finset.card_pair hne, hI2])).symm
      have hpair1 : {(j₁ + 1) % (k + 1), (j₁ + 2) % (k + 1)} = I := by
        have hne : (j₁ + 1) % (k + 1) ≠ (j₁ + 2) % (k + 1) := by
          rw [wrap_nat hk hj₁lt (by omega), wrap_nat hk hj₁lt hk]
          split_ifs <;> omega
        exact (Finset.eq_of_subset_of_card_le hIsub1 (by rw [Finset.card_pair hne, hI2])).symm
      have h1in : (j₁ + 1) % (k + 1) ∈ ({(j₀ + 1) % (k + 1), (j₀ + 2) % (k + 1)} : Finset ℕ) := by
        rw [hpair0, ← hpair1]; simp
      have h2in : (j₁ + 2) % (k + 1) ∈ ({(j₀ + 1) % (k + 1), (j₀ + 2) % (k + 1)} : Finset ℕ) := by
        rw [hpair0, ← hpair1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
      rw [wrap_nat hk hj₁lt (by omega), wrap_nat hk hj₀lt (by omega),
          wrap_nat hk hj₀lt hk] at h1in
      rw [wrap_nat hk hj₁lt hk, wrap_nat hk hj₀lt (by omega),
          wrap_nat hk hj₀lt hk] at h2in
      split_ifs at h1in h2in <;> omega

end Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux

theorem Conjectures.CaccettaHaggkvist.ArcwiseRingFilter : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring A u v S ∧ Chordless A S ∧ Bill A x y S
    (2 ≤ k → ∀ A x y, Avoid A → Split A → Pair A x y → Rings A x y)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Vec Mass Tot Hit Act Flat Pair Split Chordless
    Ring Mouth Fan Level Exterior FanMass MaxMass Bill Rings
    hk2 A x y hAvoid hSplit ⟨⟨hxpos, hxAct⟩, ⟨hypos, hyAct⟩, hTotEq⟩ u v hAuv
  obtain ⟨⟨g, hg0, hgk, hgstep⟩, _⟩ := hSplit u v hAuv
  let f : ℕ → V := fun i => if i = 0 then u else g (i - 1)
  let S : Finset V := (Finset.range (k + 1)).image f
  have hf0 : f 0 = u := rfl
  have hf1 : f 1 = v := by simp [f, hg0]
  have hfcycle : f (k + 1) = f 0 := by simp [f, hgk]
  have hfstep : ∀ i ≤ k, A (f i) (f (i + 1)) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [f, hg0, hAuv]
    · have hi1 : i + 1 ≠ 0 := by omega
      dsimp only [f]
      simp only [hi0, hi1, ite_false]
      have heq : i + 1 - 1 = i - 1 + 1 := by omega
      rw [heq]
      exact hgstep (i - 1) (by omega)
  have hring : Ring A u v S := ⟨f, hf0, hf1, by simpa [hf0] using hfcycle, hfstep, rfl⟩
  have hinj : Set.InjOn f (Finset.range (k + 1) : Set ℕ) :=
    Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux.ring_inj k hk2 A f hAvoid hfcycle hfstep
  have hScard : S.card = k + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hchord : ∀ {i j : ℕ}, i < k + 1 → j < k + 1 → A (f i) (f j) → j = (i + 1) % (k + 1) :=
    fun hi hj hA => Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux.ring_chord k hk2 A f hAvoid hfcycle hfstep hi hj hA
  have hS_in_deg : ∀ w ∈ S, Mouth A S w = 1 := by
    intro w hw
    obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hw
    have hj : j < k + 1 := Finset.mem_range.mp hjr
    let pred : ℕ := if j = 0 then k else j - 1
    have hpred_lt : pred < k + 1 := by dsimp only [pred]; split_ifs <;> omega
    have hApred : A (f pred) (f j) := by
      dsimp only [pred]
      split_ifs with hj0
      · subst hj0; rw [← hfcycle]; exact hfstep k le_rfl
      · have heq : j - 1 + 1 = j := by omega
        have hstep := hfstep (j - 1) (by omega)
        rwa [heq] at hstep
    have hset : S ∩ Out (Rev A) (f j) = {f pred} := by
      ext z
      simp only [Finset.mem_inter, Out, Rev, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hAzj⟩
        obtain ⟨i, hir, rfl⟩ := Finset.mem_image.mp hzS
        have hi : i < k + 1 := Finset.mem_range.mp hir
        have hmod := hchord hi hj hAzj
        have hipred : i = pred := by
          dsimp only [pred] at hmod ⊢
          rw [Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux.wrap_nat hk2 hi (by omega)] at hmod
          split_ifs at hmod ⊢ <;> omega
        rw [hipred]
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem f (Finset.mem_range.mpr hpred_lt), hApred⟩
    dsimp only [Mouth]
    rw [hset, Finset.card_singleton]
  have hS_out_deg : ∀ w ∈ S, Mouth (Rev A) S w = 1 := by
    intro w hw
    obtain ⟨i, hir, rfl⟩ := Finset.mem_image.mp hw
    have hi : i < k + 1 := Finset.mem_range.mp hir
    let succ : ℕ := (i + 1) % (k + 1)
    have hsucc_lt : succ < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    have hAsucc : A (f i) (f succ) := by
      dsimp only [succ]
      by_cases hik : i = k
      · subst hik; simpa [Nat.mod_self, ← hfcycle] using hfstep i le_rfl
      · have hlt : i + 1 < k + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        exact hfstep i (by omega)
    have hset : S ∩ Out (Rev (Rev A)) (f i) = {f succ} := by
      ext z
      simp only [Finset.mem_inter, Out, Rev, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hAiz⟩
        obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hzS
        have hj : j < k + 1 := Finset.mem_range.mp hjr
        rw [hchord hi hj hAiz]
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem f (Finset.mem_range.mpr hsucc_lt), hAsucc⟩
    dsimp only [Mouth]
    rw [hset, Finset.card_singleton]
  have hchordless : Chordless A S := by
    refine ⟨hScard, ?_, hS_in_deg⟩
    intro w hw
    have h1 := hS_out_deg w hw
    dsimp only [Mouth, Rev] at h1
    exact h1
  have hkq_ne : (k : ℚ) ≠ 0 := by
    have : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have hone_dir : ∀ (R : Rel) (z : Vec), Flat R z → (∀ w ∈ S, Mouth R S w = 1) →
      Level z + 1 = ∑ w ∈ Exterior S, z w * ((Mouth R S w : ℚ) - 1) := by
    intro R z ⟨_, hzAct⟩ hdeg1
    have hhit : ∀ w, Hit R z w = Level z := fun w => by
      have hact := hzAct w
      dsimp only [Act] at hact
      dsimp only [Level]
      field_simp [hkq_ne]
      linarith
    have hsum_lhs : ∑ w ∈ S, Hit R z w = Tot z + 1 + Level z := by
      rw [Finset.sum_congr rfl fun w _ => hhit w, Finset.sum_const, hScard, nsmul_eq_mul]
      dsimp only [Level]
      push_cast
      field_simp [hkq_ne]
    have hsum_swap : ∑ w ∈ S, Hit R z w =
        Mass z S + ∑ w ∈ Exterior S, z w * (Mouth R S w : ℚ) := by
      calc ∑ w ∈ S, Hit R z w
          = ∑ w ∈ S, ∑ w' : V, if R w w' then z w' else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [Hit, Mass, Out]
            rw [Finset.sum_filter]
        _ = ∑ w' : V, ∑ w ∈ S, if R w w' then z w' else 0 := Finset.sum_comm
        _ = ∑ w' : V, z w' * (Mouth R S w' : ℚ) := by
            refine Finset.sum_congr rfl fun w' _ => ?_
            dsimp only [Mouth, Out, Rev]
            have hcnt : (∑ w ∈ S, if R w w' then z w' else 0) =
                z w' * ((S.filter (fun w => R w w')).card : ℚ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hseteq : S.filter (fun w => R w w') = S ∩ Finset.univ.filter (fun w => R w w') := by
              ext w; simp [Finset.mem_inter]
            rw [hcnt, hseteq]
        _ = (∑ w' ∈ S, z w' * (Mouth R S w' : ℚ)) + ∑ w' ∈ Exterior S, z w' * (Mouth R S w' : ℚ) := by
            dsimp only [Exterior]
            rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
        _ = Mass z S + ∑ w' ∈ Exterior S, z w' * (Mouth R S w' : ℚ) := by
            congr 1
            dsimp only [Mass]
            refine Finset.sum_congr rfl fun w' hw' => by rw [hdeg1 w' hw']; simp
    have htot_split : Tot z = Mass z S + Mass z (Exterior S) := by
      dsimp only [Tot, Mass, Exterior]
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hdiff : ∑ w ∈ Exterior S, z w * ((Mouth R S w : ℚ) - 1) =
        (∑ w ∈ Exterior S, z w * (Mouth R S w : ℚ)) - Mass z (Exterior S) := by
      dsimp only [Mass]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    linarith
  have heqx := hone_dir A x ⟨hxpos, hxAct⟩ hS_in_deg
  have heqy := hone_dir (Rev A) y ⟨hypos, hyAct⟩ hS_out_deg
  have hLevy : Level y = Level x := by dsimp only [Level]; rw [hTotEq]
  rw [hLevy] at heqy
  have hcomb : 2 * (Level x + 1) =
      ∑ w ∈ Exterior S, (x w * ((Mouth A S w : ℚ) - 1) + y w * ((Mouth (Rev A) S w : ℚ) - 1)) := by
    rw [Finset.sum_add_distrib]
    linarith
  have hpoint : ∀ w ∈ Exterior S,
      x w * ((Mouth A S w : ℚ) - 1) + y w * ((Mouth (Rev A) S w : ℚ) - 1) ≤
        max (x w) (y w) + x w * (Fan A S w : ℚ) + y w * (Fan (Rev A) S w : ℚ) := by
    intro w _
    let J : Finset ℕ := (Finset.range (k + 1)).filter (fun j => A (f j) w)
    let I : Finset ℕ := (Finset.range (k + 1)).filter (fun i => A w (f i))
    have hJcard : Mouth A S w = J.card := by
      dsimp only [Mouth, Out, Rev, S]
      have himg : (Finset.range (k + 1)).image f ∩ Finset.univ.filter (fun z => A z w) = J.image f := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, J]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hAw⟩; exact ⟨j, ⟨hj, hAw⟩, rfl⟩
        · rintro ⟨j, ⟨hj, hAw⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, hAw⟩
      rw [himg, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hIcard : Mouth (Rev A) S w = I.card := by
      dsimp only [Mouth, Out, Rev, S]
      have himg : (Finset.range (k + 1)).image f ∩ Finset.univ.filter (fun z => A w z) = I.image f := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, I]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hAw⟩; exact ⟨i, ⟨hi, hAw⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hAw⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hAw⟩
      rw [himg, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hbounds := Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux.ext_contact_bounds k hk2 J I
      (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (fun j hj i hi => Conjectures.CaccettaHaggkvist.ArcwiseRingFilterAux.ext_contact_window k hk2 A f
        hAvoid hfcycle hfstep w
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
    rw [← hJcard, ← hIcard] at hbounds
    have hxw := (hxpos w).le
    have hyw := (hypos w).le
    have hxmax : x w ≤ max (x w) (y w) := le_max_left _ _
    have hymax : y w ≤ max (x w) (y w) := le_max_right _ _
    have hfan_x : (Mouth A S w : ℚ) - 2 ≤ (Fan A S w : ℚ) := by
      dsimp only [Fan]
      by_cases h2 : 2 ≤ Mouth A S w
      · have : ((Mouth A S w - 2 : ℕ) : ℚ) = (Mouth A S w : ℚ) - 2 := by
          rw [Nat.cast_sub h2]; push_cast; rfl
        rw [this]
      · have hle1 : Mouth A S w ≤ 1 := by omega
        have h0 : Mouth A S w - 2 = 0 := by omega
        rw [h0]
        have : (Mouth A S w : ℚ) ≤ 1 := by exact_mod_cast hle1
        linarith
    have hfan_y : (Mouth (Rev A) S w : ℚ) - 2 ≤ (Fan (Rev A) S w : ℚ) := by
      dsimp only [Fan]
      by_cases h2 : 2 ≤ Mouth (Rev A) S w
      · have : ((Mouth (Rev A) S w - 2 : ℕ) : ℚ) = (Mouth (Rev A) S w : ℚ) - 2 := by
          rw [Nat.cast_sub h2]; push_cast; rfl
        rw [this]
      · have hle1 : Mouth (Rev A) S w ≤ 1 := by omega
        have h0 : Mouth (Rev A) S w - 2 = 0 := by omega
        rw [h0]
        have : (Mouth (Rev A) S w : ℚ) ≤ 1 := by exact_mod_cast hle1
        linarith
    have hfx_nn : 0 ≤ x w * (Fan A S w : ℚ) := mul_nonneg hxw (Nat.cast_nonneg _)
    have hfy_nn : 0 ≤ y w * (Fan (Rev A) S w : ℚ) := mul_nonneg hyw (Nat.cast_nonneg _)
    rcases hbounds with hJ0 | hI0 | ⟨hJ2, hI2, hsum3⟩
    · rw [hJ0]
      by_cases hI0' : Mouth (Rev A) S w = 0
      · rw [hI0']; simp; linarith
      · have h1 : (Mouth (Rev A) S w : ℚ) - 1 ≤ 1 + (Fan (Rev A) S w : ℚ) := by linarith
        have hm := mul_le_mul_of_nonneg_left h1 hyw
        simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one] at hm ⊢
        linarith
    · rw [hI0]
      by_cases hJ0' : Mouth A S w = 0
      · rw [hJ0']; simp; linarith
      · have h1 : (Mouth A S w : ℚ) - 1 ≤ 1 + (Fan A S w : ℚ) := by linarith
        have hm := mul_le_mul_of_nonneg_left h1 hxw
        simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one] at hm ⊢
        linarith
    · by_cases hJ1 : Mouth A S w ≤ 1
      · have hJ1_q : (Mouth A S w : ℚ) ≤ 1 := by exact_mod_cast hJ1
        have hI2_q : (Mouth (Rev A) S w : ℚ) ≤ 2 := by exact_mod_cast hI2
        have hx_np : x w * ((Mouth A S w : ℚ) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxw (by linarith)
        have hy_le : y w * ((Mouth (Rev A) S w : ℚ) - 1) ≤ y w := by nlinarith
        linarith
      · have hJeq2 : Mouth A S w = 2 := by omega
        have hIeq1 : Mouth (Rev A) S w ≤ 1 := by omega
        have hI1_q : (Mouth (Rev A) S w : ℚ) ≤ 1 := by exact_mod_cast hIeq1
        have hy_np : y w * ((Mouth (Rev A) S w : ℚ) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hyw (by linarith)
        rw [hJeq2]
        simp only [Nat.cast_ofNat]
        linarith
  have hbill : Bill A x y S := by
    dsimp only [Bill, MaxMass, FanMass]
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    rw [Finset.sum_add_distrib] at hcomb
    linarith
  exact ⟨S, hring, hchordless, hbill⟩
