import Mathlib

namespace Conjectures.CaccettaHaggkvist.ContactChargeCapAux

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
      have h2 : d + 2 ≠ d + 1 := by omega
      simp [h1, h2]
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

end Conjectures.CaccettaHaggkvist.ContactChargeCapAux

theorem Conjectures.CaccettaHaggkvist.ContactChargeCap : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Extra : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 1
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let RepeatMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Extra A S w : ℚ)
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    (2 ≤ k → ∀ A f x y, Avoid A → Word A f → Pair A x y → RepeatMass A x (SetOf f) + RepeatMass (Rev A) y (SetOf f) ≤ MaxMass x y (Exterior (SetOf f)) + FanMass A x (SetOf f) + FanMass (Rev A) y (SetOf f))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Vec Mass Tot Hit Act Flat Pair Word SetOf Mouth Extra Fan
    Exterior RepeatMass FanMass MaxMass hk2 A f x y hAvoid ⟨hfcycle, hfstep⟩ ⟨⟨hxpos, _⟩, ⟨hypos, _⟩, _⟩
  let S : Finset V := SetOf f
  have hinj : Set.InjOn f (Finset.range (k + 1) : Set ℕ) :=
    Conjectures.CaccettaHaggkvist.ContactChargeCapAux.ring_inj k hk2 A f hAvoid hfcycle hfstep
  have hpoint : ∀ w ∈ Exterior S,
      x w * (Extra A S w : ℚ) + y w * (Extra (Rev A) S w : ℚ) ≤
        max (x w) (y w) + x w * (Fan A S w : ℚ) + y w * (Fan (Rev A) S w : ℚ) := by
    intro w _
    let J : Finset ℕ := (Finset.range (k + 1)).filter (fun j => A (f j) w)
    let I : Finset ℕ := (Finset.range (k + 1)).filter (fun i => A w (f i))
    have hJcard : Mouth A S w = J.card := by
      dsimp only [Mouth, Out, Rev, S, SetOf]
      have himg : (Finset.range (k + 1)).image f ∩ Finset.univ.filter (fun u => A u w) = J.image f := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, J]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hAw⟩; exact ⟨j, ⟨hj, hAw⟩, rfl⟩
        · rintro ⟨j, ⟨hj, hAw⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, hAw⟩
      rw [himg, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hIcard : Mouth (Rev A) S w = I.card := by
      dsimp only [Mouth, Out, Rev, S, SetOf]
      have himg : (Finset.range (k + 1)).image f ∩ Finset.univ.filter (fun u => A w u) = I.image f := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, I]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hAw⟩; exact ⟨i, ⟨hi, hAw⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hAw⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hAw⟩
      rw [himg, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hbounds := Conjectures.CaccettaHaggkvist.ContactChargeCapAux.ext_contact_bounds k hk2 J I
      (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (fun j hj i hi => Conjectures.CaccettaHaggkvist.ContactChargeCapAux.ext_contact_window k hk2 A f
        hAvoid hfcycle hfstep w
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
    rw [← hJcard, ← hIcard] at hbounds
    have hxw := (hxpos w).le
    have hyw := (hypos w).le
    have hxmax : x w ≤ max (x w) (y w) := le_max_left _ _
    have hymax : y w ≤ max (x w) (y w) := le_max_right _ _
    have hfx_nn : 0 ≤ x w * (Fan A S w : ℚ) := mul_nonneg hxw (Nat.cast_nonneg _)
    have hfy_nn : 0 ≤ y w * (Fan (Rev A) S w : ℚ) := mul_nonneg hyw (Nat.cast_nonneg _)
    have hex_le_x : (Extra A S w : ℚ) ≤ 1 + (Fan A S w : ℚ) := by
      dsimp only [Extra, Fan]
      exact_mod_cast (by omega : Mouth A S w - 1 ≤ 1 + (Mouth A S w - 2))
    have hex_le_y : (Extra (Rev A) S w : ℚ) ≤ 1 + (Fan (Rev A) S w : ℚ) := by
      dsimp only [Extra, Fan]
      exact_mod_cast (by omega : Mouth (Rev A) S w - 1 ≤ 1 + (Mouth (Rev A) S w - 2))
    rcases hbounds with hJ0 | hI0 | ⟨hJ2, hI2, hsum3⟩
    · have hex0 : Extra A S w = 0 := by dsimp only [Extra]; omega
      rw [hex0, Nat.cast_zero, mul_zero, zero_add]
      have hm := mul_le_mul_of_nonneg_left hex_le_y hyw
      linarith
    · have hey0 : Extra (Rev A) S w = 0 := by dsimp only [Extra]; omega
      rw [hey0, Nat.cast_zero, mul_zero, add_zero]
      have hm := mul_le_mul_of_nonneg_left hex_le_x hxw
      linarith
    · have hsum_ex : Extra A S w + Extra (Rev A) S w ≤ 1 := by
        dsimp only [Extra]; omega
      rcases Nat.eq_zero_or_pos (Extra A S w) with hx0 | hxpos'
      · have hy1 : Extra (Rev A) S w ≤ 1 := by omega
        have hy1q : (Extra (Rev A) S w : ℚ) ≤ 1 := by exact_mod_cast hy1
        rw [hx0, Nat.cast_zero, mul_zero, zero_add]
        have hm := mul_le_mul_of_nonneg_left hy1q hyw
        linarith
      · have hy0 : Extra (Rev A) S w = 0 := by omega
        have hx1 : Extra A S w ≤ 1 := by omega
        have hx1q : (Extra A S w : ℚ) ≤ 1 := by exact_mod_cast hx1
        rw [hy0, Nat.cast_zero, mul_zero, add_zero]
        have hm := mul_le_mul_of_nonneg_left hx1q hxw
        linarith
  dsimp only [RepeatMass, MaxMass, FanMass]
  have hsum := Finset.sum_le_sum hpoint
  dsimp only [S] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  exact hsum
