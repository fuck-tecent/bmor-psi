import Mathlib

-- Read the inverse identity columnwise. For the size obstruction, the
-- nonnegative sum of (9 x_i - total)^2 suffices at every order at most 9.
set_option maxHeartbeats 1300000 in

theorem Conjectures.CaccettaHaggkvist.RouteZeroTriangleCoreFloors : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Avoid3 : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ 3 → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act3 : Rel → Vec → Vec := fun A z i => (3 : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right3 : Rel → Table → Prop := fun A C => ∀ i j, Act3 A (fun t => C t j) i = if i = j then 1 else 0
    let Left3 : Rel → Table → Prop := fun A C => ∀ i j, Act3 (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse3 : Rel → Table → Prop := fun A C => Right3 A C ∧ Left3 A C ∧ ∀ i j, 0 ≤ C i j
    let Rows : Table → Vec := fun C i => Tot (C i)
    let Cols : Table → Vec := fun C j => ∑ i, C i j
    let Flat3 : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act3 A x i = 1
    let Pair3 : Rel → Vec → Vec → Prop := fun A x y => Flat3 A x ∧ Flat3 (Rev A) y ∧ Tot x = Tot y
    let Split3 : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u 3
    let Span3 : Rel → Prop := fun A => ∀ u v, Within A u v 3
    let Chordless3 : Rel → Finset V → Prop := fun A S => S.card = 4 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring3 : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f 4 = u ∧ (∀ i ≤ 3, A (f i) (f (i + 1))) ∧ S = (Finset.range 4).image f
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread3 : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + 3 * (Pred C U \ U).card
    let Tpose : Table → Table := fun C i j => C j i
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level3 : Vec → ℚ := fun x => (Tot x + 1) / (3 : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill3 : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level3 x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings3 : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring3 A u v S ∧ Chordless3 A S ∧ Bill3 A x y S
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate3 : ℚ := 1 - 1 / (3 : ℚ)
    let Cap3 : Vec → ℚ := fun x => (Tot x + 1) * Rate3 ^ 2 - 1
    let GlobalBound3 : Vec → Prop := fun x => Sq x + Level3 x * Tot x ≤ Cap3 x * Tot x
    let Radial3 : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap3 x
    let Cuts3 : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (3 : ℚ) * Mass x (S ∩ Out A v)
    let Swing3 : Rel → Vec → Vec → Prop := fun A x y => x = y ∨ ∃ i j, Hit A y i < Level3 x ∧ Level3 x < Hit A y j
    let Gaps3 : Rel → Prop := fun A => ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < 3 ∧ j < 3 ∧ 3 < i + j
    let Window3 : Vec → Prop := fun x => (Fintype.card V : ℚ) ≤ (2 : ℚ) * Tot x ∧ 1 ≤ (2 : ℚ) * (Cap3 x - Level3 x)
    let Bounds3 : Rel → Vec → Prop := fun A x => Cuts3 A x ∧ Radial3 A x ∧ GlobalBound3 x ∧ Window3 x
    let Geometry3 : Rel → Vec → Vec → Prop := fun A x y => Split3 A ∧ Span3 A ∧ Gaps3 A ∧ Rings3 A x y
    let Profile3 : Rel → Table → Prop := fun A C => Avoid3 A ∧ Inverse3 A C ∧ Spread3 C ∧ Spread3 (Tpose C) ∧ Pair3 A (Rows C) (Cols C) ∧ Swing3 A (Rows C) (Cols C) ∧ Bounds3 A (Rows C) ∧ Bounds3 (Rev A) (Cols C) ∧ Geometry3 A (Rows C) (Cols C)
    let ActK : ℕ → Rel → Vec → Vec := fun k A z i => (k : ℚ) * Hit A z i - Tot z
    let InvK : ℕ → Rel → Table → Prop := fun k A C =>
      (∀ i j, ActK k A (fun t => C t j) i = if i = j then 1 else 0) ∧
      (∀ i j, ActK k (Rev A) (C i) j = if i = j then 1 else 0) ∧
      ∀ i j, 0 ≤ C i j
    (∀ k d A C, 2 ≤ k → (∀ v, (Out A v).card = d ∧ (Out (Rev A) v).card = d) → InvK k A C → Fintype.card V < k * d) ∧
    (∀ A C, Profile3 A C →
      (25 : ℚ) ≤ (2 : ℚ) * Tot (Rows C) ∧
      10 ≤ Fintype.card V ∧
      ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → Lapse A u v 2 ∧ Lapse A v u 2)) := by
  classical
  intro V _ ne Rel Out Rev Walk Avoid3 Lapse Within Vec Mass Tot Hit Act3
    Table Right3 Left3 Inverse3 Rows Cols Flat3 Pair3 Split3 Span3 Chordless3 Ring3
    Pred Spread3 Tpose Mouth Fan Level3 Exterior FanMass MaxMass Bill3 Rings3 Sq Rate3
    Cap3 GlobalBound3 Radial3 Cuts3 Swing3 Gaps3 Window3 Bounds3 Geometry3 Profile3 ActK InvK
  constructor
  · intro k d A C _ reg inv
    let j := Classical.arbitrary V
    let x := fun v => C v j
    have pos : 0 ≤ Tot x := Finset.sum_nonneg fun i _ => inv.2.2 i j
    have flux : (∑ i, Hit A x i) = (d : ℚ) * Tot x := by
      simp only [Hit, Mass, Out, Finset.sum_filter, Tot, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change ((Out (Rev A) y).card:ℚ) * x y = _
      rw [(reg y).2]
    have one : (k:ℚ) * ((d:ℚ) * Tot x) - (Fintype.card V:ℚ) * Tot x = 1 := by
      rw [← flux, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_sub_distrib]
      change (∑ i, ActK k A x i) = 1
      simp [x,inv.1]
    by_contra! bad
    have le : (k:ℚ) * d ≤ (Fintype.card V:ℚ) := by exact_mod_cast bad
    nlinarith only [one, mul_le_mul_of_nonneg_right le pos]
  · intro A C pr
    let x := Rows C
    have win := pr.2.2.2.2.2.2.1.2.2.2.2
    have gb := pr.2.2.2.2.2.2.1.2.2.1
    change _ ≤ 2 * (Cap3 x - Level3 x) at win
    change Sq x + Level3 x * Tot x ≤ Cap3 x * Tot x at gb
    dsimp only [Cap3,Level3,Rate3] at win gb
    have mass : (25:ℚ) ≤ 2 * Tot x := by linarith only [win]
    refine ⟨mass, ?_, ?_⟩
    · by_contra! few
      have le : (Fintype.card V:ℚ) ≤ 9 := by exact_mod_cast (show Fintype.card V ≤ 9 by omega)
      have variance : 0 ≤ ∑ i, (81 * x i ^ 2 - 18 * x i * Tot x + (Tot x)^2) := by
        apply Finset.sum_nonneg
        intro i _
        nlinarith only [sq_nonneg (9*x i - Tot x)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at variance
      change 0 ≤ 81 * Sq x - 18 * Tot x * Tot x + _ at variance
      nlinarith only [variance, gb, mass, mul_le_mul_of_nonneg_right le (sq_nonneg (Tot x))]
    · intro u v h a b
      obtain ⟨i,j,hi,hj,li,lj,ui,uj,_⟩ := pr.2.2.2.2.2.2.2.2.2.2.1 u v h a b
      obtain rfl : i = 2 := by omega
      obtain rfl : j = 2 := by omega
      exact ⟨hi,hj⟩
