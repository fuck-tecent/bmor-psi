import Mathlib
import Conjectures.CaccettaHaggkvist.ConditionalProfileJoin
import Conjectures.CaccettaHaggkvist.StrictEncoding

-- Specialize the community profile obstruction at the actual ceiling.
-- A profile forces k ≥ 3, while the given degree bound forces k ≤ 3.
set_option maxHeartbeats 2400000 in

theorem Conjectures.CaccettaHaggkvist.TriangleCoreConditionalEliminator : (by
  classical
  let Out (V : Type) [Fintype V] (A : V → V → Prop) (v : V) : Finset V := Finset.univ.filter (A v)
  let Rev (V : Type) (A : V → V → Prop) (v w : V) : Prop := A w v
  let Walk (V : Type) (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
    ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
  let Avoid3 (V : Type) (A : V → V → Prop) : Prop := ∀ v m, 0 < m → m ≤ 3 → ¬ Walk V A m v v
  let Lapse (V : Type) (A : V → V → Prop) (u v : V) (m : ℕ) : Prop := Walk V A m u v ∧ ∀ i < m, ¬ Walk V A i u v
  let Within (V : Type) (A : V → V → Prop) (u v : V) (m : ℕ) : Prop := ∃ i ≤ m, Walk V A i u v
  let Mass (V : Type) (z : V → ℚ) (S : Finset V) : ℚ := ∑ i ∈ S, z i
  let Tot (V : Type) [Fintype V] (z : V → ℚ) : ℚ := ∑ i, z i
  let Hit (V : Type) [Fintype V] (A : V → V → Prop) (z : V → ℚ) (i : V) : ℚ := Mass V z (Out V A i)
  let Act3 (V : Type) [Fintype V] (A : V → V → Prop) (z : V → ℚ) (i : V) : ℚ := (3 : ℚ) * Hit V A z i - Tot V z
  let Right3 (V : Type) [Fintype V] (A : V → V → Prop) (C : V → V → ℚ) : Prop :=
    ∀ i j, Act3 V A (fun t => C t j) i = if i = j then 1 else 0
  let Left3 (V : Type) [Fintype V] (A : V → V → Prop) (C : V → V → ℚ) : Prop :=
    ∀ i j, Act3 V (Rev V A) (C i) j = if i = j then 1 else 0
  let Inverse3 (V : Type) [Fintype V] (A : V → V → Prop) (C : V → V → ℚ) : Prop :=
    Right3 V A C ∧ Left3 V A C ∧ ∀ i j, 0 ≤ C i j
  let Rows (V : Type) [Fintype V] (C : V → V → ℚ) (i : V) : ℚ := Tot V (C i)
  let Cols (V : Type) [Fintype V] (C : V → V → ℚ) (j : V) : ℚ := ∑ i, C i j
  let Flat3 (V : Type) [Fintype V] (A : V → V → Prop) (x : V → ℚ) : Prop :=
    (∀ i, 0 < x i) ∧ ∀ i, Act3 V A x i = 1
  let Pair3 (V : Type) [Fintype V] (A : V → V → Prop) (x y : V → ℚ) : Prop :=
    Flat3 V A x ∧ Flat3 V (Rev V A) y ∧ Tot V x = Tot V y
  let Split3 (V : Type) (A : V → V → Prop) : Prop := ∀ u v, A u v → Lapse V A v u 3
  let Span3 (V : Type) (A : V → V → Prop) : Prop := ∀ u v, Within V A u v 3
  let Chordless3 (V : Type) [Fintype V] (A : V → V → Prop) (S : Finset V) : Prop :=
    S.card = 4 ∧ (∀ v ∈ S, (S ∩ Out V A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out V (Rev V A) v).card = 1)
  let Ring3 (V : Type) (A : V → V → Prop) (u v : V) (S : Finset V) : Prop :=
    ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f 4 = u ∧ (∀ i ≤ 3, A (f i) (f (i + 1))) ∧ S = (Finset.range 4).image f
  let Pos (V : Type) [Fintype V] (z : V → ℚ) : Finset V := Finset.univ.filter (fun v => 0 < z v)
  let Pred (V : Type) [Fintype V] (C : V → V → ℚ) (U : Finset V) : Finset V :=
    Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
  let Spread3 (V : Type) [Fintype V] (C : V → V → ℚ) : Prop :=
    ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred V C U).card + 3 * (Pred V C U \ U).card
  let Tpose (V : Type) (C : V → V → ℚ) (i j : V) : ℚ := C j i
  let Mouth (V : Type) [Fintype V] (A : V → V → Prop) (S : Finset V) (w : V) : ℕ := (S ∩ Out V (Rev V A) w).card
  let Fan (V : Type) [Fintype V] (A : V → V → Prop) (S : Finset V) (w : V) : ℕ := Mouth V A S w - 2
  let Level3 (V : Type) [Fintype V] (x : V → ℚ) : ℚ := (Tot V x + 1) / (3 : ℚ)
  let Exterior (V : Type) [Fintype V] (S : Finset V) : Finset V := Finset.univ \ S
  let FanMass (V : Type) [Fintype V] (A : V → V → Prop) (x : V → ℚ) (S : Finset V) : ℚ :=
    ∑ w ∈ Exterior V S, x w * (Fan V A S w : ℚ)
  let MaxMass (V : Type) (x y : V → ℚ) (S : Finset V) : ℚ := ∑ w ∈ S, max (x w) (y w)
  let Bill3 (V : Type) [Fintype V] (A : V → V → Prop) (x y : V → ℚ) (S : Finset V) : Prop :=
    2 * (Level3 V x + 1) ≤ MaxMass V x y (Exterior V S) + FanMass V A x S + FanMass V (Rev V A) y S
  let Rings3 (V : Type) [Fintype V] (A : V → V → Prop) (x y : V → ℚ) : Prop :=
    ∀ u v, A u v → ∃ S, Ring3 V A u v S ∧ Chordless3 V A S ∧ Bill3 V A x y S
  let Sq (V : Type) [Fintype V] (x : V → ℚ) : ℚ := ∑ v, x v ^ 2
  let Rate3 : ℚ := 1 - 1 / (3 : ℚ)
  let Cap3 (V : Type) [Fintype V] (x : V → ℚ) : ℚ := (Tot V x + 1) * Rate3 ^ 2 - 1
  let GlobalBound3 (V : Type) [Fintype V] (x : V → ℚ) : Prop :=
    Sq V x + Level3 V x * Tot V x ≤ Cap3 V x * Tot V x
  let Radial3 (V : Type) [Fintype V] (A : V → V → Prop) (x : V → ℚ) : Prop :=
    ∀ u, x u + Hit V (Rev V A) x u ≤ Cap3 V x
  let Cuts3 (V : Type) [Fintype V] (A : V → V → Prop) (x : V → ℚ) : Prop :=
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass V x S ≤ (3 : ℚ) * Mass V x (S ∩ Out V A v)
  let Swing3 (V : Type) [Fintype V] (A : V → V → Prop) (x y : V → ℚ) : Prop :=
    x = y ∨ ∃ i j, Hit V A y i < Level3 V x ∧ Level3 V x < Hit V A y j
  let Gaps3 (V : Type) (A : V → V → Prop) : Prop :=
    ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse V A u v i ∧ Lapse V A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < 3 ∧ j < 3 ∧ 3 < i + j
  let Window3 (V : Type) [Fintype V] (x : V → ℚ) : Prop :=
    (Fintype.card V : ℚ) ≤ (2 : ℚ) * Tot V x ∧ 1 ≤ (2 : ℚ) * (Cap3 V x - Level3 V x)
  let Bounds3 (V : Type) [Fintype V] (A : V → V → Prop) (x : V → ℚ) : Prop :=
    Cuts3 V A x ∧ Radial3 V A x ∧ GlobalBound3 V x ∧ Window3 V x
  let Geometry3 (V : Type) [Fintype V] (A : V → V → Prop) (x y : V → ℚ) : Prop :=
    Split3 V A ∧ Span3 V A ∧ Gaps3 V A ∧ Rings3 V A x y
  let Profile3 (V : Type) [Fintype V] (A : V → V → Prop) (C : V → V → ℚ) : Prop :=
    Avoid3 V A ∧ Inverse3 V A C ∧ Spread3 V C ∧ Spread3 V (Tpose V C) ∧ Pair3 V A (Rows V C) (Cols V C) ∧
    Swing3 V A (Rows V C) (Cols V C) ∧ Bounds3 V A (Rows V C) ∧ Bounds3 V (Rev V A) (Cols V C) ∧ Geometry3 V A (Rows V C) (Cols V C)
  let Puncture3 (V : Type) [Fintype V] (C : V → V → ℚ) : Prop :=
    ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ Pos V (fun v => C v j) ≠ Finset.univ ∧
      Fintype.card V ≤ (Pred V C {j}).card + 3 * (Pred V C {j} \ {j}).card
  let Cover (V : Type) (C : V → V → ℚ) : Prop := ∀ i j, 0 < C i j
  let Limit3 (V : Type) [Fintype V] (C : V → V → ℚ) : Prop :=
    ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧
      (q * C j j = C j i → Fintype.card V ≤ (Pos V (fun v => C v i - q * C v j)).card + 3 * (Pos V (fun v => C v i - q * C v j) \ {i}).card)
  let Rigid3 (V : Type) [Fintype V] (A : V → V → Prop) : Prop :=
    ∀ z : V → ℚ, (∀ i, 0 ≤ Act3 V A z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i
  let Cycle (V : Type) (A : V → V → Prop) (m : ℕ) : Prop :=
    ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  let Prem (V : Type) [Fintype V] (A : V → V → Prop) (r : ℕ) : Prop :=
    0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out V A i).card
  exact (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (C : V → V → ℚ),
      Profile3 V A C → Puncture3 V C → False) →
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (C : V → V → ℚ),
      Profile3 V A C → Cover V C → Limit3 V C → Rigid3 V A → False) →
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      Prem V A r → Fintype.card V ≤ 3 * r → Cycle V A 2 ∨ Cycle V A 3)) := by
  classical
  intro Out Rev Walk Avoid3 Lapse Within Mass Tot Hit Act3 Right3 Left3 Inverse3
    Rows Cols Flat3 Pair3 Split3 Span3 Chordless3 Ring3 Pos Pred Spread3 Tpose
    Mouth Fan Level3 Exterior FanMass MaxMass Bill3 Rings3 Sq Rate3 Cap3 GlobalBound3
    Radial3 Cuts3 Swing3 Gaps3 Window3 Bounds3 Geometry3 Profile3 Puncture3 Cover
    Limit3 Rigid3 Cycle Prem hp hd V _ _ A r p h
  have weighted (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 3) (W : Type) [Fintype W] [Nonempty W]
      (B : W → W → Prop) (avoid : ∀ v m, 0 < m → m ≤ k → ¬ Walk W B m v v)
      (z : W → ℚ) (hz : ∀ i, 0 ≤ z i) (pos : 0 < Tot W z) :
      ∃ i, 0 < z i ∧ (k:ℚ) * Hit W B z i - Tot W z ≤ 0 := by
    refine Conjectures.CaccettaHaggkvist.ConditionalProfileJoin k W hl ?_ B avoid z hz pos
    intro U _ _
    dsimp only
    intro D C profile
    have low := profile.1
    obtain rfl : k = 3 := by omega
    have hcore : Profile3 U D C := by
      have h0 := profile.2
      simp only [Nat.cast_ofNat, show (3:ℚ) - 1 = 2 by norm_num] at h0
      exact h0
    exact ⟨hp U D C hcore, hd U D C hcore⟩
  have hr := p.1
  have bound : (Fintype.card V + r - 1) / r ≤ 3 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hr]
    omega
  by_contra miss
  have fail : ¬ ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle V A m := by
    rintro ⟨m,m2,mk,c⟩
    rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
    · exact miss (.inl c)
    · exact miss (.inr c)
  obtain ⟨h2,W,inst,inh,B,hB,z,hz,hact⟩ :=
    Conjectures.CaccettaHaggkvist.StrictEncoding _ V A r p rfl fail
  let _ := inst
  let _ := inh
  obtain ⟨i,_,hi⟩ := weighted _ h2 bound W B hB z (fun j => (hz j).le)
    (Finset.sum_pos (fun j _ => hz j) Finset.univ_nonempty)
  exact (hact i).not_ge hi
