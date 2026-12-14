import Mathlib
import Conjectures.CaccettaHaggkvist.InverseMarginals
import Conjectures.CaccettaHaggkvist.InverseAntichains
import Conjectures.CaccettaHaggkvist.EdgeReturnLength
import Conjectures.CaccettaHaggkvist.ComplementCutGain
import Conjectures.CaccettaHaggkvist.TerminalInmassCap
import Conjectures.CaccettaHaggkvist.IncomingSecondMoment
import Conjectures.CaccettaHaggkvist.MassWindow

theorem Conjectures.CaccettaHaggkvist.ReverseProfileTransfer : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Core : Rel → Prop := fun A => 2 ≤ k ∧ Avoid A ∧ Sat A ∧ Atomic A ∧ Atomic (Rev A) ∧ ∃ z, Strict A z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Rows : Table → Vec := fun C i => Tot (C i)
    let Cols : Table → Vec := fun C j => ∑ i, C i j
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    let Window : Vec → Prop := fun x => (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x)
    let Bounds : Rel → Vec → Prop := fun A x => Cuts A x ∧ Radial A x ∧ GlobalBound x ∧ Window x
    (∀ A C, Core A → Inverse A C → 3 ≤ k ∧ Bounds A (Rows C) ∧ Bounds (Rev A) (Cols C))) := by
  classical
  intro k V _ _
  dsimp only
  intro A C hCore hInv
  obtain ⟨hk, hAv, hSat, hAtF, hAtR, _⟩ := hCore
  have hPair := Conjectures.CaccettaHaggkvist.InverseMarginals k V A C hInv
  have hAnti := Conjectures.CaccettaHaggkvist.InverseAntichains k V A C hInv
  have hFlatF := hPair.1
  have hFlatR := hPair.2.1
  have hAntiF := hAnti.1
  have hAntiR := hAnti.2
  have hAv_rev : ∀ (R : V → V → Prop),
      (∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ i < m, R (f i) (f (i + 1))) →
      ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ i < m, R (f (i + 1)) (f i) := by
    rintro R hAvR v m hm1 hmk ⟨f, hf0, hfm, hfstep⟩
    refine hAvR v m hm1 hmk ⟨fun i => f (m - i), by simp [hfm], by simp [hf0], fun i hi => ?_⟩
    have hidx : m - (i + 1) + 1 = m - i := by omega
    have hstep := hfstep (m - (i + 1)) (by omega)
    rw [hidx] at hstep
    exact hstep
  have hAvR := hAv_rev A hAv
  have hSatR : ∀ i j, ¬ A j i →
      ¬ ∀ v m, 0 < m → m ≤ k →
        ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ r < m, (A (f (r + 1)) (f r) ∨ (f r = i ∧ f (r + 1) = j)) := by
    intro i j hnot hAvAdd
    apply hSat j i hnot
    have hrev := hAv_rev (fun v w => A w v ∨ (v = i ∧ w = j)) hAvAdd
    intro v m hm1 hmk ⟨f, hf0, hfm, hfstep⟩
    refine hrev v m hm1 hmk ⟨f, hf0, hfm, fun r hr => ?_⟩
    rcases hfstep r hr with h1 | ⟨h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h3, h2⟩
  have hSplitF := Conjectures.CaccettaHaggkvist.EdgeReturnLength k V hk A hAv hSat hAntiF
  have hCutsF := Conjectures.CaccettaHaggkvist.ComplementCutGain k V hk A (fun i => ∑ j, C i j) hAtF hFlatF
  have hRadF := Conjectures.CaccettaHaggkvist.TerminalInmassCap k V hk A (fun i => ∑ j, C i j) hAv hSat hSplitF hAtF hFlatF
  have hGlobF := Conjectures.CaccettaHaggkvist.IncomingSecondMoment k V hk A (fun i => ∑ j, C i j) hFlatF hRadF
  have hWinF := Conjectures.CaccettaHaggkvist.MassWindow k V hk A (fun i => ∑ j, C i j) hAv hFlatF hCutsF hGlobF
  have hSplitR := Conjectures.CaccettaHaggkvist.EdgeReturnLength k V hk (fun v w => A w v) hAvR hSatR hAntiR
  have hCutsR := Conjectures.CaccettaHaggkvist.ComplementCutGain k V hk (fun v w => A w v) (fun j => ∑ i, C i j) hAtR hFlatR
  have hRadR := Conjectures.CaccettaHaggkvist.TerminalInmassCap k V hk (fun v w => A w v) (fun j => ∑ i, C i j) hAvR hSatR hSplitR hAtR hFlatR
  have hGlobR := Conjectures.CaccettaHaggkvist.IncomingSecondMoment k V hk (fun v w => A w v) (fun j => ∑ i, C i j) hFlatR hRadR
  have hWinR := Conjectures.CaccettaHaggkvist.MassWindow k V hk (fun v w => A w v) (fun j => ∑ i, C i j) hAvR hFlatR hCutsR hGlobR
  exact ⟨hWinF.2.2, ⟨hCutsF, hRadF, hGlobF, hWinF.1, hWinF.2.1⟩, ⟨hCutsR, hRadR, hGlobR, hWinR.1, hWinR.2.1⟩⟩
