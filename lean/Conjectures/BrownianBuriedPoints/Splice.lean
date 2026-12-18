import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Conjectures.BrownianBuriedPoints.Splice.LocalAccessMain

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.SpliceAux
open Conjectures.BrownianBuriedPoints.LocalAccessMain

theorem Conjectures.BrownianBuriedPoints.Splice : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let live (f : Ω) (C : Set ℂ) := (∃ x ∈ K (T f 1), C = D f 1 x) ∧ 0 < mass f 1 C
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ f in MeasureTheory.ae μ,
    ∀ C : Set ℂ, live f C → 0 < mass f c C → 0 < L {t | t ∈ Set.Icc c 1 ∧ X f t ∈ C} →
    let A := C ∩ (T f c ∩ (X f '' Set.Icc c 1))
    A.Countable → A.Nonempty → ∀ a b : ℚ, 0 < a → (a:ℝ) < c → c < (b:ℝ) → b < 1 →
    Disjoint (X f '' Set.Icc (a:ℝ) b) (closure C) →
    let U := T f a
    let V := X f '' Set.Icc (b:ℝ) 1
    A = C ∩ (U ∩ V) ∧ (∀ x ∈ C, x ∈ K (U ∪ V) ∧ connectedComponentIn (K (U ∪ V)) x = C) ∧
    (∀ g : ℝ → ℂ, ContinuousOn g (Set.Icc (a:ℝ) b) → g a = X f a → g b = X f b →
    C ⊆ K (U ∪ V ∪ (g '' Set.Icc (a:ℝ) b))) ∧
    (∀ Q : Set (ℝ × ℝ), Q.Countable → ∀ᶠ z in MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℂ),
    ∀ p ∈ Q, X f p.1 ≠ X f p.2 + z)
    ∧ (∀ B : Set ℂ, B.Countable → ∀ᶠ z in MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℂ),
    Disjoint B ((fun x : ℂ => x + z) '' V))) := by
  classical
  dsimp only
  intro P hP hB c _hc0 _hc1
  filter_upwards [ae_volume_T_eq_zero hB] with f hvol
  intro C ⟨⟨x₀, hx₀KT, hCeq⟩, _hmass1⟩ _hmassc _hmassc1 _hAcount _hAne a b ha0 hac hcb hb1 hdisj
  have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0.le
  have habR : (a : ℝ) ≤ (b : ℝ) := hac.le.trans hcb.le
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1.le
  have hC_sub_KT : C ⊆ K (T f 1) := by
    rw [hCeq]; exact connectedComponentIn_subset _ _
  have hC_conn : IsConnected C := by
    rw [hCeq]; exact isConnected_connectedComponentIn_iff.mpr hx₀KT
  have hC_KUV : C ⊆ K (T f (a : ℝ) ∪ X f '' Set.Icc (b : ℝ) 1) :=
    subset_K_of_disjoint_closed (continuous_X f) ha0R habR hb1R hC_sub_KT hdisj
  have hUV_sub_T : T f (a : ℝ) ∪ X f '' Set.Icc (b : ℝ) 1 ⊆ T f 1 := by
    refine Set.union_subset ?_ ?_
    · exact Set.image_mono (fun t ⟨h1, h2⟩ => ⟨h1, h2.trans (habR.trans hb1R)⟩)
    · exact Set.image_mono (fun t ⟨h1, h2⟩ => ⟨ha0R.trans (habR.trans h1), h2⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact conjunct1 f c C a b hac hcb hdisj
  · intro x hxC
    refine ⟨hC_KUV hxC, Set.Subset.antisymm ?_ ?_⟩
    · have hmono : connectedComponentIn (K (T f (a : ℝ) ∪ X f '' Set.Icc (b : ℝ) 1)) x ⊆
          connectedComponentIn (K (T f 1)) x :=
        connectedComponentIn_mono x (K_mono hUV_sub_T)
      have hx_comp : connectedComponentIn (K (T f 1)) x = C := by
        rw [hCeq] at hxC ⊢
        exact (connectedComponentIn_eq hxC).symm
      exact hmono.trans hx_comp.le
    · exact hC_conn.isPreconnected.subset_connectedComponentIn hxC hC_KUV
  · intro g _hg _hga _hgb
    exact hC_KUV.trans (K_mono Set.subset_union_left)
  · intro Q hQ
    exact conjunct4 f Q hQ
  · intro B hBcount
    exact conjunct5_of_volume_zero f b (ha0R.trans habR) hvol B hBcount
