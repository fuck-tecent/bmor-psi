import Conjectures.BrownianBuriedPoints.Excursions.Topo
import Conjectures.BrownianBuriedPoints.Excursions.StrongMarkovLoop

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsTopo
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open Conjectures.BrownianBuriedPoints.ExcursionsStrongMarkov

theorem Conjectures.BrownianBuriedPoints.Excursions : (by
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
    let thin (S : Set ℂ) := ∀ A : Set ℂ, A ⊆ S → IsCompact A → IsConnected A → A.Subsingleton
    let sw (f : Ω) (J : Set ℝ) (S C : Set ℂ) :=
    ∃ p ∈ C, p ∉ S ∧ ∃ s ∈ J, ∃ t ∈ J, s < t ∧ X f s = p ∧ X f t = p ∧
    let U := connectedComponentIn Sᶜ p
    let A := J ∩ (X f ⁻¹' U)
    t ∉ connectedComponentIn A s ∧ ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < s ∧ s < b ∧
    X f a ∈ frontier U ∧ X f b ∈ frontier U ∧ Set.MapsTo (X f) (Set.Ioo a b) U
    ∀ a b c d : ℚ, 0 ≤ a → a < b → b < c → c < d → d ≤ 1 →
    ∀ᶠ f in MeasureTheory.ae μ, thin (K (T f 1)) →
    let J := Set.Icc (a:ℝ) b
    let Q := Set.Icc (c:ℝ) d
    let A := X f '' J
    let B := X f '' Q
    ∀ C : Set ℂ, C ⊆ K (T f 1) → IsConnected C → ¬ C.Subsingleton →
    Disjoint (X f '' (I \ (J ∪ Q))) (closure C) → (C \ A).Nonempty → (C \ B).Nonempty →
    ∀ x ∈ C ∩ (A ∩ B), x ∈ closure (C \ A) → x ∈ closure (C \ B) →
    (∃ r : ℝ, 0 < r ∧ (C ∩ (A ∩ B) ∩ Metric.ball x r).Subsingleton) →
    sw f J B C ∨ sw f Q A C) := by
  classical
  dsimp only
  intro P hP hB a b c d ha hab hbc hcd _hd1
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbcR : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
  have hcdR : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
  filter_upwards [ae_corridor_at_all_excursion_endpoints hB.toIsPreBrownianReal haR habR hbcR hcdR]
    with f ⟨hends, hfwd, hbwd⟩
  intro _hthin C hC_sub_KT hC_conn _hC_not_sub hdisj _hCA _hCB x ⟨hxC, hxA, hxB⟩ hx_clA hx_clB
    ⟨r, hr, hiso⟩
  by_contra hnot
  have hnot_swJ : ¬ Sw (X f) (Set.Icc (a : ℝ) (b : ℝ)) (X f '' Set.Icc (c : ℝ) (d : ℝ)) C :=
    fun h => hnot (Or.inl h)
  have hnot_swQ : ¬ Sw (X f) (Set.Icc (c : ℝ) (d : ℝ)) (X f '' Set.Icc (a : ℝ) (b : ℝ)) C :=
    fun h => hnot (Or.inr h)
  have hC_sub_AB : C ⊆ X f '' Set.Icc (a : ℝ) (b : ℝ) ∪ X f '' Set.Icc (c : ℝ) (d : ℝ) := by
    intro z hzC
    have hzT : z ∈ X f '' Set.Icc (0 : ℝ) 1 := (hC_sub_KT hzC).1
    rcases hzT with ⟨t, htI, rfl⟩
    by_cases htJQ : t ∈ Set.Icc (a : ℝ) (b : ℝ) ∪ Set.Icc (c : ℝ) (d : ℝ)
    · rcases htJQ with hJ | hQ
      · exact Or.inl ⟨t, hJ, rfl⟩
      · exact Or.inr ⟨t, hQ, rfl⟩
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨t, ⟨htI, htJQ⟩, rfl⟩ (subset_closure hzC)
  have hA_closed : IsClosed (X f '' Set.Icc (a : ℝ) (b : ℝ)) :=
    (isCompact_Icc.image (continuous_X f)).isClosed
  have hB_closed : IsClosed (X f '' Set.Icc (c : ℝ) (d : ℝ)) :=
    (isCompact_Icc.image (continuous_X f)).isClosed
  have hendJ := excursion_endpoint_of_not_sw (continuous_X f) habR hB_closed
    hends.1 hends.2.1 hC_conn hC_sub_AB hxC hxA hxB hx_clB hr hiso hnot_swJ
  have hC_sub_BA : C ⊆ X f '' Set.Icc (c : ℝ) (d : ℝ) ∪ X f '' Set.Icc (a : ℝ) (b : ℝ) :=
    hC_sub_AB.trans (Set.union_comm _ _).subset
  have hiso_sym : (C ∩ (X f '' Set.Icc (c : ℝ) (d : ℝ) ∩ X f '' Set.Icc (a : ℝ) (b : ℝ)) ∩
      Metric.ball x r).Subsingleton :=
    hiso.anti fun z ⟨⟨hz1, hzB, hzA⟩, hz2⟩ => ⟨⟨hz1, hzA, hzB⟩, hz2⟩
  have hendQ := excursion_endpoint_of_not_sw (continuous_X f) hcdR hA_closed
    hends.2.2.1 hends.2.2.2 hC_conn hC_sub_BA hxC hxB hxA hx_clA hr hiso_sym hnot_swQ
  obtain ⟨Γ, y, hΓ_conn, hxΓ, hyΓ, hyx, hΓ_avoid⟩ :=
    excursion_arc_of_endpoint (continuous_X f) hxA hendQ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr hyx)
  rcases hendJ with ⟨q, hqa, hqb, hqB, hne, hXinf⟩ | ⟨q, hqa, hqb, hqB, hne, hXsup⟩
  · have hcorr := hfwd q hqa hqb hqB hne m
    rw [hXinf] at hcorr
    obtain ⟨z, hzΓ, hzx, ⟨t, ⟨ht1, ht2⟩, rfl⟩⟩ :=
      corridor_hit_of_hasRationalCorridor hcorr hΓ_conn hxΓ hyΓ hm.le
    have hq_le_inf : (q : ℝ) ≤
        sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)} :=
      le_csInf hne fun u hu => hu.1.1
    exact hΓ_avoid (X f t) hzΓ hzx ⟨t, ⟨hqa.le.trans (hq_le_inf.trans ht1), ht2⟩, rfl⟩
  · have hcorr := hbwd q hqa hqb hqB hne m
    rw [hXsup] at hcorr
    have hsup_le_q :
        sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)} ≤ (q : ℝ) :=
      csSup_le hne fun u hu => hu.1.2
    obtain ⟨z, hzΓ, hzx, hzA⟩ :=
      corridor_hit_rev_of_hasRationalCorridor haR (by linarith) le_rfl habR.le
        hcorr hΓ_conn hxΓ hyΓ hm.le
    exact hΓ_avoid z hzΓ hzx hzA
