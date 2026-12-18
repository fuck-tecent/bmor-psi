import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualLevels
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualMixed
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.IncrementGrowth

/-!
Schedules of the two Fourier bounds used by the masked mixed test.
The Selberg normalization follows @zhengjieji, Seven (108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold NumberField Real
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open WedgeGrid ConeSelection

lemma positive_cell_bound {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) (hT : 0 < T) (hh : 0 < h)
    (hc : 0 < c) : 0 < C := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < q.cell.card by rw [cell,coneCell_card]; positivity)
  have hb := (q.hbal x hx (x + shiftedPosition z q.b₀ 0)
    (by simpa only [add_sub_cancel_left] using q.hpositions 0)).2
    (Classical.arbitrary (InfinitePlace K))
  exact lt_of_lt_of_le hc (le_of_mul_le_mul_right (hb.1.trans hb.2) (by positivity))

namespace Cut

variable (cut : Cut) (r : Margin) {m D : ℕ} [NeZero D] {θ κ u : ℝ} {z : O} {ε δ c C : ℝ}

omit [NeZero D] in
lemma stop_sizes (D A : ℕ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ cutoff D A t ∧ (cutoff D A t:ℝ) ≤ t^(power D A) ∧
      cutoff D A t ≤ cut.stop t ∧ (scaleT t:ℝ)^3 ≤ exp (selLog t) ∧
      (scaleT t:ℝ)^3 < (c*(8*(scaleT t:ℝ)))^8 := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [cut.increment_levels,scaleT_log,(cutoff_atTop D A).eventually
    (eventually_ge_atTop 1),small_power (power D A),selLog_bounds,eventually_ge_atTop (0:ℝ),
    ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp ht).eventually
      (eventually_gt_atTop (1/(c*8)^8))]
    with t hh hT hcut hpow hlog ht' hhigh
  have hX : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hT.1
  have hM : (cutoff D A t:ℝ) ≤ t^(power D A) := Nat.floor_le (by positivity)
  have h₁ : cutoff D A t ≤ scaleT t := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine hM.trans (hpow.2.trans ((le_log_iff_exp_le hX).mp ?_))
    linarith only [hT.2.1,show 0 ≤ t^100 by positivity]
  have h₂ : scaleT t ≤ (scaleT t)^2 := Nat.le_self_pow (by decide) _
  refine ⟨hcut,hM,((h₁.trans h₂).trans hh.1).trans hh.2.1,?_,?_⟩
  · rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    linarith only [hT.2.2,hlog.1,show 0 ≤ t^100 by positivity]
  have h₃ : 1 < (c*8)^8 * (scaleT t:ℝ)^5 := (div_lt_iff₀' (by positivity)).mp hhigh
  rw [← mul_assoc,mul_pow,show (8:ℕ)=5+3 by rfl,pow_add (scaleT t:ℝ) 5 3,← mul_assoc]
  exact lt_mul_of_one_lt_left (by positivity) h₃

lemma mixed_inputs_aux (p : Plan m D selWalkPower) (z : O) (hc : 0 < c)
    (hs : ∀ᶠ t : ℝ in atTop, ∀ i : Fin D,
      1 ≤ r.levels D t i ∧
      (scaleT t:ℝ)^(cut.d/16) * r.levels D t i ≤ cut.start t ∧
      cut.start t ≤ cut.stop t ∧ (cut.stop t:ℝ) ≤ (scaleT t:ℝ)^3) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε δ C} (q : FiberShell m z ε δ c C t),
      let M := cutoff D p.A t
      let A := selUpper M (cut.stop t)
      let J := q.selSmall M
      (∀ i, 1 ≤ r.levels D t i ∧ r.levels D t i ≤ cut.stop t ∧ r.levels D t i ≤ r.level 1 t) ∧
      1 ≤ M ∧ (M:ℝ) ≤ t^(power D p.A) ∧ (cut.stop t:ℝ) ≤ (scaleT t:ℝ)^3 ∧
      (∀ P ∈ A ∪ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t) ∧
        (P.absNorm:ℝ) < (c*(8*(scaleT t:ℝ)))^8) ∧ Disjoint J A ∧ Disjoint A q.selFixed := by
  filter_upwards [hs,cut.stop_sizes D p.A hc,scaleT_log,slot_level p.A D m z p.long_int]
    with t hs hcut hT hslot ε δ C q
  obtain ⟨hM,hM',hE,hX,hc'⟩ := hcut
  obtain ⟨hp,hfix,hA,hJ⟩ := q.sel_sets hslot.1 hslot.2.1 hE
  have h₃ := (hs 0).2.2.2
  refine ⟨?_,hM,hM',h₃,?_,?_,hfix.mono_left subset_union_left⟩
  · intro i
    obtain ⟨h₁,h₂,h₃,_⟩ := hs i
    have hu := cut.drop
    have h₄ : 1 ≤ (scaleT t:ℝ)^(cut.d/16) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hT.1) (by positivity)
    refine ⟨h₁,le_trans ?_ h₃,?_⟩
    · exact Nat.cast_le (α:=ℝ) |>.mp
        ((le_mul_of_one_le_left (Nat.cast_nonneg _) h₄).trans h₂)
    exact Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gateLevel_le i)
        (Real.log_natCast_nonneg (shellX (scaleT t)))) r.up.le))
  · intro P hP
    have hh := (Nat.cast_le.mpr (hp P hP).2).trans h₃
    exact ⟨(hp P hP).1,hh.trans hX,hh.trans_lt hc'⟩
  exact disjoint_left.mpr fun P hP hP' => (not_le_of_gt (hA P hP')) (hJ P hP)

set_option maxHeartbeats 800000 in
theorem mixed_schedule_aux (h : DualBudget (cut.s/120) 1 κ u) (p : Plan m D selWalkPower)
    (hm : 0 < m) (hz : z ≠ 0) (hθ : 0 < θ) (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (R : ℕ)
    (hs : ∀ᶠ t : ℝ in atTop, ∀ i : Fin D,
      let T : ℝ := scaleT t
      let I := r.levels D t i
      1 ≤ I ∧ T^(cut.d/16)*I ≤ cut.start t ∧ cut.start t ≤ cut.stop t ∧
      (cut.stop t:ℝ) ≤ T^3 ∧ (((cut.stop t*I:ℕ):ℝ)^2 ≤ T^(8+u/2)) ∧
      (gateLevel D i ≤ 1-cut.d → (((cut.stop t*I:ℕ):ℝ)^2 ≤ T^(8:ℝ)))) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4) (i : Fin D),
      let M := cutoff D p.A t
      let W := q.dualLift g.n (dualMixed (q.selSmall M) (selUpper M (cut.stop t))
        (cut.start t) (cut.stop t) (r.levels D t i) (shiftedPosition z q.b₀ j))
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t) W
        (if gateLevel D i ≤ 1-cut.d then min (θ/120) 1 else cut.s/120) ξ) * t^R ≤
        q.density * totalMass (q.F g.n) := by
  by_cases hC : 0 < C
  · obtain ⟨κ',u',h'⟩ := DualBudget.exists_of_pos (show 0 < min (θ/120) 1 by positivity)
      (min_le_right _ _) zero_lt_one
    have hi := cut.mixed_inputs_aux r p z hc (hs.mono fun t ht i =>
      ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩)
    filter_upwards [hi,hs,scaleT_log,cut.stop_sizes D p.A hc,
      slot_level p.A D m z p.long_int,
      h.mixed cut.drop cut.drop_le_one hm hz hδ he he' hc hC R (power D p.A),
      h'.mixed cut.drop cut.drop_le_one hm hz hδ he he' hc hC R (power D p.A)]
      with t hi hs hT hcut hslot hhi hlo q g inst j i
    let M := cutoff D p.A t
    let A := selUpper M (cut.stop t)
    let J := q.selSmall M
    obtain ⟨_,_,hM,hstop,_,hdis,_⟩ := hi q
    obtain ⟨hp,hfix,_,_⟩ := q.sel_sets hslot.1 hslot.2.1 hcut.2.2.1
    rw [union_comm] at hp hfix
    have hX : 1 ≤ (scaleT t:ℝ) := Nat.one_le_cast.mpr hT.1
    have hPrime (P) (hP : P ∈ J ∪ A) := (hp P hP).1
    have hN (P) (hP : P ∈ J ∪ A) : (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10 :=
      ((Nat.cast_le.mpr (hp P hP).2).trans hstop).trans (pow_le_pow_right₀ hX (by decide))
    have hJ (P) (hP : P ∈ J) : (P.absNorm:ℝ) ≤ t^(power D p.A) :=
      (Nat.cast_le.mpr (q.selSmall_mem hP).2).trans hM
    obtain ⟨hI,hL,hLE,hE,hh,hl⟩ := hs i
    dsimp only
    split
    · rename_i hgate
      refine hlo q g j hPrime hN hJ hdis hfix hI hL hLE hE ((hl hgate).trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [h'.width])
    exact hhi q g j hPrime hN hJ hdis hfix hI hL hLE hE hh
  filter_upwards [scaleT_log,scaleT_atTop.eventually (gridSide_bounds hδ)]
    with t ht hh q
  exact (hC (positive_cell_bound q ht.1 hh.1 hc)).elim

theorem mixed_inputs (hd : cut.d ≤ u/100)
    (p : Plan m D selWalkPower) (z : O) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε δ C} (q : FiberShell m z ε δ c C t),
      let M := cutoff D p.A t
      let A := selUpper M (cut.stop t)
      let J := q.selSmall M
      (∀ i, 1 ≤ r.levels D t i ∧ r.levels D t i ≤ cut.stop t ∧ r.levels D t i ≤ r.level 1 t) ∧
      1 ≤ M ∧ (M:ℝ) ≤ t^(power D p.A) ∧ (cut.stop t:ℝ) ≤ (scaleT t:ℝ)^3 ∧
      (∀ P ∈ A ∪ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t) ∧
        (P.absNorm:ℝ) < (c*(8*(scaleT t:ℝ)))^8) ∧ Disjoint J A ∧ Disjoint A q.selFixed := by
  refine cut.mixed_inputs_aux r p z hc ?_
  filter_upwards [cut.mixed_levels r hd D] with t ht i
  exact ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩

/-- The shorter gates use the global low threshold. The longest gates can
only contribute at the fixed cutoff scale, which permits a wider sieve. -/
theorem mixed_schedule (h : DualBudget (cut.s/120) 1 κ u) (hd : cut.d ≤ u/100)
    (p : Plan m D selWalkPower) (hm : 0 < m) (hz : z ≠ 0) (hθ : 0 < θ) (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4) (i : Fin D),
      let M := cutoff D p.A t
      let W := q.dualLift g.n (dualMixed (q.selSmall M) (selUpper M (cut.stop t))
        (cut.start t) (cut.stop t) (r.levels D t i) (shiftedPosition z q.b₀ j))
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t) W
        (if gateLevel D i ≤ 1-cut.d then min (θ/120) 1 else cut.s/120) ξ) * t^R ≤
        q.density * totalMass (q.F g.n) :=
  cut.mixed_schedule_aux r h p hm hz hθ hδ he he' hc R (cut.mixed_levels r hd D)

end Cut
end
end Twenty
