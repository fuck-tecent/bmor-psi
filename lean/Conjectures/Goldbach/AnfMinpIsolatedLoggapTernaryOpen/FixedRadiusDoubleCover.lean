import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverIndependent
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverSide
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverExceptionBudget
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverCleanup
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverTrimmedShift

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open scoped Classical Topology

def HasFixedRadiusOriginalDoubleCover (A : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ N : ℤ, ∃ (P : Finset ℕ) (b : ℤ),
    (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) ∧
    ∀ v : ℤ, -(⌊A*x⌋₊ : ℤ) ≤ v → v ≤ ⌊A*x⌋₊ →
      (∃ p ∈ P, (p : ℤ) ∣ b+v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N-b+v)

theorem exists_independent_double_cover_residues {δ ξ M ε x : ℝ} {K : ℕ} {N : ℤ}
    (hξ : 1 < ξ) (hx : 0 < x) (hy : 0 < coverScaleY δ x) (hz : 0 < coverScaleZ δ x)
    (hzx : coverScaleZ δ x ≤ x/2)
    (hsc : ∀ j ∈ coverScaleIndices δ ξ x, 2*coverScaleY δ x/x ≤ ξ^j ∧
      ξ^j ≤ coverScaleY δ x/(ξ*coverScaleZ δ x))
    (hspare : 2*(x/(5*Real.log x)) ≤ (coverSparePrimes x).card)
    (a : ResidueChoices (coverSmallPrimes δ x)) (S V₁ V₃ : Finset ℤ) (u₁ u₃ : ℕ → ℕ)
    (hB₁ : (((coverSurvivorsOn S δ x (-N) 1 a) \ V₁).card:ℝ) ≤ x/(10*Real.log x))
    (hB₃ : (((coverSurvivorsOn S δ x (-N) 3 a) \ V₃).card:ℝ) ≤ x/(10*Real.log x))
    (hmiss₁ : (((paperCoverLaw δ ξ M ε K x (-N) 1 a V₁).uncovered u₁).card:ℝ) ≤ x/(10*Real.log x))
    (hmiss₃ : (((paperCoverLaw δ ξ M ε K x (-N) 3 a V₃).uncovered u₃).card:ℝ) ≤ x/(10*Real.log x)) :
    ∃ (P : Finset ℕ) (b : ℤ), (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) ∧
      ∀ v ∈ S, (∃ p ∈ P, (p : ℤ) ∣ b+v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N-b+v) := by
  let P := coverSmallPrimes δ x
  let l := coverStartLower δ K x
  let Q₁ := paperCoverSteps δ ξ M ε K x (-N) 1 a
  let Q₃ := paperCoverSteps δ ξ M ε K x (-N) 3 a
  let J₁ := paperCoverLength δ ξ M ε K x (-N) 1 a
  let J₃ := paperCoverLength δ ξ M ε K x (-N) 3 a
  let n₁ := fun q => l+(u₁ q:ℤ)
  let n₃ := fun q => l+(u₃ q:ℤ)
  let R := coverSparePrimes x
  have hq₁ (q : ℕ) (hq : q ∈ Q₁) := mem_paperCoverSteps_prime_interval hξ hy hz hx hsc hq
  have hq₃ (q : ℕ) (hq : q ∈ Q₃) := mem_paperCoverSteps_prime_interval hξ hy hz hx hsc hq
  have hp₀ (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℝ) ≤ coverScaleZ δ x := by
    have hh := mem_primesUpTo.mp hp
    exact ⟨hh.1,(Nat.cast_le.mpr hh.2).trans (Nat.floor_le hz.le)⟩
  have hPQ : Disjoint P (Q₁ ∪ Q₃) := by
    refine disjoint_left.mpr (fun p hp hq => ?_)
    have hh : coverScaleZ δ x < p :=
      (mem_union.mp hq).elim (fun h => (hq₁ p h).2.2.1) (fun h => (hq₃ p h).2.2.1)
    exact not_le_of_gt hh (hp₀ p hp).2
  have hQ : Disjoint Q₁ Q₃ := by
    refine disjoint_left.mpr (fun p h₁ h₃ => ?_)
    have hm₁ := (hq₁ p h₁).2.1
    have hm₃ := (hq₃ p h₃).2.1
    omega
  have hsmall (p : ℕ) (hp : p ∈ P ∪ Q₁ ∪ Q₃) : p.Prime ∧ (p:ℝ) ≤ x/2 := by
    rcases mem_union.mp hp with h | h
    · rcases mem_union.mp h with hp | hp
      · exact ⟨(hp₀ p hp).1,(hp₀ p hp).2.trans hzx⟩
      · exact ⟨(hq₁ p hp).1,(hq₁ p hp).2.2.2⟩
    · exact ⟨(hq₃ p h).1,(hq₃ p h).2.2.2⟩
  have hR : Disjoint (P ∪ Q₁ ∪ Q₃) R := by
    refine disjoint_left.mpr (fun p hp hr => ?_)
    exact not_lt_of_ge ((Nat.le_floor_iff (by positivity)).2 (hsmall p hp).2)
      (bounds_of_mem_coverSparePrimes hr).2.1
  have hprime (p : ℕ) (hp : p ∈ P ∪ Q₁ ∪ Q₃ ∪ R) : p.Prime ∧ (p : ℝ) ≤ x := by
    rcases mem_union.mp hp with h | h
    · exact ⟨(hsmall p h).1,(hsmall p h).2.trans (by linarith)⟩
    · have hh := bounds_of_mem_coverSparePrimes h
      exact ⟨hh.1,(Nat.cast_le.mpr hh.2.2).trans (Nat.floor_le hx.le)⟩
  have hleft : ((coverUncovered P S a Q₁ V₁ J₁ n₁).card:ℝ) ≤ x/(5*Real.log x) := by
    calc
      _ ≤ (((coverSurvivorsOn S δ x (-N) 1 a) \ V₁).card:ℝ) +
          (((paperCoverLaw δ ξ M ε K x (-N) 1 a V₁).uncovered u₁).card:ℝ) := by
        exact_mod_cast coverUncovered_card_le P S a Q₁ V₁ J₁ n₁
      _ ≤ _ := by convert add_le_add hB₁ hmiss₁ using 1; ring
  have hright : ((coverUncovered P S (reflectResidues P (-N) a) Q₃ V₃ J₃ n₃).card:ℝ) ≤
      x/(5*Real.log x) := by
    calc
      _ ≤ (((coverSurvivorsOn S δ x (-N) 3 a) \ V₃).card:ℝ) +
          (((paperCoverLaw δ ξ M ε K x (-N) 3 a V₃).uncovered u₃).card:ℝ) := by
        exact_mod_cast coverUncovered_card_le P S (reflectResidues P (-N) a) Q₃ V₃ J₃ n₃
      _ ≤ _ := by convert add_le_add hB₃ hmiss₃ using 1; ring
  obtain ⟨b,_,hb⟩ := exists_double_cover_residue P Q₁ Q₃ R S N a V₁ V₃ J₁ J₃ n₁ n₃
    hPQ hQ hR (fun p hp => (hprime p hp).1) (double_cover_cleanup_card_le hleft hright hspare)
  refine ⟨P ∪ Q₁ ∪ Q₃ ∪ R,b,hprime,?_⟩
  simpa only [zero_mul,add_zero] using hb 0

private theorem eventually_fixed_radius_double_cover_of_ge_one {A : ℝ} (hA : 1 ≤ A) :
    HasFixedRadiusOriginalDoubleCover A := by
  let ξ : ℝ := 2
  let M : ℝ := 7
  let ε : ℝ := 1/10
  let K : ℕ := 1000
  have hξ : 1 < ξ := by norm_num [ξ]
  have hM : 0 < M := by norm_num [M]
  have hε : 0 < ε := by norm_num [ε]
  have hK : 0 < K := by decide
  obtain ⟨C,hC,hmass⟩ := exists_trimmed_cover_mass_constant
  let D := Real.log (10*C*A)
  obtain ⟨δ,hδ,hδ₂,hD⟩ := exists_gabdullinCoverLimit_gt (M := M) (K := (K : ℝ))
    (by norm_num [M]) (by positivity) hξ D
  unfold HasFixedRadiusOriginalDoubleCover
  filter_upwards [eventually_gabdullin_common_shift_on (K := K) (trimmedCoverRange A)
      hδ hδ₂ hξ hK hε (show 6+5*ε < M by norm_num [ε,M]),
    eventually_trimmedCoverRange_subset hδ A, hmass hδ hδ₂ hξ hA,
    eventually_paper_sideCoverLaw_lower hδ hδ₂ hξ hM hε hK hD,
    eventually_coverExceptionBudget hδ hδ₂ hξ hM hε,
    eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ, eventually_mem_coverScaleIndices hδ hξ,
    eventually_coverCutoff_le_half hδ hδ₂, eventually_coverSparePrimes_card,
    eventually_gt_atTop (1 : ℝ)] with x hcommon htrim hmass hside hexc hr hindex hcut hspare hx
  intro N
  let S := trimmedCoverRange A x
  have hx₀ : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hy : 0 < coverScaleY δ x := hx₀.trans_le hr.1
  have hz : 0 < coverScaleZ δ x := (div_pos hx₀ hl).trans_le hr.2.2.2.1
  obtain ⟨a,hs,hboth⟩ := hcommon (-N)
  have select (i : ℕ) (hi : i = 1 ∨ i = 3) : ∃ (V : Finset ℤ) (u : ℕ → ℕ),
      (((coverSurvivorsOn S δ x (-N) i a) \ V).card : ℝ) ≤ x/(10*Real.log x) ∧
      (((paperCoverLaw δ ξ M ε K x (-N) i a V).uncovered u).card : ℝ) ≤ x/(10*Real.log x) := by
    obtain ⟨V,hV,hbad,hclean⟩ := hboth i hi
    have hV' := hV.trans (coverSurvivorsOn_subset htrim)
    obtain ⟨hm,hn,hd⟩ := hside (-N) i hi a V hV' hclean
    let L := paperCoverLaw δ ξ M ε K x (-N) i a V
    obtain ⟨u,_,hu⟩ := L.exists_independent_cover hm hn hd
    have hvol : (V.card : ℝ) ≤ C*(A*x)/Real.log x := calc
      _ ≤ ((coverSurvivorsOn S δ x (-N) i a).card : ℝ) := by exact_mod_cast card_le_card hV
      _ ≤ _ := by
        rcases hi with rfl | rfl
        · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hs.trans hmass)
        · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hs.trans hmass)
    have hbalance : Real.exp (-D) * (C*(A*x)/Real.log x) = x/(10*Real.log x) := by
      dsimp only [D]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    exact ⟨V,u,hbad.trans hexc,hu.trans ((mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le).trans_eq hbalance)⟩
  obtain ⟨V₁,u₁,hbad₁,hu₁⟩ := select 1 (Or.inl rfl)
  obtain ⟨V₃,u₃,hbad₃,hu₃⟩ := select 3 (Or.inr rfl)
  obtain ⟨P,b,hP,hb⟩ := exists_independent_double_cover_residues hξ hx₀ hy hz hcut
    (fun j hj => (hindex j).mp hj) hspare a S V₁ V₃ u₁ u₃ hbad₁ hbad₃ hu₁ hu₃
  exact ⟨P,b,hP,fun v h₁ h₂ => hb v (mem_Icc.mpr ⟨h₁,h₂⟩)⟩

theorem eventually_fixed_radius_double_cover (A : ℝ) : HasFixedRadiusOriginalDoubleCover A := by
  unfold HasFixedRadiusOriginalDoubleCover
  filter_upwards [eventually_fixed_radius_double_cover_of_ge_one (le_max_left 1 A),
    eventually_gt_atTop (0 : ℝ)] with x hcover hx
  intro N
  obtain ⟨P,b,hP,hb⟩ := hcover N
  have hh : ⌊A*x⌋₊ ≤ ⌊(max 1 A)*x⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
  exact ⟨P,b,hP,fun v lo hi => hb v (by omega) (by omega)⟩

end Goldbach.IsolatedLoggap
