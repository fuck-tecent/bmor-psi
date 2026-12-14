import Conjectures.Goldbach.Ogp00ElliottAll.Part06
import Conjectures.Goldbach.Ogp00ElliottAll.Part04
import Conjectures.Goldbach.Ogp00ElliottAll.Part01
import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Data.Finset.Sort
import Conjectures.Goldbach.Ogp00ElliottAll.Part07
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Conjectures.Goldbach.Ogp00ElliottAll.Part03
import Conjectures.Goldbach.Ogp00ElliottAll.Part08

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionSupply
namespace AllScalesEPSElliott

open Filter Finset Real
open scoped Topology

noncomputable section

private theorem interval_mem {a b : ℝ} (ha : 0 ≤ a) {ones : Bool} {p : ℕ} :
    p ∈ modFiveInterval ones a b ↔
      a < p ∧ (p:ℝ) ≤ b ∧ p.Prime ∧ decide (p % 5=1) = ones := by
  rw [modFiveInterval, mem_filter, mem_Ioc, Nat.floor_lt ha]
  constructor
  · rintro ⟨⟨ha,hb⟩,hp,hm⟩
    exact ⟨ha,(Nat.le_floor_iff' hp.ne_zero).mp hb,hp,hm⟩
  · rintro ⟨ha,hb,hp,hm⟩
    exact ⟨⟨ha,Nat.le_floor hb⟩,hp,hm⟩

theorem centeredPrimeBand_mass (h : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ i < bandCount L W,
      W ≤ primeMass (centeredPrimeBand L W 1 i) ∧
      primeMass (centeredPrimeBand L W 1 i) ≤ 2*W := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp (modFive_interval_reciprocal h)
  have ht := ((tendsto_exp_atTop.comp tendsto_exp_atTop).comp
    (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<199/200))))
  filter_upwards [ht.eventually_ge_atTop a₀,eventually_ge_atTop (1:ℝ)] with L hL hL1 i hi
  let t := (199/200)*log L + 6*W*i
  let T := t+6*W
  have ht₀ : a₀ ≤ epsScale (t-1) := by
    apply hL.trans (epsScale_mono ?_)
    dsimp [t]; have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have hw0 : 0 ≤ 6*W := by linarith only [hW]
    linarith only [mul_nonneg hw0 hi0]
  have hu : primeBandEdge L W (i+1) = exp T := by
    unfold primeBandEdge T t
    push_cast
    congr 1
    ring
  have hl : primeBandEdge L W i = exp t := rfl
  have hlast : primeBandEdge L W (i+1) ≤ L := by
    apply le_trans _ (last_primeBandEdge_le hL1 (by linarith only [hW]))
    unfold primeBandEdge
    gcongr
    exact_mod_cast hi
  have htT : t ≤ T-1 := by dsimp [T]; linarith only [hW]
  have h₁ : modFiveInterval true (epsScale t) (epsScale (T-1)) ⊆ centeredPrimeBand L W 1 i := by
    intro p hp
    obtain ⟨hpt,hpT,hpp,hm⟩ := (interval_mem (exp_pos _).le).mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
    have hpY : log p < primeBandEdge L W (i+1) := by
      rw [hu, log_lt_iff_lt_exp hp0]
      exact hpT.trans_lt (exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith)))
    refine mem_filter.mpr ⟨mem_primesTo.mpr ⟨hpp, (log_le_iff_le_exp hp0).mp
      (hpY.le.trans hlast)⟩,of_decide_eq_true hm,?_,hpY,hpp.not_dvd_one⟩
    rw [hl,le_log_iff_exp_le hp0]
    exact hpt.le
  have h₂ : centeredPrimeBand L W 1 i ⊆ modFiveInterval true (epsScale (t-1)) (epsScale T) := by
    intro p hp
    obtain ⟨hpp,hm,hlo,hhi,_⟩ := mem_filter.mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primesTo.mp hpp).1.pos
    apply (interval_mem (exp_pos _).le).mpr
    rw [hl,le_log_iff_exp_le hp0] at hlo
    rw [hu,log_lt_iff_lt_exp hp0] at hhi
    exact ⟨(exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith : t-1<t))).trans_le hlo,
      hhi.le,(mem_primesTo.mp hpp).1,decide_eq_true hm⟩
  have H₁ := ha₀ _ (ht₀.trans (epsScale_mono (by linarith : t-1 ≤ t)))
    _ (epsScale_mono htT) true
  have H₂ := ha₀ _ ht₀ _ (epsScale_mono (by linarith only [htT] : t-1 ≤ T)) true
  simp only [epsScale,Real.log_exp,↓reduceIte] at H₁ H₂
  dsimp [T] at H₁ H₂
  exact ⟨(by dsimp only [epsScale,T]; linarith only [(abs_le.mp H₁).1,hW] : W ≤ _).trans (primeMass_mono h₁),
    (primeMass_mono h₂).trans (by dsimp only [epsScale,T]; linarith only [(abs_le.mp H₂).2,hW])⟩

theorem selected_primeBandEdge_sum {L W : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W)
    (S : Finset ℕ) (hS : S ⊆ range (bandCount L W)) :
    ∑ i ∈ S, primeBandEdge L W (i+1) < 2*L := by
  have hw : 0 < W := by linarith only [hW]
  have hn (n : ℕ) : ∑ i ∈ range n, primeBandEdge L W (i+1) < 2*primeBandEdge L W n := by
    induction n with
    | zero => simp [primeBandEdge,exp_pos]
    | succ n ih =>
      have he : primeBandEdge L W (n+1) = primeBandEdge L W n * exp (6*W) := by
        rw [primeBandEdge,primeBandEdge,← exp_add]
        push_cast
        congr 1
        ring
      have h2 : 2 ≤ exp (6*W) := by linarith only [Real.add_one_le_exp (6*W),hW]
      have hh := mul_le_mul_of_nonneg_left h2 (exp_nonneg ((199/200)*log L+6*W*n))
      change primeBandEdge L W n * 2 ≤ primeBandEdge L W n * exp (6*W) at hh
      rw [sum_range_succ,he]
      linarith only [ih,hh]
  apply (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => exp_nonneg _)).trans_lt
  exact (hn _).trans_le (mul_le_mul_of_nonneg_left (last_primeBandEdge_le hL hw) (by norm_num))

theorem actual_good_band_selection {L W X : ℝ} (hW : 10 ≤ W) (hM : 25 ≤ bandCount L W)
    (hX : exp L ≤ X) (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) (hsmall : max (amplitudeDefect f X) (amplitudeDefect g X)
      ≤ (1 / (200000*W))*log L) :
    let P := centeredPrimeBand L W 1
    let E := fun i => bandDefect (P i) (fun p => ‖f p * g p‖)
    let M := bandCount L W
    8 * ((range M).filter (fun i => W/100 < E i)).card ≤ M ∧
      ∃ S ⊆ range M, S.card = M/2 ∧ ∀ i ∈ S, E i ≤ W/100 := by
  intro P E M
  have hP (i : ℕ) : P i ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans hX⟩
  have hpair : ((range M : Finset ℕ) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact centeredPrimeBand_disjoint (by linarith only [hW]) _ h
    · exact (centeredPrimeBand_disjoint (by linarith only [hW]) _ h).symm
  have hf' (p : ℕ) (hp : p ∈ primesTo X) : ‖f p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hf.2.1 p (mem_primesTo.mp hp).1.pos⟩
  have hg' (p : ℕ) (hp : p ∈ primesTo X) : ‖g p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hg.2.1 p (mem_primesTo.mp hp).1.pos⟩
  apply good_band_selection hW hM
  · intro i _
    apply sum_nonneg
    intro p hp
    change 0 ≤ (1 - ‖f p * g p‖) / p
    rw [norm_mul]
    exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right (norm_nonneg _)
      (hg' _ (hP i hp)).2).trans (hf' _ (hP i hp)).2)) (Nat.cast_nonneg p)
  · have hs := sum_bandDefect_le (range M) P (primesTo X) (fun i _ => hP i) hpair _ _ hf' hg'
    change ∑ i ∈ range M, bandDefect (P i) (fun p => ‖f p‖ * ‖g p‖) ≤
      amplitudeDefect f X + amplitudeDefect g X at hs
    simp only [E,norm_mul]
    linarith only [hs,(max_le_iff.mp hsmall).1,(max_le_iff.mp hsmall).2]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGraph
namespace AllScalesEPSElliott.Stage2Graph

open Finset Filter Real
open scoped Topology
noncomputable section

def selectedGraph (X L W : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ) : Data where
  X := X
  L := L
  W := W
  J := s.card
  h := h
  l := l
  b := b
  bands i := centeredPrimeBand L W 1 (s.orderEmbOfFin rfl i)
  Q := paddingPrimes L 100 1

private theorem edge_lower {W L : ℝ} (hw : 0 ≤ W) (hL : 0 < L) (i : ℕ) :
    L^(199/200 : ℝ) ≤ primeBandEdge L W i := by
  rw [rpow_def_of_pos hL,primeBandEdge,exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hw) (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]

set_option maxRecDepth 4096 in
theorem selectedGraph_admissible (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, 25 ≤ bandCount L W ∧
      ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ), exp (L^A) ≤ X →
      1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) → 1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      s ⊆ range (bandCount L W) → s.card = bandCount L W / 2 →
      (selectedGraph X L W h l b s).Admissible A := by
  have hw : 0 < W := by linarith only [hW]
  have ht := (tendsto_log_atTop.atTop_div_const (show 0 < 1200*W by positivity)).eventually_ge_atTop 25
  have hlarge := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,centeredPrimeBand_mass hθ hW,hlarge,eventually_gt_atTop (1:ℝ)]
    with L ht hmass hlarge hL
  have hm : 25 ≤ bandCount L W := Nat.le_floor ht
  refine ⟨hm,?_⟩
  intro A X h l b s hX hh hh' hl hl' hS hcard
  let I := s.orderEmbOfFin (k:=s.card) rfl
  let G := selectedGraph X L W h l b s
  have hLp := zero_lt_one.trans hL
  have hsm : L^(1/100 : ℝ) ≤ L := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL.le (show (1/100:ℝ) ≤ 1 by norm_num)
  have hidx (i : Fin s.card) := mem_range.mp (hS (s.orderEmbOfFin_mem rfl i))
  have hfloor : (s.card:ℝ) ≤ log L/(1200*W) := by
    apply le_trans (Nat.cast_le.mpr (hcard ▸ Nat.div_le_self _ _))
    exact Nat.floor_le (div_nonneg (log_nonneg hL.le) (by positivity))
  have hY (i : Fin s.card) (p : ℕ) (hp : p ∈ G.bands i) :
      p.Prime ∧ p % 5=1 ∧ L^(199/200 : ℝ) ≤ log p ∧ log p ≤ primeBandEdge L W (I i+1) ∧ log p ≤ L := by
    obtain ⟨hp',hm,hlo,hhi,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp hp'
    exact ⟨hpp,hm,(edge_lower hw.le hLp _).trans hlo,hhi.le,
      (log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mpr hpe⟩
  have hq (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Prime ∧ L < (p:ℝ) := by
    rcases mem_union.mp hp with hq | hp
    · obtain ⟨hr,hg,_,_⟩ := mem_filter.mp hq
      have hpow : L ≤ L^(100:ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hL.le (show 1 ≤ (100:ℕ) by decide)
      exact ⟨(mem_primesTo.mp hr).1,hpow.trans_lt hg⟩
    · obtain ⟨i,_,hpi⟩ := mem_biUnion.mp hp
      have hi := hY i p hpi
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at hlarge
      exact ⟨hi.1,(log_lt_log_iff hLp (by exact_mod_cast hi.1.pos)).mp
        (by linarith only [hlarge,hi.2.2.1,hv])⟩
  refine ⟨hL.le,hX,hh,hh',hl,(hl'.trans hsm).trans (by change L ≤ exp L; linarith only [add_one_le_exp L]),?_,?_,?_,
    ?_,hfloor,?_,fun i => primeBandEdge L W (I i+1),?_,hY⟩
  · change paddingPrimes L 100 1 = _
    apply filter_congr
    intro p hp
    simp [selectedGraph,(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  · intro p hp
    obtain ⟨hpp,hpl⟩ := hq p hp
    apply hpp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hpp.dvd_mul.mp hd with hlp | hhp
    · exact (not_le_of_gt (hl'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hl hlp)
    · exact (not_le_of_gt (hh'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hh hhp)
  · intro i j hij
    have hn : I i ≠ I j := I.injective.ne hij
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact centeredPrimeBand_disjoint hw.le _ hh
    · exact (centeredPrimeBand_disjoint hw.le _ hh).symm
  · change 1 ≤ s.card
    omega
  · intro i
    exact hmass _ (hidx i)
  · change (∑ i, (fun j : s => primeBandEdge L W (j.val+1)) (s.orderIsoOfFin rfl i)) < _
    have he := (s.orderIsoOfFin (k:=s.card) rfl).toEquiv.sum_comp (fun j : s => primeBandEdge L W (j.val+1))
    exact he.trans_lt ((sum_coe_sort s (fun j : ℕ => primeBandEdge L W (j+1))).trans_lt
      (selected_primeBandEdge_sum hL.le hW s hS))

end
end AllScalesEPSElliott.Stage2Graph

-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassSupply
namespace AllScalesEPSElliott.Stage2Graph

open Filter Finset Real
open scoped Topology

noncomputable section

private theorem selected_prod (s : Finset ℕ) (F : ℕ → ℝ) :
    (∏ i : Fin s.card, F (s.orderEmbOfFin rfl i)) = ∏ i ∈ s, F i :=
  ((s.orderIsoOfFin rfl).toEquiv.prod_comp (fun j : s => F j.val)).trans (prod_coe_sort s F)

theorem exists_selected_graph_mass (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (f g : ℕ → ℂ),
      1 ≤ A → exp (L^A) ≤ X → 1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) →
      1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let lam := 1/(200000*W)
      max (amplitudeDefect f X) (amplitudeDefect g X) ≤ lam*log L →
      ∃ s ⊆ range (bandCount L W), s.card = ⌊log L/(2400*W)⌋₊ ∧
        let G := selectedGraph X L W h l b s
        G.Admissible A ∧ 0 < L^(-11*lam)*(G.S*G.V)/2 ∧
          L^(-11*lam)*(G.S*G.V)/2 ≤ G.fullDivisibilityMass f g := by
  filter_upwards [selectedGraph_admissible hθ hW,Data.fullDivisibilityMass_retained hθ,
    centeredPrimeBand_mass hθ hW,eventually_ge_atTop (1:ℝ)] with L hgraph hret hmass hL
  intro A X h l b f g hA hX hh hh' hl hl' hf hg lam hsmall
  have heX : exp L ≤ X := (exp_le_exp.mpr (by simpa using rpow_le_rpow_of_exponent_le hL hA)).trans hX
  obtain ⟨_,s,hs,hcard,hgood⟩ := actual_good_band_selection hW hgraph.1 heX f g hf hg hsmall
  let G := selectedGraph X L W h l b s
  let P := centeredPrimeBand L W 1
  let r := fun p => ‖f p * g p‖
  have ha : G.Admissible A := hgraph.2 A X h l b s hX hh hh' hl hl' hs hcard
  refine ⟨s,hs,hcard.trans (selected_band_count L W),ha,?_⟩
  have hps (i : ℕ) : P i ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hqs : G.Q ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hpos (p : ℕ) (hp : p ∈ primesTo X) := (mem_primesTo.mp hp).1.pos
  have hr₁ (p : ℕ) (hp : p ∈ primesTo X) : ‖f p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hf.2.1 p (hpos _ hp)⟩
  have hr₂ (p : ℕ) (hp : p ∈ primesTo X) : ‖g p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hg.2.1 p (hpos _ hp)⟩
  have hρ (p : ℕ) (hp : p ∈ primesTo X) : r p ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [show r p = ‖f p‖*‖g p‖ from norm_mul ..]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr₂ _ hp).2).trans (hr₁ _ hp).2
  have hd : (s : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact centeredPrimeBand_disjoint (by linarith only [hW]) _ hh
    · exact (centeredPrimeBand_disjoint (by linarith only [hW]) _ hh).symm
  have hbound (t : Finset ℕ) (B : ℕ → Finset ℕ) (ht : ∀ i ∈ t, B i ⊆ primesTo X)
      (hd : (t : Set ℕ).PairwiseDisjoint B) :
      ∑ i ∈ t, bandDefect (B i) r ≤ 2*lam*log L := by
    have H := sum_bandDefect_le t B _ ht hd _ _ hr₁ hr₂
    change _ ≤ amplitudeDefect f X + amplitudeDefect g X at H
    apply le_trans _ (show amplitudeDefect f X + amplitudeDefect g X ≤ 2*lam*log L by
      linarith only [(max_le_iff.mp hsmall).1,(max_le_iff.mp hsmall).2])
    simpa only [r,norm_mul] using H
  have hS := hbound s P (fun i _ => hps i) hd
  have hQ : bandDefect G.Q r ≤ 2*lam*log L := by
    simpa only [sum_singleton] using hbound {0} (fun _ => G.Q) (fun _ _ => hqs)
      (by simp : ((({0}:Finset ℕ):Set ℕ)).PairwiseDisjoint (fun _ => G.Q))
  have hw : 0 < W := by linarith only [hW]
  have hratio := effective_product_lower s P G.Q r hW hL (show 0 ≤ lam by dsimp [lam]; positivity)
    (fun i hi => (hmass _ (mem_range.mp (hs hi))).1)
    (fun i hi => ⟨sum_nonneg (fun p hp =>
      div_nonneg (sub_nonneg.mpr (hρ p (hps i hp)).2) (Nat.cast_nonneg p)), hgood i hi⟩)
    (fun p hp => hpos p (hqs hp)) (fun p hp => hρ p (hqs hp)) hS hQ
  have hV : G.V = ∏ i ∈ s, primeMass (P i) := selected_prod s (fun i => primeMass (P i))
  have hVe : (∏ i, effectiveBandMass (G.bands i) r) = ∏ i ∈ s, effectiveBandMass (P i) r :=
    selected_prod s (fun i => effectiveBandMass (P i) r)
  have hret' := hret G rfl ha f g hf hg
  change effectivePaddingMass G.Q r * _ / 2 ≤ G.fullDivisibilityMass f g at hret'
  rw [hVe] at hret'
  change 0 < L^(-11*lam)*(paddingMass G.Q*G.V)/2 ∧
    L^(-11*lam)*(paddingMass G.Q*G.V)/2 ≤ G.fullDivisibilityMass f g
  rw [hV]
  exact ⟨div_pos hratio.1 (by norm_num), (div_le_div_of_nonneg_right hratio.2 (by norm_num)).trans hret'⟩

end
end AllScalesEPSElliott.Stage2Graph

-- AllScalesEPSElliott.LowFrequency.SmoothPairSieveCRT
namespace AllScalesEPSElliott

open Finset

noncomputable section

theorem sieve_interval_residue {d : ℕ} (hd : d ≠ 0) (a b : ℤ) (hab : a ≤ b) (r : ZMod d) :
    |(((Ioc a b).filter (fun n : ℤ => (n : ZMod d) = r)).card : ℝ) -
      ((b:ℝ)-a)/d| ≤ 1 := by
  let _ : NeZero d := ⟨hd⟩
  let v := (r.val : ℤ)
  have hcast : (v : ZMod d) = r := by simp [v]
  have hf : ((Ioc a b).filter (fun n : ℤ => (n : ZMod d) = r)) =
      ((Ioc a b).filter (fun n : ℤ => n ≡ v [ZMOD (d:ℤ)])) := by
    ext n
    simp only [Finset.mem_filter]
    rw [← ZMod.intCast_eq_intCast_iff, hcast]
  rw [hf]
  let x := ((a:ℚ)-v)/d
  let y := ((b:ℚ)-v)/d
  have hdq : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hxy : x ≤ y := by dsimp [x,y]; gcongr
  have hh := Int.Ioc_filter_modEq_card a b (show 0 < (d:ℤ) by exact_mod_cast Nat.pos_of_ne_zero hd) v
  change ((_:ℕ):ℤ) = max (⌊y⌋-⌊x⌋) 0 at hh
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hh
  have hq : |((({n ∈ Ioc a b | n ≡ v [ZMOD (d:ℤ)]}).card : ℕ):ℚ) -
      (((b:ℚ)-a)/d)| ≤ 1 := by
    have hc : (({n ∈ Ioc a b | n ≡ v [ZMOD (d:ℤ)]}.card : ℕ):ℚ) =
        (⌊y⌋:ℚ) - (⌊x⌋:ℚ) := by exact_mod_cast hh
    rw [hc, show ((b:ℚ)-a)/d = y-x by dsimp [x,y]; ring, abs_le]
    constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y,
      Int.lt_floor_add_one y]
  exact_mod_cast hq

private def badZ (p : ℕ) (b : Finset ℕ) : Finset (ZMod p) := b.image Nat.cast

private theorem badZ_card {p : ℕ} {b : Finset ℕ} (hb : ∀ a ∈ b, a < p) :
    (badZ p b).card = b.card := by
  apply Finset.card_image_of_injOn
  intro a ha x hx h
  have eq := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (hb a ha), ZMod.val_natCast_of_lt (hb x hx)] using eq

private theorem int_mem_badZ {p : ℕ} (hp : p ≠ 0) {b : Finset ℕ} (hb : ∀ a ∈ b, a < p) (n : ℤ) :
    (n : ZMod p) ∈ badZ p b ↔ (n % (p:ℤ)).toNat ∈ b := by
  let _ : NeZero p := ⟨hp⟩
  have hv : (n % (p:ℤ)).toNat = (n:ZMod p).val := by
    exact congrArg Int.toNat (ZMod.val_intCast (n:=p) n).symm
  rw [hv]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    simpa only [← he, ZMod.val_natCast_of_lt (hb a ha)] using ha
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,ZMod.natCast_zmod_val _⟩

private theorem squarefree_classes (bad : ℕ → Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hb : ∀ p ∈ d.primeFactors, ∀ a ∈ bad p, a < p) :
    ∃ R : Finset (ZMod d), R.card = ∏ p ∈ d.primeFactors, (bad p).card ∧
      ∀ n : ℤ, (n:ZMod d) ∈ R ↔ ∀ p ∈ d.primeFactors, (n % (p:ℤ)).toNat ∈ bad p := by
  have hprod : d = ∏ p : d.primeFactors, (p:ℕ) := by
    rw [Finset.univ_eq_attach]
    exact (Nat.prod_primeFactors_of_squarefree hd).symm.trans
      (Finset.prod_attach d.primeFactors (fun p : ℕ => p)).symm
  have hco : Pairwise (fun p q : d.primeFactors => (p:ℕ).Coprime (q:ℕ)) := by
    intro p q h
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)).mpr (fun he => h (Subtype.ext he))
  let e := (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun p : d.primeFactors => (p:ℕ)) hco)
  let T := Fintype.piFinset (fun p : d.primeFactors => badZ p (bad p))
  refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Fintype.card_piFinset]
    simp_rw [fun p : d.primeFactors => badZ_card (hb p p.2)]
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach d.primeFactors (fun p => (bad p).card)
  · intro n
    have eq : ((n:ZMod d) ∈ T.map e.symm.toEquiv.toEmbedding) ↔ e (n:ZMod d) ∈ T := by
      simp
    rw [eq,Fintype.mem_piFinset]
    simp only [map_intCast]
    constructor
    · intro h p hp
      exact (int_mem_badZ (Nat.prime_of_mem_primeFactors hp).ne_zero (hb p hp) n).mp (h ⟨p,hp⟩)
    · intro h p
      exact (int_mem_badZ (Nat.prime_of_mem_primeFactors p.2).ne_zero (hb p p.2) n).mpr (h p p.2)

theorem smoothSieve_interval_remainder (bad : ℕ → Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hb : ∀ p ∈ d.primeFactors, ∀ a ∈ bad p, a < p) (a b : ℤ) (hab : a ≤ b) :
    let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
    |(((Ioc a b).filter (fun n => ∀ p ∈ d.primeFactors, (n % (p:ℤ)).toNat ∈ bad p)).card : ℝ)
      - ((b:ℝ)-a)*ν/d| ≤ ν := by
  obtain ⟨R,hR,hmem⟩ := squarefree_classes bad hd hb
  have hC := Finset.sum_card_fiberwise_eq_card_filter (Ioc a b) R (fun n : ℤ => (n:ZMod d))
  simp_rw [hmem] at hC
  have hc : ((R.card : ℕ):ℝ) = ∏ p ∈ d.primeFactors, ((bad p).card : ℝ) := by exact_mod_cast hR
  dsimp only
  rw [← hC, ← hc, Nat.cast_sum]
  have hs : ((b:ℝ)-a)*R.card/d = ∑ _r ∈ R, ((b:ℝ)-a)/d := by simp; ring
  rw [hs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := R) (fun r _ => sieve_interval_residue hd.ne_zero a b hab r)

theorem smoothSieve_interval_bound (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ (z D : ℝ) (a b : ℤ), 2 ≤ z → z < D → a < b →
      ∀ bad : ℕ → Finset ℕ,
      (∀ p ∈ primesTo z, (bad p).card ≤ min 2 (p-1) ∧ ∀ r ∈ bad p, r < p) →
      let V := ∏ p ∈ primesTo z, (1 - (bad p).card / (p:ℝ))
      |(((Ioc a b).filter (fun n => ∀ p ∈ primesTo z, (n % (p:ℤ)).toNat ∉ bad p)).card : ℝ)
        - ((b:ℝ)-a)*V| ≤ c*(((b:ℝ)-a)*V*Real.exp (-(Real.log D / Real.log z)) + D*Real.log D) := by
  obtain ⟨c,hc,he⟩ := input.estimate
  refine ⟨c,hc,?_⟩
  intro z D a b hz hD hab bad hbad
  apply he z D _ (Ioc a b) bad hz hD (sub_pos.mpr (by exact_mod_cast hab)) hbad
  intro d hd hdz _
  exact smoothSieve_interval_remainder bad hd (fun p hp => (hbad p
    (Nat.mem_primesLE.mpr ⟨Nat.le_floor (hdz p hp),Nat.prime_of_mem_primeFactors hp⟩)).2) a b hab.le

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.ProgressionBounds
namespace AllScalesEPSElliott
open Finset Real
noncomputable section

theorem elliott_progression_trivial {f g : ℕ → ℂ} {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (h l : ℕ) (hl : 0 < l) (b : ℤ) :
    ‖elliottProgressionSum f g X h l b‖ ≤ X/l + 1 := by
  let N := ⌊X⌋₊
  let s := (Icc 1 N).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]
  let t := (Ioc (0 : ℤ) (N : ℤ)).filter fun k : ℤ => (k : ZMod l) = (b : ZMod l)
  have hsub : s.map Nat.castEmbedding ⊆ t := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hk
    obtain ⟨hi,hc⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change (0:ℤ) < n; exact_mod_cast (show 0 < n from h1),
      by change (n:ℤ) ≤ N; exact_mod_cast h2⟩,
      (ZMod.intCast_eq_intCast_iff ..).mpr hc⟩
  have hcard : (s.card : ℝ) ≤ t.card := by
    exact_mod_cast (card_map .. ▸ card_le_card hsub)
  have hc := (abs_le.mp (sieve_interval_residue hl.ne' 0 N (by positivity) (b : ZMod l))).2
  change (t.card : ℝ) - ((N : ℤ) - (0 : ℤ) : ℝ)/l ≤ 1 at hc
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero] at hc
  unfold elliottProgressionSum
  rw [← sum_filter]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [norm_mul]
      exact (mul_le_mul (hf n hn') (hg _ (Nat.add_pos_left hn' _)) (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    _ = s.card := by simp
    _ ≤ X/l + 1 := by
      have hd := div_le_div_of_nonneg_right (Nat.floor_le hX) (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
      change (N : ℝ)/l ≤ _ at hd
      linarith only [hcard,hc,hd]

theorem large_modulus_unnormalized {f g : ℕ → ℂ} {X L lam : ℝ} (hX : 0 < X) (hL : 0 < L)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (h l : ℕ) (b : ℤ) (hl : L^lam ≤ (l : ℝ)) :
    (1/X) * ‖elliottProgressionSum f g X h l b‖ ≤ L^(-lam) + 1/X := by
  have hl' := (rpow_pos_of_pos hL lam).trans_le hl
  have hb := elliott_progression_trivial hX.le hf hg h l (by exact_mod_cast hl') b
  calc
    _ ≤ (1/X) * (X/l + 1) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (l:ℝ)⁻¹ + 1/X := by field_simp
    _ ≤ _ := by
      rw [rpow_neg hL.le]
      gcongr

theorem elliott_scale_range {X A κ : ℝ} {f : ℕ → ℂ} (hX : 3 ≤ X) (hA : 1 ≤ A)
    (hκ : 0 ≤ κ) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) :
    1 ≤ elliottScaleL A κ f X ∧ elliottScaleL A κ f X ≤ X ∧
      exp ((elliottScaleL A κ f X)^A) ≤ X := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hXp : 0 < X := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hXp).mpr (exp_one_lt_three.le.trans hX)
  have hlo : 1 ≤ elliottScaleL A κ f X := le_min
    (one_le_rpow hlog (by positivity))
    (one_le_exp (mul_nonneg hκ (elliottMStar_nonneg hX hf)))
  have hcap : elliottScaleL A κ f X ≤ (log X)^(1/A) := min_le_left ..
  have hlim := rpow_le_rpow_of_exponent_le hlog ((div_le_one hA').mpr hA)
  refine ⟨hlo,hcap.trans (hlim.trans ?_),?_⟩
  · simpa only [rpow_one] using (show (log X)^(1:ℝ) ≤ X by rw [rpow_one]; exact log_le_self hXp.le)
  · rw [← le_log_iff_exp_le hXp]
    calc
      _ ≤ ((log X)^(1/A))^A := rpow_le_rpow (by linarith only [hlo]) hcap hA'.le
      _ = log X := by rw [← rpow_mul (by linarith : 0 ≤ log X), one_div_mul_cancel hA'.ne',rpow_one]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.UniformRate
namespace AllScalesEPSElliott
open Real
noncomputable section

def ElliottUnnormalizedRate (A lam C : ℝ) : Prop :=
  ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
    IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ) →
    1 ≤ l → (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*(elliottScaleL A (1/40) f X)^(-lam)

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.DivisionBudget
namespace AllScalesEPSElliott
open Real
noncomputable section

theorem moving_centering_budget {L X W : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W) (hLX : L ≤ X)
    {h l J : ℕ} (hh : (h:ℝ) ≤ L^(1/100:ℝ)) (hl : (l:ℝ) ≤ L^(1/100:ℝ))
    (hJ : J = ⌊log L/(2400*W)⌋₊) :
    let a := 1/(2400*W)
    let η := exp (-(J:ℝ))
    η + X⁻¹ + L^(-98:ℝ) + (l:ℝ)/η*2^J*(L^(-(1/20):ℝ)+(h:ℝ)*L^(-(11/20):ℝ)) ≤
      (exp 1 + 4)*L^(-a) := by
  intro a η
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < 2400*W := by linarith
  have ha : a ≤ 1/1000 := by
    dsimp [a]
    rw [div_le_div_iff₀ hWp (by norm_num)]
    linarith
  have hfloor : (J:ℝ) ≤ a*log L := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.floor_le (div_nonneg (log_nonneg hL) hWp.le)
  have hfloor' : a*log L < (J:ℝ) + 1 := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.lt_floor_add_one _
  have hη : η ≤ exp 1*L^(-a) := by
    rw [rpow_def_of_pos hLp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hfloor'])
  have hη' : η⁻¹ ≤ L^a := by
    rw [show η⁻¹ = exp J by simp [η,exp_neg],rpow_def_of_pos hLp]
    exact exp_le_exp.mpr (by linarith only [hfloor])
  have htwo : (2:ℝ)^J ≤ L^a := by
    apply le_trans _ hη'
    rw [show η⁻¹ = (exp 1)^J by simp [η,exp_neg]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
  have hsmall : (h:ℝ)*L^(-(11/20):ℝ) ≤ L^(-(1/20):ℝ) := by
    calc
      _ ≤ L^(1/100:ℝ)*L^(-(11/20):ℝ) := by gcongr
      _ ≤ _ := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hcost : (l:ℝ)/η*2^J*L^(-(1/20):ℝ) ≤ L^(-a) := by
    calc
      _ ≤ L^(1/100:ℝ) * L^a * L^a * L^(-(1/20):ℝ) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by
        rw [← rpow_add hLp,← rpow_add hLp,← rpow_add hLp]
        exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have h98 : L^(-98:ℝ) ≤ L^(-a) := rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have hX : X⁻¹ ≤ L^(-a) := (inv_anti₀ hLp hLX).trans (by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha]))
  have hw : 0 ≤ (l:ℝ)/η*2^J := by dsimp [η]; positivity
  have h2 := mul_le_mul_of_nonneg_left hsmall hw
  rw [mul_add]
  linarith only [hη,hX,h98,hcost,h2]

theorem case2_divide_mass {W L S V mass C₁ C₂ : ℝ} (hW : 10 ≤ W) (hL : 1 ≤ L)
    (hSV : 0 < S*V) (z b : ℂ)
    (hm : L^(-11*(1/(200000*W))) * (S*V)/2 ≤ mass)
    (he : ‖z-(mass:ℂ)*b‖ ≤ C₁*(S*V)*L^(-(1/(2400*W))))
    (hs : ‖z‖ ≤ C₂*(S*V)*L^(-(1/(2400*W))))
    (hC : 0 ≤ C₁ + C₂) :
    ‖b‖ ≤ (2*(C₁+C₂))*L^(-(1/(200000*W))) := by
  let lam := 1/(200000*W)
  let a := 1/(2400*W)
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < W := by linarith
  have hmass : 0 < mass := lt_of_lt_of_le (div_pos (mul_pos (rpow_pos_of_pos hLp _) hSV)
    (by norm_num)) hm
  have h := norm_le_norm_add_norm_sub' ((mass:ℂ)*b) z
  rw [norm_sub_rev] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass] at h
  have hh := (mul_le_mul_of_nonneg_right hm (norm_nonneg b)).trans (h.trans (add_le_add hs he))
  change L^(-11*lam)*(S*V)/2 * ‖b‖ ≤ C₂*(S*V)*L^(-a) + C₁*(S*V)*L^(-a) at hh
  have hv : ‖b‖ ≤ (2*(C₁+C₂))*L^(-a+11*lam) := by
    apply le_of_mul_le_mul_left (a := L^(-11*lam)*(S*V)/2) _ (by positivity)
    refine hh.trans_eq ?_
    rw [rpow_add hLp, show -11*lam = -(11*lam) by ring, rpow_neg hLp.le (11*lam)]
    field_simp [(rpow_pos_of_pos hLp (11*lam)).ne']
    ring
  exact hv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by
    dsimp [a,lam]
    field_simp
    linarith)) (by positivity))

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.SmallDefectRate
namespace AllScalesEPSElliott

open Finset Filter Real Stage2Graph
noncomputable section

theorem small_defect_elliott_estimate (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ K > (0:ℝ), lam ≤ 1/100 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1/40) f X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) < L^lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam*log L →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ K*L^(-lam) := by
  obtain ⟨A,hA,W,hW,Cspec,hSpec,hSpectral⟩ := Data.directed_graph_correlation h007
  obtain ⟨C,hC,hcent⟩ := Data.moving_centering_transfer hM hMRT
  let lam := 1/(200000*W)
  let E := C*(exp 1+4)
  have hE : 0 < E := by dsimp [E]; positivity
  have hw : 0 < W := by linarith only [hW]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : lam ≤ 1/100 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hW]
  refine ⟨A,hA,lam,hlam,2*(E+Cspec),by positivity,hlam',?_⟩
  filter_upwards [hSpectral,hcent,exists_selected_graph_mass hθ hW] with L hsp hce hsup
  intro X f g h l b hscale hX hf hg hh hh' hl hl' hsmall
  have hA1 : 1 ≤ A := by linarith only [hA]
  obtain ⟨hL,hLX,hcap⟩ := elliott_scale_range hX hA1 (by norm_num : (0:ℝ)≤1/40)
    (fun p hp => hf.2.1 p hp.pos)
  rw [← hscale] at hL hLX hcap
  have hl'' := hl'.le.trans (rpow_le_rpow_of_exponent_le hL hlam')
  obtain ⟨s,_,hJ,ha,_,hm⟩ := hsup A X h l b f g hA1 hcap hh hh' hl hl'' hf hg hsmall.le
  let G := selectedGraph X L W h l b s
  have hG : G.Admissible A := ha
  have hGJ : G.J = ⌊log L/(2400*W)⌋₊ := hJ
  have hs := hsp G rfl rfl hG hGJ (Data.graphPhase f g) f g (fun d q => by
    simpa only [Data.graphPhase,Data.extractionPhase,norm_star] using norm_sgn0_le_one (f (d*q)*g (d*q)))
    hf.2.1 hg.2.1
  have hdist : L ≤ exp (elliottMStar f X/40) := hscale ▸ (by
    change min _ (exp ((1/40)*elliottMStar f X)) ≤ exp (elliottMStar f X/40)
    rw [show elliottMStar f X/40=(1/40)*elliottMStar f X by ring]
    exact
      (min_le_right ((log X)^(1/A)) (exp ((1/40)*elliottMStar f X))))
  have he := hce G rfl hG hA (by change 1 ≤ W; linarith only [hW]) f g hf hg hdist
  have hbudget := moving_centering_budget hL hW hLX hh' hl'' hGJ
  obtain ⟨hS,_,hV,_,_⟩ := G.spectral_supply_bounds hG (by change 1 ≤ W; linarith only [hW])
  have hpSV := mul_pos (zero_lt_one.trans_le hS) (zero_lt_one.trans_le hV)
  have he' : ‖(∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false) -
      (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤ E*(G.S*G.V)*L^(-(1/(2400*W))) :=
    he.trans ((mul_le_mul_of_nonneg_left hbudget (show 0 ≤ C*G.S*G.V by
      have hS' := zero_le_one.trans hS; have hV' := zero_le_one.trans hV; positivity)).trans_eq (by
        dsimp only [E]; ring))
  have hs' : ‖∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false‖ ≤
        Cspec*(G.S*G.V)*L^(-(1/(2400*W))) := hs.trans_eq (by ring)
  have hdiv := case2_divide_mass hW hL hpSV _ _ hm he' hs'
    (add_nonneg hE.le hSpec.le)
  change ‖elliottProgressionSum f g X h l b/(X:ℂ)‖ ≤ _ at hdiv
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hX] : 0 ≤ X)] at hdiv
  rw [one_div,inv_mul_eq_div]
  exact hdiv

end
end AllScalesEPSElliott
