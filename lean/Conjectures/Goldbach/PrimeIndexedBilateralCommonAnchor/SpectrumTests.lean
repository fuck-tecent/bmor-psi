import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumArithmetic

open Filter Topology Finset MeasureTheory
namespace BilateralAnchor

noncomputable def specFrame.offset (d : specFrame) (j : Bool) : specResidueGroup :=
  specInteger (if j then (d.N:ℤ) - d.t else -(d.t:ℤ))

theorem specOffsets.eventually {d : ℕ → specFrame} {a : Bool → specResidueGroup}
    (h : specOffsets d a) (j : Bool) (q : ℕ) [NeZero q] :
    ∀ᶠ k in atTop, specMod q ((d k).offset j) = specMod q (a j) := by
  filter_upwards [h.2 q] with k hk
  cases j <;> simp [specFrame.offset,specMod_integer,hk.1,hk.2]

theorem specSingle_equal {a b : specResidueGroup} {q : ℕ} [NeZero q]
    (he : specMod q a = specMod q b) (x : ZMod q) :
    specLocalProd (specSingle (specBad a)) q x = specLocalProd (specSingle (specBad b)) q x := by
  refine prod_congr rfl fun p _ => ?_
  let : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  rw [specSingle,specSingle,specBad_eq,specBad_eq,
    specMod_compatible (Nat.dvd_of_mem_primeFactors p.property) he]

noncomputable def specFrame.progression (d : specFrame) (f : ZMod d.M → ℝ)
    (m : ℤ) {q : ℕ} (b : ZMod q) : ℂ :=
  (∑ x : ZMod d.M, if (x.val : ZMod q) = b then
    (f x : ℂ) * specWave ((x.val:ℝ) / d.M * m) else 0) / (d.M:ℂ)

noncomputable def specPrediction (a : specResidueGroup) (t : ℝ) (m : ℤ)
    {q : ℕ} [NeZero q] (b : ZMod q) : ℂ :=
  (t:ℂ) * (∫ y : ℝ in (1/4:ℝ)..3/4, specWave (y*m)) *
    (specLocalProd (specSingle (specBad a)) q b:ℂ) / q

def specMajorTest (d : specFrame) (j : Bool) (f : ZMod d.M → ℝ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ (m : ℤ) (q : ℕ) [NeZero q], m.natAbs ≤ n → q ≤ n → q ∣ d.M →
    ∀ b : ZMod q,
      ‖d.progression f m b - specPrediction (d.offset j) t m b‖ ≤ 1/((n:ℝ)+1)

def specMinorTest (d : specFrame) (j : Bool) (B : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r ≤ n, ∀ x : ZMod d.M, 1/((r:ℝ)+1) ≤ ‖specHat (d.signed j) x‖ →
    ∃ q : ℕ, 0 < q ∧ q ≤ B r ∧ min (q • x).val (-(q • x)).val ≤ B r

theorem spec_threshold (ε : ℝ) (hε : 0 < ε) : ∃ r : ℕ, 1/((r:ℝ)+1) < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / ε)
  exact ⟨r,(div_lt_iff₀ (by positivity : (0:ℝ) < r+1)).mpr
    (by linarith only [(div_lt_iff₀ hε).mp hr,hε])⟩

variable {d : ℕ → specFrame} {σ : ℕ → ℕ} {j : Bool}

theorem specProgressions.of_tests (hd : specSeq d) (hσ : StrictMono σ)
    {a : Bool → specResidueGroup} (ha : specOffsets d a)
    {f : specArray d} {t : ℝ} (h : ∀ k, specMajorTest (d k) j (f k) t (σ k)) :
    specProgressions d (a j) t f := by
  intro m q _ b
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr⟩ := spec_threshold ε hε
  filter_upwards [ha.eventually j q,hd.2.2.2.1 q (NeZero.pos q),
    hσ.tendsto_atTop.eventually (eventually_ge_atTop m.natAbs),
    hσ.tendsto_atTop.eventually (eventually_ge_atTop q),
    hσ.tendsto_atTop.eventually (eventually_ge_atTop r)] with k he hk hm hq hl
  have hi := h k m q hm hq hk b
  unfold specPrediction at hi
  rw [specSingle_equal he,← dist_eq_norm] at hi
  exact hi.trans_lt ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hl) (1:ℝ))).trans_lt hr)

theorem specMinor.of_tests (hσ : StrictMono σ) {B : ℕ → ℕ}
    (h : ∀ k, specMinorTest (d k) j B (σ k)) :
    specMinor d (fun k => (d k).signed j) := by
  intro ε hε
  obtain ⟨r,hr⟩ := spec_threshold ε hε
  refine ⟨B r,?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop r)] with k hk x hx
  exact h k r hk x (hr.le.trans hx)

end BilateralAnchor

open MeasureTheory Finset Topology Filter
namespace BilateralAnchor

def specPass (l : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℕ) (n : ℕ) (d : specFrame) : Prop :=
  ∀ j, specMajorTest d j (d.weight j) 1 n ∧
    specMajorTest d j (d.signed j) (Cost.signedMass l) n ∧
    specMajorTest d j (d.lossWeight j) (Cost.loss l) n ∧ specMinorTest d j B n

noncomputable def specStarts (l : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℕ) (n N : ℕ) : Finset ℕ := by
  classical
  exact (startBand N).filter fun t =>
    ∀ d : specFrame, d.N = N → d.t = t → specPass l B n d

theorem specStarts_subset (l : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℕ) (n N : ℕ) :
    specStarts l B n N ⊆ startBand N := by
  classical
  exact filter_subset _ _

theorem specStarts_arithmetic (l : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℕ) (hl : specBoxes l) :
    specArithmetic (specStarts l B) := by
  apply specTypical.arithmetic
  intro d σ hσ ht hd a ha
  have hf (k) : specPass l B (σ k) (d k) := by
    classical
    exact (mem_filter.mp (ht k)).2 _ rfl rfl
  refine ⟨l,hl,?_⟩
  intro j
  refine ⟨?_,?_,?_,?_⟩
  · exact (specProgressions.of_tests hd hσ ha
      (f := fun k => (d k).weight j) (j := j) (fun k => (hf k j).1)).major hd
  · exact (specProgressions.of_tests hd hσ ha
      (f := fun k => (d k).signed j) (j := j) (fun k => (hf k j).2.1)).major hd
  · exact (specProgressions.of_tests hd hσ ha
      (f := fun k => (d k).lossWeight j) (j := j) (fun k => (hf k j).2.2.1)).major hd
  · exact specMinor.of_tests hσ (B := B) (fun k => (hf k j).2.2.2)

def specShortWindows : Prop :=
  ∃ (l : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℕ), specBoxes l ∧
    ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      δ * N ≤ ((specStarts l B n N).card : ℝ)

theorem no_deficit_of_short_windows (h : specShortWindows) : ¬ deficitSequence := by
  obtain ⟨l,B,hl,hs⟩ := h
  refine no_deficit_of_arithmetic _ ?_ (specStarts_arithmetic l B hl)
  intro n
  obtain ⟨δ,hδ,ht⟩ := hs n
  exact ⟨δ,hδ,ht.mono fun N hn he => ⟨specStarts_subset l B n N,hn he⟩⟩

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

/-- Sets of frames holding uniformly for all admissible lengths at all but
a vanishing proportion of the starts in each band. -/
def specAlmost : Filter specFrame where
  sets := {s | ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∃ T : Finset ℕ, (T.card:ℝ) ≤ ε * N ∧
      ∀ d : specFrame, d.N = N → d.t ∈ startBand N → d.t ∉ T → d ∈ s}
  univ_sets := by
    intro ε hε
    exact Eventually.of_forall fun N _ => ⟨∅,by simp; positivity,fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    intro s t hs hst ε hε
    filter_upwards [hs ε hε] with N hN he
    obtain ⟨T,hT,hd⟩ := hN he
    exact ⟨T,hT,fun d h₁ h₂ h₃ => hst (hd d h₁ h₂ h₃)⟩
  inter_sets := by
    intro s t hs ht ε hε
    filter_upwards [hs (ε/2) (half_pos hε),ht (ε/2) (half_pos hε)] with N hN hN' he
    obtain ⟨S,hS,h₁⟩ := hN he
    obtain ⟨T,hT,h₂⟩ := hN' he
    refine ⟨S ∪ T,?_,fun d hd hb hx => ?_⟩
    · have hu : ((S ∪ T).card:ℝ) ≤ S.card + (T.card:ℝ) := by exact_mod_cast card_union_le S T
      linarith
    · simp only [mem_union,not_or] at hx
      exact ⟨h₁ d hd hb hx.1,h₂ d hd hb hx.2⟩

theorem specAlmost.starts {l : ℕ → ℕ → ℕ → ℝ} {B : ℕ → ℕ} {n : ℕ}
    (hs : ∀ᶠ d in specAlmost, specPass l B n d) :
    ∀ᶠ N : ℕ in atTop, Even N → (1 / 40 : ℝ) * N ≤ ((specStarts l B n N).card : ℝ) := by
  classical
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∃ T : Finset ℕ, (T.card:ℝ) ≤ ε * N ∧ ∀ d : specFrame, d.N = N →
      d.t ∈ startBand N → d.t ∉ T → specPass l B n d at hs
  filter_upwards [hs (1/40) (by norm_num),twin_size] with N hN hb he
  obtain ⟨T,hT,h⟩ := hN he
  have ht : startBand N ⊆ specStarts l B n N ∪ T := by
    intro t hst
    by_cases hem : t ∈ T
    · exact mem_union_right _ hem
    apply mem_union_left
    exact mem_filter.mpr ⟨hst,fun d hd heq => h d hd (heq.symm ▸ hst) (heq.symm ▸ hem)⟩
  have hu : (N:ℝ) ≤ 20 * (((specStarts l B n N).card:ℝ) + T.card) := by
    exact_mod_cast hb.1.trans (Nat.mul_le_mul_left _ ((card_le_card ht).trans (card_union_le _ _)))
  linarith

/-- A single fixed progression and a fixed archimedean mode at a time. -/
def specSingleTest (j : Bool) (f : (d : specFrame) → ZMod d.M → ℝ) (t : ℝ) : Prop :=
  ∀ (m : ℤ) (q : ℕ) [NeZero q] (b : ZMod q) (ε : ℝ), 0 < ε →
    ∀ᶠ d in specAlmost, q ∣ d.M →
      ‖d.progression (f d) m b - specPrediction (d.offset j) t m b‖ ≤ ε

def specPeakTest (j : Bool) (ε : ℝ) (B : ℕ) (d : specFrame) : Prop :=
  ∀ x : ZMod d.M, ε ≤ ‖specHat (d.signed j) x‖ →
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ min (q • x).val (-(q • x)).val ≤ B

theorem specSingleTest.major {j : Bool} {f : (d : specFrame) → ZMod d.M → ℝ} {t : ℝ}
    (h : specSingleTest j f t) (n : ℕ) : ∀ᶠ d in specAlmost, specMajorTest d j (f d) t n := by
  let P (d : specFrame) (m : ℤ) (q : ℕ) : Prop := ∀ [NeZero q], q ∣ d.M →
    ∀ b : ZMod q, ‖d.progression (f d) m b - specPrediction (d.offset j) t m b‖ ≤ 1/((n:ℝ)+1)
  have hu (m : ℤ) (q : ℕ) : ∀ᶠ d in specAlmost, P d m q := by
    by_cases hq : q = 0
    · subst q
      exact Eventually.of_forall fun _ h₀ => (h₀.out rfl).elim
    let : NeZero q := ⟨hq⟩
    filter_upwards [eventually_all.mpr (fun b => h m q b (1/((n:ℝ)+1)) (by positivity))]
      with d hd _ hv b
    exact hd b hv
  have hall : ∀ᶠ d in specAlmost, ∀ m ∈ Icc (-(n:ℤ)) n, ∀ q ∈ range (n+1), P d m q :=
    (eventually_all_finset _).mpr fun m _ => (eventually_all_finset _).mpr fun q _ => hu m q
  filter_upwards [hall] with d hd m q _ hm hq
  exact hd m (mem_Icc.mpr (by omega)) q (mem_range.mpr (by omega))

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

def specPointwise (l : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ j, specSingleTest j (fun d => d.weight j) 1 ∧
    specSingleTest j (fun d => d.signed j) (Cost.signedMass l) ∧
    specSingleTest j (fun d => d.lossWeight j) (Cost.loss l)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ d in specAlmost, ∀ j, specPeakTest j ε B d

theorem specPointwise.windows {l : ℕ → ℕ → ℕ → ℝ} (h : specPointwise l)
    (hl : specBoxes l) : specShortWindows := by
  choose B hB using fun r : ℕ => h.2 (1/((r:ℝ)+1)) (by positivity)
  refine ⟨l,B,hl,fun n => ⟨1/40,by norm_num,specAlmost.starts ?_⟩⟩
  have hp : ∀ᶠ d in specAlmost, ∀ r ∈ range (n+1), ∀ j, specPeakTest j (1/((r:ℝ)+1)) (B r) d :=
    (eventually_all_finset _).mpr fun r _ => hB r
  unfold specPass
  apply eventually_all.mpr
  intro j
  obtain ⟨h₁,h₂,h₃⟩ := h.1 j
  filter_upwards [h₁.major n,h₂.major n,h₃.major n,hp] with d hw hs he hf
  exact ⟨hw,hs,he,fun r hr => hf r (mem_range.mpr (by omega)) j⟩

theorem no_deficit_of_pointwise {l : ℕ → ℕ → ℕ → ℝ} (hl : specBoxes l)
    (h : specPointwise l) : ¬ deficitSequence :=
  no_deficit_of_short_windows (h.windows hl)

end BilateralAnchor
