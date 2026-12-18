import Conjectures.Cuts.Refute7e09c5e9b47cdc3215b05b19.Part001

section TerminalConcentration










open Finset
open scoped BigOperators Classical Pointwise

namespace Green39.Terminal

open Concentration

noncomputable section

variable {p k : ℕ} [NeZero p]


def rho (p k m : ℕ) : ℝ := ((p - m).choose k : ℝ) / (p.choose k : ℝ)


def scoreMean (p k m : ℕ) : ℝ :=
  (p : ℝ) * ((p - 1 - m).choose (k - 1) : ℝ) / (p.choose k : ℝ)

theorem rho_nonneg (p k m : ℕ) : 0 ≤ rho p k m := by
  unfold rho
  positivity


theorem mean_holes (P : Finset (ZMod p)) :
    sliceMean univ k (fun A ↦ ((uncovered A P).card : ℝ)) = (p : ℝ) * rho p k P.card := by
  simp only [sliceMean, mean, card_powersetCard, card_univ, ZMod.card, ← Nat.cast_sum,
    sum_card_uncovered, Nat.cast_mul, rho, mul_div_assoc]

theorem mean_score (P : Finset (ZMod p)) {t : ZMod p} (ht : t ∉ P) (hk : 0 < k) :
    sliceMean univ k (fun A ↦ ((outsideHits A P t).card : ℝ)) = scoreMean p k P.card := by
  simp only [sliceMean, mean, card_powersetCard, card_univ, ZMod.card, ← Nat.cast_sum,
    zz4i P ht hk, Nat.cast_mul, scoreMean]

theorem scoreMean_eq {p k m : ℕ} (hk : 0 < k) (hm : m < p) :
    scoreMean p k m = (k : ℝ) * rho p k m * ((p : ℝ) / ((p : ℝ) - m)) := by
  have hnat : (p - m) * (p - 1 - m).choose (k - 1) = (p - m).choose k * k := by
    have h := Nat.add_one_mul_choose_eq (p - 1 - m) (k - 1)
    rwa [show p - 1 - m + 1 = p - m by omega, show k - 1 + 1 = k by omega] at h
  have hreal : ((p : ℝ) - m) * ((p - 1 - m).choose (k - 1) : ℝ) =
      ((p - m).choose k : ℝ) * k := by
    rw [← Nat.cast_sub hm.le]
    exact_mod_cast hnat
  have hpm : (p : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hfactor : ((p - 1 - m).choose (k - 1) : ℝ) =
      ((p - m).choose k : ℝ) * k / ((p : ℝ) - m) := by
    apply (eq_div_iff hpm).mpr
    rwa [mul_comm]
  rw [scoreMean, rho, hfactor]
  ring

theorem card_lost_holes_le (A B P : Finset (ZMod p)) :
    (uncovered A P \ uncovered B P).card ≤ P.card * (B \ A).card := by
  let additions := (B \ A).biUnion (fun v ↦ ({v} : Finset (ZMod p)) + P)
  have hsub : uncovered A P \ uncovered B P ⊆ additions := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
    have hxBP : x ∈ B + P := by
      by_contra h
      exact hxB (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨v, hvB, a, ha, he⟩ := mem_add.mp hxBP
    have hvA : v ∉ A := fun hvA ↦ (mem_sdiff.mp hxA).2 (mem_add.mpr ⟨v, hvA, a, ha, he⟩)
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hvB, hvA⟩,
      mem_add.mpr ⟨v, mem_singleton_self _, a, ha, he⟩⟩
  calc
    _ ≤ additions.card := card_le_card hsub
    _ ≤ ∑ v ∈ B \ A, (({v} : Finset (ZMod p)) + P).card := card_biUnion_le
    _ = _ := by simp [card_singleton_add, mul_comm]

theorem zz3n (P : Finset (ZMod p)) :
    ExchangeLipschitz univ k (fun A ↦ ((uncovered A P).card : ℝ))
      (max 1 (P.card : ℝ)) := by
  intro A hA B hB hAB
  have hsize : A.card = B.card := (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hB).2.symm
  have hBA : (B \ A).card ≤ 1 := card_sdiff_comm hsize ▸ hAB
  have hd (U V : Finset (ZMod p)) (h : (V \ U).card ≤ 1) :
      ((uncovered U P).card : ℝ) - (uncovered V P).card ≤ (P.card : ℝ) := by
    have hle := (le_card_sdiff (uncovered V P) (uncovered U P)).trans (card_lost_holes_le U V P)
    have hcard : (uncovered U P).card ≤ (uncovered V P).card + P.card := by
      have hh := Nat.mul_le_mul_left P.card h
      omega
    have hr : ((uncovered U P).card : ℝ) ≤ (uncovered V P).card + (P.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  exact abs_sub_le_iff.mpr ⟨(hd A B hBA).trans (le_max_right _ _),
    (hd B A hAB).trans (le_max_right _ _)⟩

theorem zz4d {A : Finset (ZMod p)} (hA : A ∈ (univ : Finset (ZMod p)).powersetCard k)
    (P : Finset (ZMod p)) (t : ZMod p) : ((outsideHits A P t).card : ℝ) ≤ (k : ℝ) := by
  have h := card_le_card (inter_subset_left :
    outsideHits A P t ⊆ A + {t})
  rw [card_add_singleton, (mem_powersetCard.mp hA).2] at h
  exact_mod_cast h

theorem score_zero_of_mem (A P : Finset (ZMod p)) {t : ZMod p} (ht : t ∈ P) :
    (outsideHits A P t).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hadd, hxH⟩ := mem_inter.mp hx
  obtain ⟨a, ha, v, hv, he⟩ := mem_add.mp hadd
  exact (mem_sdiff.mp hxH).2 (mem_add.mpr ⟨a, ha, v, (mem_singleton.mp hv).symm ▸ ht, he⟩)

theorem zz3i (P : Finset (ZMod p)) (L : ℕ) (t : ZMod p)
    {A B : Finset (ZMod p)} (hsize : A.card = B.card)
    (hA : OutsideRegular A P L) (hB : OutsideRegular B P L) :
    |((outsideHits A P t).card : ℝ) - (outsideHits B P t).card| ≤
      (1 + (L : ℝ)) * ((A \ B).card : ℝ) := by
  have hh := zz3b hsize hA hB t
  have he : ((Nat.dist (outsideHits A P t).card (outsideHits B P t).card : ℕ) : ℝ) =
      |((outsideHits A P t).card : ℝ) - (outsideHits B P t).card| := by
    rcases le_total (outsideHits A P t).card (outsideHits B P t).card with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
  rw [← he]
  exact_mod_cast hh



def failureBound (p k m L : ℕ) (δ u : ℝ) : ℝ :=
  irregularBound p k m L +
    Real.exp (-(δ * (p : ℝ) * rho p k m) ^ 2 / (2 * (k : ℝ) * (max 1 (m : ℝ)) ^ 2)) +
    (p : ℝ) * Real.exp (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2))


def JointGood (P : Finset (ZMod p)) (k L : ℕ) (δ : ℝ) (A : Finset (ZMod p)) : Prop :=
  OutsideRegular A P L ∧
  (1 - δ) * (p : ℝ) * rho p k P.card ≤ (uncovered A P).card ∧
  ∀ t : ZMod p, ((outsideHits A P t).card : ℝ) ≤ (1 + δ) * k * rho p k P.card



theorem zz29 (P : Finset (ZMod p)) (L : ℕ) {δ u : ℝ}
    (hk : 0 < k) (hkp : k ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hmargin : scoreMean p k P.card + (k : ℝ) * irregularBound p k P.card L + u ≤
      (1 + δ) * k * rho p k P.card) :
    probability p k (fun A ↦ ¬ JointGood P k L δ A) ≤ failureBound p k P.card L δ u := by
  let s : Finset (ZMod p) := univ
  let m := P.card
  let r := rho p k m
  let Q := irregularBound p k m L
  let reg (A : Finset (ZMod p)) := OutsideRegular A P L
  let D := (s.powersetCard k).filter reg
  have hs : k ≤ s.card := by simpa [s, ZMod.card] using hkp
  have hQ : probability p k (fun A ↦ ¬ reg A) ≤ Q := zz35 P L
  by_cases hQ1 : Q < 1
  swap
  · have hprob : probability p k (fun A ↦ ¬ JointGood P k L δ A) ≤ 1 := by
      linarith [zz04 s hs (fun A ↦ ¬ JointGood P k L δ A),
        zz1c s k (fun A ↦ ¬ ¬ JointGood P k L δ A)]
    refine hprob.trans ?_
    unfold failureBound
    have hQ' : 1 ≤ irregularBound p k P.card L := le_of_not_gt hQ1
    have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    linarith [Real.exp_nonneg (-(δ * (p : ℝ) * rho p k P.card) ^ 2 /
      (2 * (k : ℝ) * (max 1 (P.card : ℝ)) ^ 2)),
      mul_nonneg hp0 (Real.exp_nonneg (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2)))]
  have hD : D.Nonempty := by
    by_contra h
    have hD0 : D = ∅ := not_nonempty_iff_eq_empty.mp h
    have hreg0 : probability p k reg = 0 := by
      change (D.card : ℝ) / (s.powersetCard k).card = 0
      rw [hD0, card_empty, Nat.cast_zero, zero_div]
    have hc := zz04 s hs reg
    change probability p k reg + probability p k (fun A ↦ ¬ reg A) = 1 at hc
    linarith
  let X (t : ZMod p) (A : Finset (ZMod p)) : ℝ := (outsideHits A P t).card
  let F (t : ZMod p) := regularExtension D hD (X t) (1 + (L : ℝ)) k
  have hF_eq (t : ZMod p) {A : Finset (ZMod p)} (hA : A ∈ s.powersetCard k)
      (hreg : reg A) : F t A = X t A := by
    apply regularExtension_eq hD ?_ (mem_filter.mpr ⟨hA, hreg⟩) (zz4d hA P t)
    intro B hB C hC
    have hb := mem_filter.mp hB
    have hc := mem_filter.mp hC
    exact zz3i P L t
      ((mem_powersetCard.mp hb.1).2.trans (mem_powersetCard.mp hc.1).2.symm) hb.2 hc.2
  have hFmean (t : ZMod p) (ht : t ∉ P) :
      sliceMean s k (F t) ≤ scoreMean p k m + (k : ℝ) * Q := by
    have hdev := zz4k (s := s) (k := k) (E := reg) (K := (k : ℝ))
      (f := F t) (g := X t) (fun A hA ↦ ?_) (fun A hA hr ↦ hF_eq t hA hr)
    · have hm : sliceMean s k (X t) = scoreMean p k m := mean_score P ht hk
      have h := (le_abs_self _).trans hdev
      rw [hm] at h
      have hmul := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
      change _ ≤ (k : ℝ) * probability p k (fun A ↦ ¬ reg A) at h
      linarith
    · apply abs_sub_le_iff.mpr
      have hF0 : 0 ≤ F t A := zz3k hD (fun _ _ ↦ by dsimp [X]; positivity)
        (by positivity) (Nat.cast_nonneg _) _
      have hF1 : F t A ≤ (k : ℝ) := zz4z hD _ _ _ _
      have hX0 : 0 ≤ X t A := Nat.cast_nonneg _
      have hX1 : X t A ≤ (k : ℝ) := zz4d hA P t
      constructor <;> linarith
  let H (A : Finset (ZMod p)) : ℝ := (uncovered A P).card
  let lower (A : Finset (ZMod p)) := δ * (p : ℝ) * r ≤ sliceMean s k H - H A
  let upper (t : ZMod p) (A : Finset (ZMod p)) := u ≤ F t A - sliceMean s k (F t)
  have hsub : probability p k (fun A ↦ ¬ JointGood P k L δ A) ≤
      probability p k (fun A ↦ ¬ reg A ∨ lower A ∨ ∃ t ∈ (univ \ P), upper t A) := by
    apply zz07
    intro A hA hbad
    by_cases hreg : reg A
    swap
    · exact Or.inl hreg
    right
    by_cases hH : (1 - δ) * (p : ℝ) * r ≤ H A
    swap
    · left
      dsimp only [lower]
      have hmean : sliceMean s k H = (p : ℝ) * r := mean_holes P
      rw [hmean]
      linarith
    right
    have hnot : ¬ ∀ t : ZMod p, X t A ≤ (1 + δ) * (k : ℝ) * r :=
      fun h ↦ hbad ⟨hreg, hH, h⟩
    obtain ⟨t, ht⟩ := not_forall.mp hnot
    have htP : t ∉ P := by
      intro hm
      apply ht
      dsimp only [X]
      rw [score_zero_of_mem A P hm, Nat.cast_zero]
      exact mul_nonneg (by positivity) (rho_nonneg _ _ _)
    refine ⟨t, mem_sdiff.mpr ⟨mem_univ _, htP⟩, ?_⟩
    dsimp only [upper]
    rw [hF_eq t hA hreg]
    have hF := hFmean t htP
    change scoreMean p k m + (k : ℝ) * Q + u ≤ (1 + δ) * (k : ℝ) * r at hmargin
    linarith [lt_of_not_ge ht]
  have hlower : probability p k lower ≤
      Real.exp (-(δ * (p : ℝ) * r) ^ 2 / (2 * (k : ℝ) * (max 1 (m : ℝ)) ^ 2)) :=
    zz1i hs (zz3n (k := k) P)
      (le_trans zero_le_one (le_max_left _ _))
      (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (rho_nonneg p k m))
  have hUpper (t : ZMod p) :
      probability p k (upper t) ≤
        Real.exp (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2)) :=
    zz05 hs
      (zz18 hD (X t) (show 0 ≤ 1 + (L : ℝ) by positivity) k s k)
      (by positivity) hu
  refine hsub.trans ((sliceProbability_or_le s k _ _).trans ?_)
  refine (add_le_add hQ (sliceProbability_or_le s k _ _)).trans ?_
  refine (add_le_add (le_refl Q) (add_le_add hlower (zz03 s k _ _))).trans ?_
  have hsum : ∑ t ∈ (univ \ P), probability p k (upper t) ≤
      (p : ℝ) * Real.exp (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2)) := by
    calc
      _ ≤ ∑ _t ∈ (univ \ P), Real.exp (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2)) :=
        sum_le_sum fun t _ ↦ hUpper t
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast ((card_le_card (sdiff_subset (s := (univ : Finset (ZMod p))) (t := P))).trans_eq
          (by rw [card_univ, ZMod.card]))
  refine (add_le_add (le_refl Q) (add_le_add (le_refl _) hsum)).trans_eq ?_
  dsimp [failureBound, Q, r, m]
  ring


def CoversOutside (P : Finset (ZMod p)) (k : ℕ) (ζ : ℝ) (A : Finset (ZMod p)) : Prop :=
  ∀ T : Finset (ZMod p), A + T = univ →
    (1 - ζ) * (p : ℝ) / k ≤ ((T \ P).card : ℝ)

theorem zz2s {P : Finset (ZMod p)} {L : ℕ} {δ ζ : ℝ}
    {A : Finset (ZMod p)} (hk : 0 < k) (hδ : 0 ≤ δ) (hρ : 0 < rho p k P.card)
    (hζ : 1 - ζ ≤ (1 - δ) / (1 + δ)) (hA : JointGood P k L δ A) :
    CoversOutside P k ζ A := by
  intro T hT
  calc
    _ ≤ (1 - δ) / (1 + δ) * (p : ℝ) / k := by
      gcongr
    _ ≤ _ := by
      have hh : (1 - δ) * (Fintype.card (ZMod p) : ℝ) * rho p k P.card ≤
          (uncovered A P).card := by simpa only [ZMod.card] using hA.2.1
      simpa only [ZMod.card] using zz2y A P T hT hk hδ hρ hh
        (fun t _ ↦ hA.2.2 t)



theorem zz0s (Ps : Finset (Finset (ZMod p)))
    (L : ℕ) {δ ζ u : ℝ}
    (hk : 0 < k) (hkp : k ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hζ : 1 - ζ ≤ (1 - δ) / (1 + δ))
    (hρ : ∀ P ∈ Ps, 0 < rho p k P.card)
    (hmargin : ∀ P ∈ Ps, scoreMean p k P.card + (k : ℝ) * irregularBound p k P.card L + u ≤
      (1 + δ) * k * rho p k P.card) :
    probability p k (fun A ↦ ¬ ∀ P ∈ Ps, CoversOutside P k ζ A) ≤
      ∑ P ∈ Ps, failureBound p k P.card L δ u := by
  refine (zz07 (F := fun A ↦ ∃ P ∈ Ps, ¬ JointGood P k L δ A) ?_).trans
    ((zz03 _ _ _ _).trans ?_)
  · intro A _ hA
    by_contra h
    apply hA
    exact fun P hP ↦ zz2s hk hδ (hρ P hP) hζ
      (by_contra fun hj ↦ h ⟨P, hP, hj⟩)
  · exact sum_le_sum fun P hP ↦ zz29 P L hk hkp hδ hu (hmargin P hP)

end

end Green39.Terminal

end TerminalConcentration



section AssemblyFinite



open Finset Filter Topology
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section

variable {p : ℕ} [NeZero p]
open Split OnePercent.Fourier

abbrev space (p : ℕ) [NeZero p] :=
  orderedPairs (univ : Points p) (half p.sqrt) (rest p.sqrt)

def terminalOK (C : Catalog p) (A : Points p) : Prop :=
  ∀ P ∈ C.containers C.stages, Terminal.CoversOutside P p.sqrt 0.02 A

def smoothBad (C : Catalog p) (q : Sample p) : Prop :=
  ∃ i < C.stages, ∃ μ ∈ C.laws i, ¬ typical μ q

def hitBad (C : Catalog p) (q : Sample p) : Prop :=
  ∃ i < C.stages, ∃ w ∈ witnesses C i, hits w q

def cover (p : ℕ) [NeZero p] (A : Points p) :=
  ∃ T : Points p, T.card ≤ ⌊1.01*(p.sqrt : ℝ)⌋₊ ∧ A + T = univ

theorem card_union_sample {q : Sample p} (hq : q ∈ space p) :
    (q.1 ∪ q.2).card = p.sqrt := by
  have h := (mem_powersetCard.mp (zz1j hq)).2
  dsimp [half,rest] at h
  omega


theorem small_of_cover {A : Points p} (ha : A.card = p.sqrt) (hk : 0 < p.sqrt)
    (hc : cover p A) : (smallCovers A).Nonempty := by
  obtain ⟨T,ht,hcover⟩ := hc
  refine ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hcover,?_⟩⟩
  have h₁ : (T.card : ℝ) ≤ 1.01*p.sqrt :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  have h₂ : (p.sqrt : ℝ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  rw [ha,le_div_iff₀ (Nat.cast_pos.mpr hk)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg p.sqrt)]


theorem witness_inclusion {C : Catalog p} (spec : StageSpec C) (hk : 100000 ≤ p.sqrt)
    (hsparse : ∀ i < C.stages, 8*Real.log (4*(p:ℝ)) <
      (sMax p.sqrt : ℝ) * eta (x p i)^2)
    {q : Sample p} (hq : q ∈ space p) (hc : cover p (q.1 ∪ q.2)) :
    CanonicalBalanceFailure q ∨ ¬ terminalOK C (q.1 ∪ q.2) ∨ smoothBad C q ∨ hitBad C q := by
  classical
  let k := p.sqrt
  let A := q.1 ∪ q.2
  let T := canonicalCover A
  let G := nearPrivateCenters A T (0.0225*A.card)
  have ha : A.card = k := card_union_sample hq
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 100000) hk
  have hk0' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  have hsmall := small_of_cover ha hk0 hc
  have hT := (mem_filter.mp (canonicalCover_spec hsmall).1).2
  change A + T = univ ∧ (T.card : ℝ) ≤ 1.01*p/A.card at hT
  have hg := zz19 hT.1 (ha ▸ hk0)
    (ha ▸ Nat.sqrt_le' p) hT.2
  have hstart : (k : ℝ)/9 ≤ G.card := ha ▸ hg.2.2.trans (hg.2.1.trans hg.1)
  have hGT : G ⊆ T := fun _ ht => (mem_nearPrivateCenters.mp ht).1
  have hm := numerical (p := p) hk (Nat.lt_succ_sqrt' p)
  have hTk : (T.card : ℝ) * k ≤ 1.01*p := (le_div_iff₀ hk0').mp (ha ▸ hT.2)
  have hTk' : (T.card : ℝ) ≤ 2*k := by
    apply (le_of_mul_le_mul_right _ hk0')
    nlinarith only [hm.1,hTk,sq_nonneg (k:ℝ)]
  have hGk := (Nat.cast_le.mpr (card_le_card hGT)).trans hTk'
  by_cases hb : BalanceFailure A T q.1 q.2
  · exact Or.inl ⟨hsmall,hb⟩
  right
  by_cases hnt : ¬ terminalOK C A
  · exact Or.inl hnt
  right
  have ht := Classical.not_not.mp hnt
  by_cases hs : smoothBad C q
  · exact Or.inl hs
  right
  rcases iterate spec G hk0 hstart hGk with
    ⟨i,hi,P,hP,V,hVP,hVG,hV,F,hFV,hF,μ,hμ,hfit⟩ | ⟨P,hP,hret⟩
  · have hFp : F.Nonempty := by
      apply card_pos.mp
      have hx : 0 < x p i := lt_trans (by norm_num) (spec.active i hi)
      have hpos : 0 < (p.sqrt:ℝ)*Transcripts.lossRate (x p i) := by unfold Transcripts.lossRate; positivity
      exact_mod_cast hpos.trans_le hF
    obtain ⟨S,hSF,hsz,hfitS⟩ := zz2p F μ (sMax k) (Real.exp_nonneg _)
      hfit (fun _ _ => hsparse i hi)
    have hSp : S.Nonempty := card_pos.mp (hsz ▸ lt_min hFp.card_pos (by dsimp [sMax,k]; omega))
    have hrV : rSize k ≤ V.card := by
      have hr : 10*rSize k ≤ k := by simpa [Nat.mul_comm] using Nat.div_mul_le_self k 10
      have hr' : 10*(rSize k:ℝ) ≤ k := by exact_mod_cast hr
      change (0.11:ℝ)*k ≤ V.card at hV
      exact_mod_cast (show (rSize k:ℝ) ≤ V.card by linarith)
    obtain ⟨R,hR₀⟩ := powersetCard_nonempty.mpr hrV
    obtain ⟨hRV,hr⟩ := mem_powersetCard.mp hR₀
    have hRp : R.Nonempty := card_pos.mp (hr ▸ (by dsimp [rSize,k]; omega))
    have hRG := hRV.trans hVG
    have hSG := (hSF.trans hFV).trans hVG
    have hbal (t) (h : t ∈ G) :
        ((nonprivateLabels A T q.1 t).card : ℝ) ≤ 0.0114*A.card ∧
        ((nonprivateLabels A T q.2 t).card : ℝ) ≤ 0.0114*A.card :=
      ⟨le_of_not_gt fun hh => hb ⟨t,h,Or.inl hh⟩,le_of_not_gt fun hh => hb ⟨t,h,Or.inr hh⟩⟩
    obtain ⟨_,h1,_,h2,hd⟩ := mem_orderedPairs.mp hq
    have hpriv := zz42 (show q.1 ∪ q.2 = A from rfl) hd (by rw [ha]; exact h1)
      (hRG.trans hGT) (hSG.trans hGT) (fun t ht => (hbal t (hRG ht)).1)
      (fun t ht => (hbal t (hSG ht)).2)
    obtain ⟨hl,hu⟩ := hpriv
    rw [ha] at hl hu
    have htyp : typical μ q := by_contra fun hn => hs ⟨i,hi,μ,hμ,hn⟩
    let U := q.1 + R
    have hpred := zz3w q.2 U S μ htyp.1
    have hbase : (0.244 : ℝ)*R.card ≤ (q.2.card:ℝ)*U.card/p - 0.00000001*k := by
      rw [h2]
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (rest k))) (Nat.cast_nonneg p)
      rw [hr] at h ⊢
      rw [←mul_assoc] at h
      exact hm.2.2.trans (sub_le_sub_right h _)
    have hpred' : (0.244:ℝ)*R.card*S.card ≤ ∑ z ∈ q.2, predicted U S μ z := by
      linarith only [hpred,mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg S.card)]
    have hobs : (∑ z ∈ q.2, observed U S z) ≤ (0.115:ℝ)*R.card*S.card := by
      have hcoef : (0.0114:ℝ)*k ≤ 0.115*R.card := by rw [hr]; linarith only [hm.2.1]
      simp only [Nat.cast_sum, singleton_add] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg S.card))
    have hh := (zz3a q.1 q.2 R S μ hk0 hRp hSp
      (by rw [h2]; exact Nat.sub_le _ _) (spec.capped i hi μ hμ).1 hpred' hobs
      (fun v _ => htyp.2 v)).2
    refine ⟨i,hi,(R,S,μ),mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨?_,hfitS⟩⟩,hh.le⟩
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hRV.trans hVP,hr⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr ((hSF.trans hFV).trans hVP),hSp,hsz ▸ min_le_right ..⟩,hμ⟩⟩
  · have hout := ht P hP T hT.1
    have hinter : ((G ∩ P).card:ℝ) ≤ (T ∩ P).card :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hGT))
    have he : ((T \ P).card:ℝ) + (T ∩ P).card = T.card := by exact_mod_cast card_sdiff_add_card_inter T P
    have hl := (div_le_iff₀ hk0').mp hout
    change (0.11:ℝ)*k ≤ _ at hret
    have hn : (0.11:ℝ)*k ≤ (T.card:ℝ) - (T \ P).card := by linarith
    exfalso
    nlinarith only [mul_le_mul_of_nonneg_right hn hk0'.le,hl,hTk,hm.1,sq_pos_of_pos hk0']

end
end Green39.Assembly

end AssemblyFinite



section WitnessProbability









open Finset
open scoped BigOperators Classical


namespace Green39.Split

open Concentration

noncomputable section

variable {α : Type*} [DecidableEq α]

theorem zz1y {m n r : ℕ} (hmn : m ≤ n) (hr : r ≤ n) :
    (m.choose r : ℝ) ≤ (n.choose r : ℝ) * ((m : ℝ) / n) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain h | h := lt_or_ge m (r + 1)
    · rw [Nat.choose_eq_zero_of_lt h]
      simp only [Nat.cast_zero]
      positivity
    have hnr : r ≤ n := by omega
    have hmr : r ≤ m := by omega
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep : ((m - r : ℕ) : ℝ) ≤ (n - r : ℕ) * ((m : ℝ) / n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn, Nat.cast_sub hmr, Nat.cast_sub hnr]
      have hmul : 0 ≤ (r : ℝ) * ((n : ℝ) - m) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hmn))
      nlinarith only [hmul]
    have hrec (a : ℕ) :
        (a.choose (r + 1) : ℝ) * (r + 1 : ℝ) = a.choose r * (a - r : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq a r
    apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < r + 1)).mp
    rw [hrec m]
    calc
      (m.choose r : ℝ) * (m - r : ℕ)
          ≤ ((n.choose r : ℝ) * ((m : ℝ) / n) ^ r) *
              ((n - r : ℕ) * ((m : ℝ) / n)) :=
        mul_le_mul (ih hnr) hstep (by positivity) (by positivity)
      _ = ((n.choose r : ℝ) * (n - r : ℕ)) * ((m : ℝ) / n) ^ (r + 1) := by
        rw [pow_succ]
        ring
      _ = ((n.choose (r + 1) : ℝ) * ((m : ℝ) / n) ^ (r + 1)) * (r + 1 : ℝ) := by
        rw [← hrec n]
        ring


theorem zz1v (s D : Finset α) {j r : ℕ}
    (hj : j ≤ s.card) (hr : r ≤ j) :
    sliceProbability s j (fun B ↦ r ≤ (B ∩ D).card) ≤
      (j.choose r : ℝ) * (((s ∩ D).card : ℝ) / s.card) ^ r := by
  classical
  let W := (s ∩ D).powersetCard r
  have hsubset (B : Finset α) (hB : B ∈ s.powersetCard j) (h : r ≤ (B ∩ D).card) :
      ∃ C ∈ W, C ⊆ B := by
    obtain ⟨C, hC⟩ := powersetCard_nonempty.mpr h
    obtain ⟨hCsub, hCsize⟩ := mem_powersetCard.mp hC
    have hCB : C ⊆ B := hCsub.trans inter_subset_left
    have hCD : C ⊆ D := hCsub.trans inter_subset_right
    exact ⟨C, mem_powersetCard.mpr
      ⟨subset_inter (hCB.trans (mem_powersetCard.mp hB).1) hCD, hCsize⟩, hCB⟩
  have hfixed (C : Finset α) (hC : C ∈ W) :
      sliceProbability s j (fun B ↦ C ⊆ B) =
        ((s.card - r).choose (j - r) : ℝ) / (s.card.choose j : ℝ) := by
    obtain ⟨hCsub, hCsize⟩ := mem_powersetCard.mp hC
    simpa only [hCsize] using zz0w s C j (hCsub.trans inter_subset_left)
      (hCsize ▸ hr)
  let n := s.card
  let m := (s ∩ D).card
  have hmn : m ≤ n := card_le_card inter_subset_left
  have hdenj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hdenr : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (hr.trans hj)
  have hchoose : (n.choose j : ℝ) * j.choose r = n.choose r * (n - r).choose (j - r) := by
    exact_mod_cast Nat.choose_mul (n := n) hr
  have hratio : ((n - r).choose (j - r) : ℝ) / (n.choose j : ℝ) =
      (j.choose r : ℝ) / (n.choose r : ℝ) := by
    rw [div_eq_div_iff hdenj.ne' hdenr.ne']
    linarith only [hchoose]
  calc
    sliceProbability s j (fun B ↦ r ≤ (B ∩ D).card)
        ≤ sliceProbability s j (fun B ↦ ∃ C ∈ W, C ⊆ B) := by
      rw [zz00, zz00]
      exact zz0b hsubset
    _ ≤ ∑ C ∈ W, sliceProbability s j (fun B ↦ C ⊆ B) := by
      simp only [zz00]
      exact zz02 _ _ _
    _ = (m.choose r : ℝ) * ((j.choose r : ℝ) / (n.choose r : ℝ)) := by
      rw [sum_congr rfl hfixed, sum_const, nsmul_eq_mul, show W.card = m.choose r from
        card_powersetCard _ _, hratio]
    _ = (j.choose r : ℝ) * ((m.choose r : ℝ) / (n.choose r : ℝ)) := by ring
    _ ≤ (j.choose r : ℝ) * ((m : ℝ) / n) ^ r := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_iff₀ hdenr).mpr
        (by simpa only [mul_comm] using zz1y hmn (hr.trans hj))


theorem zz10 (s D : Finset α) {j : ℕ} {q t : ℝ}
    (hj : j ≤ s.card) (hq : ((s ∩ D).card : ℝ) / s.card ≤ q) :
    sliceProbability s j (fun B ↦ t ≤ (B ∩ D).card) ≤
      (j.choose ⌈t⌉₊ : ℝ) * q ^ ⌈t⌉₊ := by
  let r := ⌈t⌉₊
  have hnonneg : 0 ≤ q := (by positivity : 0 ≤ ((s ∩ D).card : ℝ) / s.card).trans hq
  have hE : (fun B : Finset α ↦ t ≤ (B ∩ D).card) =
      (fun B : Finset α ↦ r ≤ (B ∩ D).card) :=
    funext fun _ ↦ propext Nat.ceil_le.symm
  rw [hE]
  by_cases hr : r ≤ j
  · exact (zz1v s D hj hr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity))
  · have hfalse : (s.powersetCard j).filter (fun B ↦ r ≤ (B ∩ D).card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hB, hhit⟩ := mem_filter.mp hB
      have hcard := (mem_powersetCard.mp hB).2
      have hle : (B ∩ D).card ≤ B.card := card_le_card inter_subset_left
      omega
    unfold sliceProbability
    rw [filter_congr_decidable _ (fun B ↦ r ≤ (B ∩ D).card) _, hfalse]
    simp only [card_empty, Nat.cast_zero, zero_div]
    positivity


theorem zz1u (s D : Finset α) {j k : ℕ} {q : ℝ}
    (hj : j ≤ s.card) (hjk : j ≤ k) (hq : ((s ∩ D).card : ℝ) / s.card ≤ q)
    (hq₁ : q ≤ 1) :
    sliceProbability s j (fun B ↦ (0.24 : ℝ) * k ≤ (B ∩ D).card) ≤
      (2 : ℝ) ^ k * q ^ ((0.24 : ℝ) * k) := by
  let r := ⌈(0.24 : ℝ) * k⌉₊
  have hnonneg : 0 ≤ q := (by positivity : 0 ≤ ((s ∩ D).card : ℝ) / s.card).trans hq
  have hbin : (j.choose r : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow j r).trans (Nat.pow_le_pow_right (by decide) hjk)
  have hceil : (0.24 : ℝ) * k ≤ (r : ℝ) := Nat.le_ceil _
  have hpow : q ^ r ≤ q ^ ((0.24 : ℝ) * k) := by
    rw [← Real.rpow_natCast q r]
    exact Real.rpow_le_rpow_of_exponent_ge' hnonneg hq₁ (by positivity) hceil
  exact (zz10 s D hj hq).trans
    (mul_le_mul hbin hpow (by positivity) (by positivity))

theorem zz49 {s A₁ D : Finset α} {k₁ : ℕ} {η : ℝ}
    (hA₁ : A₁ ∈ s.powersetCard k₁) (hhalf : 2 * k₁ ≤ s.card) (hs : 0 < s.card)
    (hD : (D.card : ℝ) ≤ (71000 * η) ^ 2 * s.card) :
    (((s \ A₁) ∩ D).card : ℝ) / (s \ A₁).card ≤ 2 * (71000 * η) ^ 2 := by
  have hcomp : (s \ A₁).card = s.card - k₁ := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hA₁).1, (mem_powersetCard.mp hA₁).2]
  have hpos : (0 : ℝ) < (s \ A₁).card := by
    exact_mod_cast (show 0 < (s \ A₁).card by omega)
  have hpop : (s.card : ℝ) ≤ 2 * (s \ A₁).card := by
    exact_mod_cast (show s.card ≤ 2 * (s \ A₁).card by omega)
  apply (div_le_iff₀ hpos).mpr
  have hle : (((s \ A₁) ∩ D).card : ℝ) ≤ D.card := by
    exact_mod_cast card_le_card inter_subset_right
  calc
    _ ≤ (71000 * η) ^ 2 * s.card := hle.trans hD
    _ ≤ (71000 * η) ^ 2 * (2 * (s \ A₁).card) :=
      mul_le_mul_of_nonneg_left hpop (sq_nonneg _)
    _ = _ := by ring

theorem zz3e {s A₁ : Finset α} {k₁ k₂ : ℕ} {η : ℝ}
    (hA₁ : A₁ ∈ s.powersetCard k₁) (hk : k₁ + k₂ ≤ s.card)
    (hhalf : 2 * k₁ ≤ s.card) (hs : 0 < s.card) (D : Finset α → Finset α)
    (hD : ((D A₁).card : ℝ) ≤ (71000 * η) ^ 2 * s.card)
    (hη : 2 * (71000 * η) ^ 2 ≤ 1) :
    probability ((orderedPairs s k₁ k₂).filter fun q ↦ q.1 = A₁)
        (fun q ↦ (0.24 : ℝ) * (k₁ + k₂ : ℕ) ≤ (q.2 ∩ D q.1).card) ≤
      (2 : ℝ) ^ (k₁ + k₂) * (2 * (71000 * η) ^ 2) ^ ((0.24 : ℝ) * (k₁ + k₂ : ℕ)) := by
  have hj : k₂ ≤ (s \ A₁).card := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hA₁).1, (mem_powersetCard.mp hA₁).2]
    omega
  rw [zz1r hA₁ (fun q ↦ (0.24 : ℝ) * (k₁ + k₂ : ℕ) ≤ (q.2 ∩ D q.1).card)]
  exact zz1u (s \ A₁) (D A₁) (j := k₂) (k := k₁ + k₂)
    hj (by omega) (zz49 hA₁ hhalf hs hD) hη


theorem zz34 {s : Finset α} {k₁ k₂ : ℕ} {η : ℝ}
    (hk : k₁ + k₂ ≤ s.card) (hhalf : 2 * k₁ ≤ s.card) (hs : 0 < s.card)
    (D : Finset α → Finset α)
    (hD : ∀ A₁ ∈ s.powersetCard k₁, ((D A₁).card : ℝ) ≤ (71000 * η) ^ 2 * s.card)
    (hη : 2 * (71000 * η) ^ 2 ≤ 1) :
    probability (orderedPairs s k₁ k₂)
        (fun q ↦ (0.24 : ℝ) * (k₁ + k₂ : ℕ) ≤ (q.2 ∩ D q.1).card) ≤
      (2 : ℝ) ^ (k₁ + k₂) * (2 * (71000 * η) ^ 2) ^ ((0.24 : ℝ) * (k₁ + k₂ : ℕ)) := by
  rw [zz0y]
  apply zz27 (by positivity)
  intro A₁ hA₁
  rw [← zz1r hA₁ (fun q ↦ (0.24 : ℝ) * (k₁ + k₂ : ℕ) ≤ (q.2 ∩ D q.1).card)]
  exact zz3e hA₁ hk hhalf hs D (hD A₁ hA₁) hη


end

end Green39.Split

end WitnessProbability



section AssemblyBounds

open Finset Real
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section

variable {p : ℕ} [NeZero p]
open Split OnePercent.Fourier



theorem count_subsets {α : Type*} [DecidableEq α] (P : Finset α)
    (B : Finset (Finset α)) {x a k : ℝ} (hx : 0 ≤ x)
    (hp : (P.card : ℝ) ≤ k * exp x)
    (hb : ∀ s ∈ B, s ⊆ P ∧ (s.card : ℝ) ≤ a) :
    (B.card : ℝ) ≤ exp (k + a*x) := by
  classical
  have hweight : ∑ s ∈ P.powerset, exp (-x * s.card) = (1 + exp (-x))^P.card := by
    have h := Finset.prod_one_add (f := fun _ : α => exp (-x)) P
    simp only [prod_const] at h
    simpa only [← Real.exp_nat_mul, mul_comm (-x)] using h.symm
  have hsum : (B.card : ℝ) * exp (-x*a) ≤ (1 + exp (-x)) ^ P.card := by
    rw [← hweight, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (s := B) (g := fun s => exp (-x * (s.card:ℝ))) ?_).trans ?_
    · intro s hs
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hb s hs).2 (neg_nonpos.mpr hx))
    · exact sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (hb s hs).1)
        (fun _ _ _ => (exp_pos _).le)
  have hpow : (1 + exp (-x))^P.card ≤ exp k := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + exp (-x))
      (show 1 + exp (-x) ≤ exp (exp (-x)) by linarith only [Real.add_one_le_exp (exp (-x))]) P.card
    rw [← exp_nat_mul] at h
    apply h.trans (exp_le_exp.mpr ?_)
    calc
      (P.card : ℝ) * exp (-x) ≤ (k * exp x) * exp (-x) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
      _ = k := by rw [exp_neg]; field_simp
  have h := mul_le_mul_of_nonneg_right (hsum.trans hpow) (exp_pos (a*x)).le
  rwa [mul_assoc, ← exp_add, show -x*a+a*x=0 by ring, exp_zero,mul_one,← exp_add] at h

theorem count_witnesses {C : Catalog p} (spec : StageSpec C) {i : ℕ} (hi : i < C.stages) :
    ((witnesses C i).card:ℝ) ≤
      ((C.containers i).card:ℝ) * (C.laws i).card *
        exp ((p.sqrt:ℝ)*(2+0.101*x p i)) := by
  classical
  let k := p.sqrt
  let y := x p i
  have hy : 0 ≤ y := le_trans (by norm_num) (spec.active i hi).le
  let f (P : Points p) := ((P.powersetCard (rSize k)) ×ˢ
    ((P.powerset.filter fun S => S.Nonempty ∧ S.card ≤ sMax k) ×ˢ C.laws i)).filter
    (fun w => FourierFit w.2.1 w.2.2 (7*eta y*w.2.1.card))
  have hsingle (P : Points p) (hP : P ∈ C.containers i) :
      ((f P).card:ℝ) ≤ (C.laws i).card * exp ((k:ℝ)*(2+0.101*y)) := by
    have hsize := spec.containerSize i hi.le P hP
    have hr := count_subsets P (P.powersetCard (rSize k)) (a := (0.1:ℝ)*k) hy hsize (by
      intro R hR
      obtain ⟨hsub,he⟩ := mem_powersetCard.mp hR
      have hh : (rSize k : ℝ)*10 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 10
      exact ⟨hsub, by rw [he]; linarith⟩)
    have hs := count_subsets P (P.powerset.filter fun S => S.Nonempty ∧ S.card ≤ sMax k)
      (a := (0.001:ℝ)*k) hy hsize (by
        intro S hS
        obtain ⟨hsub,_,he⟩ := mem_filter.mp hS
        have hh : (sMax k : ℝ)*1000 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 1000
        exact ⟨mem_powerset.mp hsub,(Nat.cast_le.mpr he).trans (by linarith)⟩)
    unfold f
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hr hs (by positivity) (exp_pos _).le)
      (Nat.cast_nonneg _)).trans_eq
    rw [←exp_add,mul_comm]
    congr 2
    ring
  change (((C.containers i).biUnion f).card:ℝ) ≤ _
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ C.containers i, (C.laws i).card * exp ((k:ℝ)*(2+0.101*y)) := sum_le_sum hsingle
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

def hitBase (y : ℝ) := 2*(71000*eta y)^2
def hitBound (k : ℕ) (y : ℝ) := (2:ℝ)^k * hitBase y ^ ((0.24:ℝ)*k)

theorem base_bound {y : ℝ} : hitBase y ≤ exp (-1966 - 0.44*y) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hc : (2:ℝ)*71000^2 ≤ exp 34 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 34
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  unfold hitBase eta
  rw [mul_pow, ←exp_nat_mul, ←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1
  push_cast
  ring

theorem paid_witnesses (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    exp ((k:ℝ)*(2+0.101*y)) * hitBound k y ≤ exp (-468*(k:ℝ)) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he k
  rw [← exp_nat_mul, mul_one] at h2
  have hq := Real.rpow_le_rpow (show 0 ≤ hitBase y by unfold hitBase; positivity)
    (base_bound (y:=y)) (show 0 ≤ (0.24:ℝ)*k by positivity)
  rw [←exp_mul] at hq
  unfold hitBound
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h2 hq (Real.rpow_nonneg
    (by unfold hitBase; positivity) _) (exp_pos _).le) (exp_pos _).le).trans
  rw [←exp_add,←exp_add]
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hy]

set_option maxHeartbeats 1200000 in
theorem zz4w {C : Catalog p} (spec : StageSpec C) {i : ℕ} (hi : i < C.stages)
    (hk : 100000 ≤ p.sqrt) {w : W p} (hw : w ∈ witnesses C i) :
    probability (orderedPairs (univ : Points p) (half p.sqrt) (rest p.sqrt)) (hits w) ≤
      hitBound p.sqrt (x p i) := by
  obtain ⟨P,_,hw⟩ := mem_biUnion.mp hw
  obtain ⟨hpair,hfit⟩ := mem_filter.mp hw
  have hr := (mem_powersetCard.mp (mem_product.mp hpair).1).2
  have hk0 : 0 < p.sqrt := by omega
  have hs : half p.sqrt + rest p.sqrt = p.sqrt := by dsimp [half,rest]; omega
  let D := fun A : Points p => exceptional (discrepancy (A+w.1) w.2.1 w.2.2)
    (cutoff w.1.card w.2.1.card p.sqrt)
  have hc : (univ : Points p).card = p := by simp
  have hb := zz34 (s := (univ : Points p)) (k₁ := half p.sqrt) (k₂ := rest p.sqrt)
    (η := eta (x p i)) (by rw [hs,hc]; exact Nat.sqrt_le_self _)
    (by rw [hc]; have h := Nat.sqrt_le_self p; dsimp [half]; omega)
    (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne p)) D
    (fun A _ => by
      rw [hc]
      refine zz30 (A+w.1) w.2.1 w.2.2 hk0 (exp_pos _).le ?_ hfit
      rw [hr,le_div_iff₀ (Nat.cast_pos.mpr hk0)]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (0.099:ℝ) ≤ 0.0999) (Nat.cast_nonneg _)).trans
        (numerical (p:=p) hk (Nat.lt_succ_sqrt' p)).2.1)
    (by apply base_bound.trans; apply Real.exp_le_one_iff.mpr; linarith only [spec.active i hi])
  have heq : hits w = fun q => (0.24:ℝ)*p.sqrt ≤ (q.2 ∩ D q.1).card := rfl
  rw [heq]
  simpa only [hs,hitBound,hitBase] using hb

end
end Green39.Assembly

end AssemblyBounds



section AssemblyProbability



open Finset Real Filter Topology
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section

variable {p : ℕ} [NeZero p]
open Split Concentration

theorem prob_or {α} (S : Finset α) (E F : α → Prop) :
    probability S (fun a => E a ∨ F a) ≤ probability S E + probability S F := by
  classical
  unfold probability
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply (card_le_card ?_).trans (card_union_le _ _)
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨h,h₁|h₂⟩ := ha
  · exact mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h,h₂⟩)


theorem union_law (E : Points p → Prop) :
    probability (space p) (fun q => E (q.1 ∪ q.2)) =
      sliceProbability (univ : Points p) p.sqrt E := by
  classical
  rw [zz0x]
  have hsum : half p.sqrt + rest p.sqrt = p.sqrt := by dsimp [half,rest]; omega
  rw [hsum]
  let D := (univ : Points p).powersetCard p.sqrt
  have hfib (A : Points p) (hA : A ∈ D) :
      sliceProbability A (half p.sqrt) (fun B => E (B ∪ (A \ B))) = if E A then 1 else 0 := by
    have ha := (mem_powersetCard.mp hA).2
    have hn : (A.powersetCard (half p.sqrt)).Nonempty :=
      powersetCard_nonempty.mpr (ha ▸ Nat.div_le_self _ _)
    have hfilter : (A.powersetCard (half p.sqrt)).filter (fun B => E (B ∪ (A \ B))) =
        (A.powersetCard (half p.sqrt)).filter (fun _ => E A) := by
      ext B
      simp only [mem_filter]
      apply and_congr_right
      intro hB
      have hu : B ∪ (A \ B) = A := sup_sdiff_cancel_right (mem_powersetCard.mp hB).1
      rw [hu]
    unfold sliceProbability
    rw [hfilter]
    split_ifs with he
    · simp [he, Nat.choose_pos (show half p.sqrt ≤ A.card by rw [ha]; exact Nat.div_le_self _ _)|>.ne']
    · simp [he]
  unfold mean
  change (∑ A ∈ D, sliceProbability A (half p.sqrt) (fun B => E (B ∪ (A \ B)))) / D.card = ((D.filter E).card:ℝ)/D.card
  rw [sum_congr rfl hfib, ← sum_filter]
  simp [D]

theorem hit_union {C : Catalog p} (spec : StageSpec C) (hk : 100000 ≤ p.sqrt) :
    probability (space p) (hitBad C) ≤
      (∑ i ∈ range C.stages, ((C.containers i).card:ℝ) * (C.laws i).card) *
        exp (-468*(p.sqrt:ℝ)) := by
  classical
  have h0 := zz02 (space p) (range C.stages)
    (fun i q => ∃ w ∈ witnesses C i, hits w q)
  simp only [mem_range] at h0
  apply h0.trans
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h1 := zz02 (space p) (witnesses C i) hits
  apply h1.trans
  calc
    _ ≤ ∑ _ ∈ witnesses C i, hitBound p.sqrt (x p i) :=
      sum_le_sum fun w hw => zz4w spec hi' hk hw
    _ = _ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_witnesses spec hi') (by unfold hitBound hitBase; positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left (paid_witnesses _ ((by norm_num : (0:ℝ) ≤ 5000).trans (spec.active _ hi').le)) (by positivity)

def allLaws (C : Catalog p) := (range C.stages).biUnion C.laws

theorem smooth_union (C : Catalog p) (b : ℝ)
    (hb : ∀ μ ∈ allLaws C, probability (space p) (fun q => ¬ typical μ q) ≤ b) :
    probability (space p) (smoothBad C) ≤ ((allLaws C).card:ℝ)*b := by
  have hu := zz02 (space p) (allLaws C) (fun μ q => ¬typical μ q)
  calc
    _ ≤ probability (space p) (fun q => ∃ μ ∈ allLaws C, ¬typical μ q) := by
      apply zz0b
      rintro q _ ⟨i,hi,μ,hμ,h⟩
      exact ⟨μ,mem_biUnion.mpr ⟨i,mem_range.mpr hi,hμ⟩,h⟩
    _ ≤ _ := hu.trans (by rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hb)

theorem cover_upper {C : Catalog p} (spec : StageSpec C) (hk : 100000 ≤ p.sqrt)
    (hsparse : ∀ i < C.stages, 8*log (4*(p:ℝ)) < (sMax p.sqrt:ℝ)*eta (x p i)^2)
    (b : ℝ) (hb : ∀ μ ∈ allLaws C, probability (space p) (fun q => ¬typical μ q) ≤ b) :
    sliceProbability (univ : Points p) p.sqrt (cover p) ≤
      2*p*exp (-(p.sqrt:ℝ)/200000000) +
      sliceProbability (univ : Points p) p.sqrt (fun A => ¬terminalOK C A) +
      ((allLaws C).card:ℝ)*b +
      (∑ i ∈ range C.stages, ((C.containers i).card:ℝ)*(C.laws i).card)*exp (-468*(p.sqrt:ℝ)) := by
  rw [← union_law, ← union_law (fun A => ¬terminalOK C A)]
  have hm := zz0b (fun q hq hc => witness_inclusion spec hk hsparse hq hc)
  have ho := prob_or (space p) CanonicalBalanceFailure (fun q => ¬terminalOK C (q.1 ∪ q.2) ∨ smoothBad C q ∨ hitBad C q)
  have ht := prob_or (space p) (fun q => ¬terminalOK C (q.1 ∪ q.2)) (fun q => smoothBad C q ∨ hitBad C q)
  have hs := prob_or (space p) (smoothBad C) (hitBad C)
  have hbal := zz1p (p:=p) (k:=p.sqrt) (by omega)
  linarith only [hm,ho,ht,hs,hbal,smooth_union C b hb,hit_union spec hk]

end
end Green39.Assembly

end AssemblyProbability



section SparsificationRates









open Filter


namespace OnePercent.Fourier

noncomputable section


def sparsificationCap (k : ℕ) : ℕ := k / 1000

def sparsificationEta (x : ℝ) : ℝ := Real.exp (-1000 - 0.22 * x)


theorem zz2n {k : ℕ} (hk : 2000 ≤ k) {x : ℝ}
    (hx : x ≤ Real.log (2 * (k : ℝ))) :
    Real.exp (-2000) / 4000 * (k : ℝ) ^ (0.56 : ℝ) ≤
      (sparsificationCap k : ℝ) * sparsificationEta x ^ 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkcap : (k : ℝ) / 2000 ≤ (sparsificationCap k : ℝ) := by
    have h : k ≤ 2000 * (k / 1000) := by omega
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2000), mul_comm]
    exact_mod_cast h
  have htwo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-0.44 : ℝ) := by
    calc
      (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have heta : Real.exp (-2000) * ((1 / 2 : ℝ) * (k : ℝ) ^ (-0.44 : ℝ)) ≤
      sparsificationEta x ^ 2 := by
    calc
      _ ≤ Real.exp (-2000) * ((2 : ℝ) ^ (-0.44 : ℝ) * (k : ℝ) ^ (-0.44 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (by positivity))
          (Real.exp_nonneg _)
      _ = Real.exp (-2000 - 0.44 * Real.log (2 * (k : ℝ))) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hkpos.le,
          Real.rpow_def_of_pos (mul_pos (by norm_num) hkpos), ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((-1000 - 0.22 * x) + (-1000 - 0.22 * x)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [sparsificationEta, sq, Real.exp_add]
  calc
    _ = ((k : ℝ) / 2000) *
        (Real.exp (-2000) * ((1 / 2 : ℝ) * (k : ℝ) ^ (-0.44 : ℝ))) := by
      rw [show (0.56 : ℝ) = 1 + (-0.44) by norm_num, Real.rpow_add hkpos, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul hkcap heta (by positivity) (Nat.cast_nonneg _)



theorem zz1l (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, 0 < p → (p : ℝ) ≤ 2 * (k : ℝ) ^ 2 →
      ∀ x : ℝ, x ≤ Real.log ((p : ℝ) / k) →
        M * Real.log (4 * (p : ℝ)) < (sparsificationCap k : ℝ) * sparsificationEta x ^ 2 := by
  let c := Real.exp (-2000) / 4000
  have hc : 0 < c := by dsimp [c]; positivity
  have hDen : 0 < 5 * (M + 1) := by linarith
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.56)).bound
    (div_pos hc hDen)
  have hnat := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [eventually_ge_atTop (2000 : ℕ), hnat] with k hk hlog p hp hpUpper x hx
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hLogPos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hLogp : Real.log (4 * (p : ℝ)) ≤ 5 * Real.log (k : ℝ) := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    calc
      _ ≤ Real.log (8 * (k : ℝ) ^ 2) := Real.log_le_log (by positivity) (by linarith)
      _ = 3 * Real.log (2 : ℝ) + 2 * Real.log (k : ℝ) := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_mul (by norm_num)
          (pow_ne_zero _ hkpos.ne'), Real.log_pow, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk2]
  have hxUpper : x ≤ Real.log (2 * (k : ℝ)) := by
    refine hx.trans (Real.log_le_log (div_pos (by exact_mod_cast hp) hkpos) ?_)
    rw [div_le_iff₀ hkpos]
    nlinarith only [hpUpper]
  change ‖Real.log (k : ℝ)‖ ≤ c / (5 * (M + 1)) * ‖(k : ℝ) ^ (0.56 : ℝ)‖ at hlog
  rw [Real.norm_of_nonneg hLogPos.le, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hDen] at hlog
  calc
    _ ≤ M * (5 * Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left hLogp hM
    _ < Real.log (k : ℝ) * (5 * (M + 1)) := by nlinarith only [hLogPos]
    _ ≤ c * (k : ℝ) ^ (0.56 : ℝ) := hlog
    _ ≤ _ := zz2n hk hxUpper



theorem zz0u (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ p : ℕ in atTop, ∀ x : ℝ, x ≤ Real.log ((p : ℝ) / p.sqrt) →
      M * Real.log (4 * (p : ℝ)) <
        (sparsificationCap p.sqrt : ℝ) * sparsificationEta x ^ 2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (zz1l M hM)
  have hthreshold : ∀ᶠ p : ℕ in atTop, (max K 3) ^ 2 ≤ p := eventually_ge_atTop _
  filter_upwards [hthreshold] with p hp x hx
  have hsqrt := Nat.le_sqrt'.mpr hp
  have h3 : 3 ≤ p.sqrt := (le_max_right K 3).trans hsqrt
  have hp2 : p ≤ 2 * p.sqrt ^ 2 := by
    have hnext := Nat.lt_succ_sqrt' p
    rw [Nat.succ_eq_add_one] at hnext
    nlinarith [Nat.mul_le_mul_left p.sqrt h3]
  have hpPos : 0 < p := Nat.sqrt_pos.mp (by omega)
  exact hK p.sqrt ((le_max_left K 3).trans hsqrt) p hpPos (by exact_mod_cast hp2) x hx


end

end OnePercent.Fourier

end SparsificationRates



section TerminalRates








open Finset
open scoped BigOperators Classical

namespace Green39.Terminal

noncomputable section

theorem zz0z (a b r : ℕ) :
    (a.choose r : ℝ) / (b.choose r : ℝ) =
      ∏ i ∈ range r, (((a - i : ℕ) : ℝ) / ((b - i : ℕ) : ℝ)) := by
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  exact (mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos r).ne')).symm

theorem zz4q {p k r : ℕ} (hkp : k ≤ p) (hr : r ≤ k) :
    (((p - r).choose (k - r) : ℕ) : ℝ) / (p.choose k : ℝ) ≤ ((k : ℝ) / p) ^ r := by
  have hpos : 0 < (p.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkp
  have hpos' : 0 < (p.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (hr.trans hkp)
  have heq : (((p - r).choose (k - r) : ℕ) : ℝ) / (p.choose k : ℝ) =
      (k.choose r : ℝ) / (p.choose r : ℝ) := by
    apply (div_eq_div_iff hpos.ne' hpos'.ne').mpr
    have h := Nat.choose_mul (n := p) hr
    exact_mod_cast (by simpa only [mul_comm] using h.symm :
      (p - r).choose (k - r) * p.choose r = k.choose r * p.choose k)
  rw [heq, zz0z k p r, ← show
    (∏ _i ∈ range r, (k : ℝ) / p) = ((k : ℝ) / p) ^ r by rw [prod_const, card_range]]
  refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
  have hi' : i < r := by simpa only [card_range, mem_range] using hi
  have hki : i ≤ k := hi'.le.trans hr
  have hpi : i < p := hi'.trans_le (hr.trans hkp)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hpi
  have hpi' : 0 < ((p - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hpi
  have hkpr : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have h := mul_nonneg (Nat.cast_nonneg i : 0 ≤ (i : ℝ)) (sub_nonneg.mpr hkpr)
  apply (div_le_div_iff₀ hpi' hp).mpr
  rw [Nat.cast_sub hki, Nat.cast_sub hpi.le]
  nlinarith


theorem zz44 {p k m L : ℕ} {M : ℝ}
    (hkp : k ≤ p) (hr : L + 1 ≤ k)
    (hm : (m : ℝ) * ((k : ℝ) / p) ≤ M) :
    irregularBound p k m L ≤
      (p : ℝ) * Real.exp (2 * M - ((L + 1 : ℕ) : ℝ) * Real.log 2) := by
  let r := L + 1
  let q : ℝ := (k : ℝ) / p
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbin : (m.choose r : ℝ) * (2 * q) ^ r ≤ Real.exp (2 * M) := by
    by_cases hm' : r ≤ m
    swap
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm'), Real.exp_nonneg]
    calc
      _ ≤ (2 * q + 1) ^ m := by
        rw [add_pow]
        have hm'' : r ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hm')
        simpa only [one_pow, mul_one, one_mul, mul_comm] using
          (single_le_sum (f := fun i ↦ (2 * q) ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
            (fun i _ ↦ by positivity) hm'')
      _ ≤ (Real.exp (2 * q)) ^ m :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (2 * ((m : ℝ) * q)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hr2 : 0 < (2 : ℝ) ^ r := by positivity
  have hb : (m.choose r : ℝ) * q ^ r ≤ Real.exp (2 * M - (r : ℝ) * Real.log 2) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply (le_div_iff₀ hr2).mpr
    rw [mul_pow] at hbin
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hbin
  calc
    _ = (p : ℝ) * ((m.choose r : ℝ) * (((p - r).choose (k - r) : ℝ) / p.choose k)) := by
      dsimp [irregularBound, r]
      ring
    _ ≤ (p : ℝ) * ((m.choose r : ℝ) * q ^ r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (zz4q hkp hr) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem zz39 {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have hpos : 0 < 1 - y := by linarith
  apply (Real.le_log_iff_exp_le hpos).mp
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [inv_eq_one_div]
  have h : 1 / (1 - y) ≤ 1 + 2 * y := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hy (show 0 ≤ 1 - 2 * y by linarith)]
  linarith



theorem zz3s {p k m : ℕ} (hp : 0 < p) (hkm : 2 * (k + m) ≤ p) :
    Real.exp (-4 * ((m : ℝ) * k / p)) ≤ (p - m).choose k / (p.choose k : ℝ) := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hkp : k ≤ p := by omega
  rw [zz0z (p - m) p k]
  calc
    _ = (Real.exp (-4 * ((m : ℝ) / p))) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ = ∏ _i ∈ range k, Real.exp (-4 * ((m : ℝ) / p)) := by rw [prod_const, card_range]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun i _ ↦ Real.exp_nonneg _) fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      have hip : i < p := hi'.trans_le hkp
      have hmip : m + i ≤ p := by omega
      have hpi : 0 < ((p : ℝ) - i) := sub_pos.mpr (by exact_mod_cast hip)
      have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - i := by
        have h : 2 * i ≤ p := by omega
        have hh : (2 : ℝ) * i ≤ p := by exact_mod_cast h
        linarith
      have hmhalf : (m : ℝ) / ((p : ℝ) - i) ≤ 1 / 2 := by
        apply (div_le_iff₀ hpi).mpr
        have h : 2 * m + i ≤ p := by omega
        have hh : (2 : ℝ) * m + i ≤ p := by exact_mod_cast h
        linarith
      have hmfrac : (m : ℝ) / ((p : ℝ) - i) ≤ 2 * ((m : ℝ) / p) := by
        apply (div_le_iff₀ hpi).mpr
        have h := mul_le_mul_of_nonneg_left hhalf
          (show 0 ≤ 2 * ((m : ℝ) / p) by positivity)
        have he : 2 * ((m : ℝ) / p) * ((p : ℝ) / 2) = m := by field_simp
        rwa [he] at h
      calc
        _ ≤ Real.exp (-2 * ((m : ℝ) / ((p : ℝ) - i))) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 - (m : ℝ) / ((p : ℝ) - i) :=
          zz39 (div_nonneg (Nat.cast_nonneg _) hpi.le) hmhalf
        _ = _ := by
          rw [Nat.cast_sub (show i ≤ p - m by omega), Nat.cast_sub (show m ≤ p by omega),
            Nat.cast_sub hip.le]
          field_simp
          ring

end

end Green39.Terminal

end TerminalRates



