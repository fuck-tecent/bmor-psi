import Conjectures.Goldbach.KcOmegaTargetHalfJ50.KPure
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCRawOff
import Conjectures.Goldbach.KcTargetThm113Powers.SharpPath
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MinorReduction
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ExplicitMajor
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContr
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

namespace KcOmegaHalfJ50.KBlocks
open Classical Finset Filter KcThm26 KcThm26.CM ChowlaRMC ChowlaRUON GoldbachAppendixC
open GoldbachAppendixC.Pure KcOmegaHalfJ50.KPure
noncomputable section

local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Maximum admissible slack g for general k ≥ 7 and 0 < θ2 < (k - 6) / (2 * k + 4). -/
def kg (k : ℕ) (θ2 : ℝ) : ℝ :=
  min (1 / 100 : ℝ) ((((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ2) / (40 * (k : ℝ)))

def kZeta (g : ℝ) : ℝ := 1 - g
def kC (g : ℝ) : ℝ := g
def kRho (θ2 g : ℝ) : ℝ := 1 - θ2 - g
def kIota (θ2 g : ℝ) : ℝ := 1 - 2 * θ2 - 2 * g
def kEPure (k : ℕ) (θ2 g : ℝ) : ℝ := (k : ℝ) * kIota θ2 g / 2
def kEKer (k : ℕ) (θ2 g : ℝ) : ℝ := kEPure k θ2 g - g
def kE0 (k : ℕ) (θ2 g : ℝ) : ℝ := kEPure k θ2 g - 2 * g
def kE (k : ℕ) (θ2 g : ℝ) : ℝ := kE0 k θ2 g + 2 * kZeta g - 4 * kC g
def kA0 (k : ℕ) (θ2 g : ℝ) : ℝ := kEPure k θ2 g + 1
def kTwist (k : ℕ) (θ2 g : ℝ) : ℝ := KcThm26.majorTwist (kC g) (kE k θ2 g) (kA0 k θ2 g)
def kEMaj (k : ℕ) (θ2 g : ℝ) : ℝ := kEPure k θ2 g + 1
def kCMaj (k : ℕ) (θ2 g : ℝ) : ℝ := 1 + 3 * kA0 k θ2 g + 2 * (k : ℝ)

def kMk (k : ℕ) (θ2 g : ℝ) : ℝ :=
  max (5 * (2 * kEMaj k θ2 g + 2 * kCMaj k θ2 g + 5) + 10)
    (400 * (k : ℝ) + 20 * kEPure k θ2 g + 300)

def kB0 (k : ℕ) (θ2 g : ℝ) : ℝ :=
  max (max (kTwist k θ2 g + 2)
    (50 * (2 * (k : ℝ) * kIota θ2 g + (kE k θ2 g + 2) + 4 * kC g + 3 * kA0 k θ2 g + 3)))
    (kMk k θ2 g + 10)

lemma kg_pos {k : ℕ} (hk : 7 ≤ k) {θ2 : ℝ} (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) :
    0 < kg k θ2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 4 := by linarith
  have hnum : (2 * (k : ℝ) + 4) * θ2 < (k : ℝ) - 6 := by
    have := (lt_div_iff₀ hden).mp hθ
    linarith
  unfold kg
  exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))

lemma kg_le_cent (k : ℕ) (θ2 : ℝ) : kg k θ2 ≤ 1 / 100 := min_le_left _ _

lemma kg_mul_le {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hg : g ≤ kg k θ2) :
    40 * (k : ℝ) * g ≤ ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ2 := by
  have hk0 : (0 : ℝ) < 40 * (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hle : g ≤ (((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * θ2) / (40 * (k : ℝ)) :=
    hg.trans (min_le_right _ _)
  have := (le_div_iff₀ hk0).mp hle
  linarith

lemma theta_lt_half {k : ℕ} (hk : 7 ≤ k) {θ2 : ℝ}
    (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) : θ2 < 1 / 2 := by
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 4 := by linarith
  have hnum : (2 * (k : ℝ) + 4) * θ2 < (k : ℝ) - 6 := by
    have := (lt_div_iff₀ hden).mp hθ
    linarith
  nlinarith

lemma kEPure_lower {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hg : g ≤ kg k θ2) :
    3 + 2 * θ2 + 19 * (k : ℝ) * g ≤ kEPure k θ2 g := by
  have h := kg_mul_le hk hg
  unfold kEPure kIota
  linarith

lemma kEPure_gt_three {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hg0 : 0 < g) (hg : g ≤ kg k θ2) : 3 < kEPure k θ2 g := by
  have h := kEPure_lower hk hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  nlinarith

lemma kIota_pos {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hg0 : 0 < g) (hg : g ≤ kg k θ2) : 0 < kIota θ2 g := by
  have hE := kEPure_gt_three hk hθ0 hg0 hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold kEPure at hE
  nlinarith

lemma kIota_lt_one {θ2 g : ℝ} (hθ0 : 0 < θ2) (hg0 : 0 < g) : kIota θ2 g < 1 := by
  unfold kIota; linarith

lemma kSaving_lower {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hg0 : 0 < g) (hg : g ≤ kg k θ2) :
    3 * g ≤ kE k θ2 g / 2 - kZeta g - 3 / 2 - θ2 - g := by
  have hE := kEPure_lower hk hg
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  unfold kE kE0 kZeta kC
  nlinarith

set_option maxHeartbeats 1800000 in
private theorem unlinked_scale_k {A0 Mk L Y : ℝ} (hA0 : 0 < A0)
    (hMk1 : 10 * A0 + 2 ≤ Mk) (hMk2 : A0 + 3 ≤ Mk) (hL : 2 ≤ L) (hY : L ^ Mk ≤ 4 * Y) :
    2 * L ^ A0 ≤ Y ∧ Y ^ (-(1 : ℝ) / 10) ≤ L ^ (-A0) := by
  have hL1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hYM : L ^ (Mk - 2) ≤ Y := by
    have aux : 4 * L ^ (Mk - 2) ≤ L ^ Mk := calc
      4 * L ^ (Mk - 2) ≤ L ^ (2 : ℝ) * L ^ (Mk - 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_two]; nlinarith
      _ = L ^ (2 + (Mk - 2)) := (Real.rpow_add hpos _ _).symm
      _ = L ^ Mk := by congr 1; ring
    linarith
  refine ⟨?_, ?_⟩
  · calc
      2 * L ^ A0 ≤ L ^ (1 : ℕ) * L ^ A0 := by rw [pow_one]; gcongr
      _ = L ^ (1 + A0) := by rw [Real.rpow_add hpos, Real.rpow_one, pow_one]
      _ ≤ L ^ (Mk - 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ Y := hYM
  · have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos (Mk - 2)) hYM
      (by norm_num : -(1 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul hpos.le] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

set_option maxHeartbeats 1800000 in
private theorem birthWeight_bound_k (P : KcThm26.CM.MomentParams) {k : ℕ} (hH : 4 ≤ P.H)
    (hcard : P.Jp.card = k) {d a : ℕ} (ha : a ∈ KcThm26.CM.Ad P.lam P.H P.Jp P.Y d)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ ≤ 2) : ‖birthWeight u a‖ ≤ (2 : ℝ) ^ k := by
  obtain ⟨f, hf, haeq⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hinj : Set.InjOn f (P.Jp : Set ℕ) := by
    intro j hj j' hj' he
    by_contra hne
    have h := hf j hj
    have h' := hf j' hj'
    rw [he] at h
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam := P.lam) hH hne
      ⟨h.2.2.1, h.2.2.2⟩ ⟨h'.2.2.1, h'.2.2.2⟩
  have hpf := (ADPARAMS_sqfree_prod P.Jp f (fun j hj => (hf j hj).1) hinj).2.1
  rw [← haeq] at hpf
  have hc : a.primeFactors.card ≤ k := by rw [hpf, ← hcard]; exact card_image_le
  calc ‖birthWeight u a‖ = ∏ p ∈ a.primeFactors, ‖u p‖ := by simp [birthWeight]
       _ ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hu p)
       _ = (2 : ℝ) ^ a.primeFactors.card := by simp
       _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hc

set_option maxHeartbeats 1800000 in
private theorem column_bound_k {ι : Type*} (S : Finset ι) (K : ι → ι → ℂ) (f : ι → ℂ)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hK : OpBound S K B) (hf : ∀ x ∈ S, ‖f x‖ ≤ M) :
    OpBound S (fun x y => K x y * f y) (M * B) := by
  intro x y
  have h := hK x (fun j => y j * f j)
  have hsum : (∑ i ∈ S, ∑ j ∈ S, star (x i) * y j * (K i j * f j)) =
      ∑ i ∈ S, ∑ j ∈ S, star (x i) * (y j * f j) * K i j :=
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [hsum]
  apply h.trans
  have hy : Real.sqrt (∑ j ∈ S, ‖y j * f j‖ ^ 2) ≤
      M * Real.sqrt (∑ j ∈ S, ‖y j‖ ^ 2) := by
    rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf j hj) 2) (sq_nonneg _)
  calc _ ≤ B * Real.sqrt (∑ i ∈ S, ‖x i‖ ^ 2) * (M * Real.sqrt (∑ j ∈ S, ‖y j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hy (mul_nonneg hB (Real.sqrt_nonneg _))
       _ = _ := by ring

set_option maxHeartbeats 1800000 in
private theorem birth_cover_k (P : KcThm26.CM.MomentParams) {k : ℕ} (m : ℕ) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hk : P.k = k) (hV : 0 < VV P.lam P.H P.Jp)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ ≤ 2) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ j, OpBound (blockSet (P.slots m) j) (P.blockKernel j) B) :
    weightedBound P.weight (birthDiag P m u) ((2 : ℝ) ^ k * B) := by
  let T (j : P.Block) (x y : P.Space) := P.blockKernel j x y * birthWeight u (y.1.val.2 / j.1)
  apply cover_by_values (ι := P.Space) (β := P.Block) (N := (P.Jn + 1) ^ P.k)
    P.weight P.weight_nonneg (P.slots m) (birthDiag P m u) T (pow_pos (Nat.succ_pos _) _)
    (by positivity) (fun x => P.block_degree m x hH hJ)
  · intro j
    apply column_bound_k _ _ _ (by positivity) hB (hblock j)
    intro y hy
    exact birthWeight_bound_k P hH (hJ.trans hk)
      (P.in_block_facts (m := m) (x := y) (j := j) ((mem_blockSet (P.slots m) j y).mp hy) hH).2.2.1 u hu
  · intro x y
    unfold birthDiag
    rw [← mul_assoc, P.cover_entry m x y hH hV, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hboth : j ∈ P.slots m x ∧ j ∈ P.slots m y
    · simp only [coveredValue, ite_eq_left hboth, T]
      by_cases hc : Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1)
      · have hd : j.1 = KcThm26.CM.MomentParams.divisor x.1.val y.1.val :=
          congrArg (@Prod.fst ℕ (Finset Point × P.Memory))
            (P.block_edge (m := m) (x := x) (y := y) (j := j) hH hboth.1 hboth.2 hc).2
        simp only [KcThm26.CM.MomentParams.incoming, ← hd, mul_assoc]
      · have hz : P.blockKernel j x y = 0 := by
          simp [KcThm26.CM.MomentParams.blockKernel, KcThm26.CM.MomentParams.blockCoords,
            KcThm26.CM.unlinkKernel, hc]
        simp [hz]
    · simp [coveredValue, hboth]

set_option maxHeartbeats 1800000 in
theorem sharp_unlinked_k (k : ℕ) {A0 θ2 Mk : ℝ} (hA0 : 0 < A0) (hθ0 : 0 < θ2)
    (hMk1 : 10 * A0 + 2 ≤ Mk) (hMk2 : A0 + 3 ≤ Mk)
    (η ψ : ℝ → ℝ) (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : KcThm26.CM.MomentParams),
      P.η = η → P.ψ = ψ → P.k = k → P.A = A0 → 4 ≤ P.H →
      ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
      (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) → 2 ≤ LL P.H →
      LL P.H ^ Mk ≤ 4 * (P.Y : ℝ) →
      Real.log (P.Y : ℝ) ≤ 4 * LL P.H ^ θ2 →
      ∀ m, weightedBound P.weight (restrictKernel (sharpSource P) (P.diagMatrix m))
        (C * LL P.H ^ (-(A0 - θ2))) := by
  obtain ⟨C, hC, hbase⟩ := KcThm26.CM.unlinked_main (A₀ := A0) hA0 k η hη ψ hψ hsupp
  refine ⟨(2 : ℝ) ^ k * (10 * C), by positivity, ?_⟩
  intro P hηP hψP hk hA hH sc hv hL hY hlog m
  let L := LL P.H
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨hbig, hsmall⟩ := unlinked_scale_k hA0 hMk1 hMk2 hL hY
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos fun j hj => by linarith [hv j hj]
  have hn : 0 ≤ 10 * C * L ^ (-(A0 - θ2)) := by positivity
  have he : birthDiag P m (fun _ => (1 : ℂ)) = P.diagMatrix m := by
    funext x y
    simp only [birthDiag, birthWeight, Finset.prod_const_one, mul_one]
  rw [← he, mul_assoc]
  refine restrict_weightedBound _ _ P.weight_nonneg _ (mul_nonneg (by positivity) hn) ?_
  apply birth_cover_k P m hH sc.card hk hV (fun _ => (1 : ℂ)) (fun _ => by norm_num) hn
  intro j
  apply P.assembled_block_bound m hH sc.dOne hn _ j
  intro d _ hd _ v hv'
  have hyp := hbase P.lam P.H hH P.Jp (sc.card.trans hk) hv P.M P.N₀ P.Y P.D
    sc.yOne (Real.one_le_rpow hL1 hA0.le) hbig sc.dOne P.s sc.sRange P.t P.r
    sc.rRange d hd v hv'
  apply OpBound.mono (N := C * (L ^ (-A0) + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (P.Y : ℝ) + 1))
  · intro f g
    simpa only [KcThm26.CM.unlinkKernel, hA, hηP, hψP, det, Finset.sum_filter,
      mul_ite, mul_zero, mul_assoc] using hyp f g
  · have hy1 : (1 : ℝ) ≤ P.Y := by exact_mod_cast sc.yOne
    have h1 := Real.one_le_rpow hL1 hθ0.le
    have hlog' : Real.log (P.Y : ℝ) + 1 ≤ 5 * L ^ θ2 := by change _ ≤ 5 * LL P.H ^ _; linarith
    calc
      _ ≤ C * (L ^ (-A0) + L ^ (-A0)) * (5 * L ^ θ2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hC.le) hlog'
          (by linarith [Real.log_nonneg hy1]) (by positivity)
      _ = 10 * C * L ^ (-A0 + θ2) := by rw [Real.rpow_add hLp]; ring
      _ = 10 * C * L ^ (-(A0 - θ2)) := by congr 2; ring

structure KModelData (k : ℕ) (θ2 g L : ℝ) (P : KcThm26.CM.MomentParams) : Prop where
  logEq : L = ChowlaRUON.LL P.H
  marks : P.k = k
  markRange : P.Jp = range k
  window : P.η = bump0
  cutoff : P.ψ = cutoff0
  arc : P.A = kA0 k θ2 g
  hFour : 4 ≤ P.H
  scales : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r
  primeMass : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j
  yCap : 4 * P.Y ≤ P.H
  yLower : L ^ (kMk k θ2 g) ≤ 4 * (P.Y : ℝ)
  logY : Real.log (P.Y : ℝ) ≤ 4 * L ^ θ2
  firstLower : kMk k θ2 g * Real.log L ≤ P.firstScale
  separation : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)
  jLow : L ^ (kIota θ2 g) ≤ (P.Jn : ℝ) + 1
  jHigh : (P.Jn : ℝ) ≤ L ^ (kIota θ2 g)
  memory : ((P.k * (2 * P.R) : ℕ) : ℝ) ≤ L
  rHigh : (P.R : ℝ) ≤ L ^ (kRho θ2 g)
  rLow : L ^ (kRho θ2 g) / 2 ≤ (P.R : ℝ)

def KKernelBound (k : ℕ) (θ2 g : ℝ) : Prop :=
  ∀ᶠ L : ℝ in Filter.atTop, ∀ (P : KcThm26.CM.MomentParams),
    KModelData k θ2 g L P → ChowlaRMC.weightedBound P.weight
      (restrictKernel (sharpSource P) (P.matrix (P.k * (2 * P.R)))) (L ^ (-(kEKer k θ2 g)))

def KRawBound (k : ℕ) (θ2 g : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    KModelData k θ2 g L P → weightedBound P.weight (restrictKernel (sharpSource P)
      (P.offMatrix (rawKernel P.ψ P.Y) (P.k * (2 * P.R)))) (C * L ^ (-(kEPure k θ2 g)))

set_option maxHeartbeats 1800000 in
theorem k_raw_rows_budget {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hg0 : 0 < g) (hg : g ≤ kg k θ2) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
      KModelData k θ2 g L P →
      let m := P.k * (2 * P.R)
      (180 : ℝ) ^ P.k * P.rawSaving m ≤ L ^ (-(kEMaj k θ2 g)) ∧
      (60 : ℝ) ^ P.k * (((m : ℝ) + 1) ^ P.k * (3 ^ P.k * ((10 : ℝ) ^ 14 * 30 ^ P.k *
        (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))))) ≤ L ^ (-(2 * kEMaj k θ2 g + 2)) ∧
      (180 : ℝ) ^ P.k * max 33 (P.rawSaving m) ≤ L ^ (2 : ℝ) := by
  let Kconst : ℝ := 60 ^ k * (2 : ℝ) ^ k * (3 ^ k * (10 ^ 14 * 30 ^ k * 2))
  filter_upwards [eventually_ge_atTop Kconst, eventually_ge_atTop (35 * (180 : ℝ) ^ k),
    eventually_ge_atTop (100 * (2 : ℝ) ^ k), eventually_ge_atTop (4 : ℝ)] with L hK hA hl h4
  intro P D m
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hEp : 3 < kEPure k θ2 g := kEPure_gt_three hk hθ0 hg0 hg
  have hMk_lo : 400 * (k : ℝ) + 20 * kEPure k θ2 g + 300 ≤ kMk k θ2 g := le_max_right _ _
  have hm : (m : ℝ) ≤ L := D.memory
  have hmk : ((m : ℝ) + 1) ^ P.k ≤ (2 : ℝ) ^ k * L ^ (k : ℝ) := by
    rw [D.marks]
    calc ((m : ℝ) + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
         _ = (2 : ℝ) ^ k * L ^ k := mul_pow _ _ _
         _ = _ := by rw [Real.rpow_natCast]
  have hslot : L ^ (2 * kEPure k θ2 g) ≤ (P.slotNumber : ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber, D.marks, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc L ^ (2 * kEPure k θ2 g) = (L ^ (kIota θ2 g)) ^ k := by
           rw [← Real.rpow_natCast (L ^ (kIota θ2 g)), ← Real.rpow_mul hp.le]
           congr 1; unfold kEPure; ring
         _ ≤ _ := pow_le_pow_left₀ (by positivity) D.jLow k
  have hms : (m : ℝ) / (P.slotNumber : ℝ) ≤ L ^ (-(kEMaj k θ2 g + 1)) := by
    calc _ ≤ L / L ^ (2 * kEPure k θ2 g) := div_le_div₀ hp.le hm (by positivity) hslot
         _ = L ^ (1 - 2 * kEPure k θ2 g) := by rw [Real.rpow_sub hp, Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by unfold kEMaj; linarith)
  have hexp : Real.exp (-P.firstScale / 4) ≤ L ^ (-(kMk k θ2 g / 4)) := by
    rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
  have htail : 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ L ^ (-(kEMaj k θ2 g + 1)) := by
    calc _ ≤ 100 * ((2 : ℝ) ^ k * L ^ (k : ℝ)) * L ^ (-(kMk k θ2 g / 4)) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hmk (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
         _ = (100 * (2 : ℝ) ^ k) * (L ^ (k : ℝ) * L ^ (-(kMk k θ2 g / 4))) := by ring
         _ ≤ L * (L ^ (k : ℝ) * L ^ (-(kMk k θ2 g / 4))) := mul_le_mul_of_nonneg_right hl (by positivity)
         _ = L ^ (1 + (k : ℝ) + -(kMk k θ2 g / 4)) := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by unfold kEMaj; linarith)
  have hsave : P.rawSaving m ≤ 2 * L ^ (-(kEMaj k θ2 g + 1)) := by
    unfold KcThm26.CM.MomentParams.rawSaving; linarith only [hms, htail]
  have hneg : L ^ (-(kEMaj k θ2 g + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by unfold kEMaj; linarith)
  have hy : L ^ (kMk k θ2 g - 1) ≤ (P.Y : ℝ) := by
    have hh := calc 4 * L ^ (kMk k θ2 g - 1) ≤ L * L ^ (kMk k θ2 g - 1) :=
                      mul_le_mul_of_nonneg_right h4 (by positivity)
                    _ = L ^ (kMk k θ2 g) := by
                      conv_lhs => lhs; rw [← Real.rpow_one L]
                      rw [← Real.rpow_add hp]; congr 1; ring
    linarith only [hh, D.yLower]
  have hry : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-((kMk k θ2 g - 1) / 5)) := by
    calc _ ≤ (L ^ (kMk k θ2 g - 1)) ^ (-(1 : ℝ) / 5) :=
           Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hy (by norm_num)
         _ = L ^ ((kMk k θ2 g - 1) * (-(1 : ℝ) / 5)) := (Real.rpow_mul hp.le _ _).symm
         _ = _ := by congr 1; ring
  have hre : Real.exp (-P.firstScale) ≤ L ^ (-((kMk k θ2 g - 1) / 5)) := by
    have hs : Real.exp (-P.firstScale) ≤ L ^ (-kMk k θ2 g) := by
      rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · rw [D.marks]
    have h2 : 2 * (180 : ℝ) ^ k ≤ L := by linarith [hA, (by positivity : (0 : ℝ) ≤ (180 : ℝ) ^ k)]
    calc _ ≤ (180 : ℝ) ^ k * (2 * L ^ (-(kEMaj k θ2 g + 1))) :=
           mul_le_mul_of_nonneg_left hsave (by positivity)
         _ = (2 * (180 : ℝ) ^ k) * L ^ (-(kEMaj k θ2 g + 1)) := by ring
         _ ≤ L * L ^ (-(kEMaj k θ2 g + 1)) := mul_le_mul_of_nonneg_right h2 (by positivity)
         _ = L ^ (1 + -(kEMaj k θ2 g + 1)) := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp]
         _ = _ := by congr 1; ring
  · have hs : Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤
        2 * L ^ (-((kMk k θ2 g - 1) / 5)) := by linarith only [hry, hre]
    rw [D.marks] at hmk ⊢
    calc _ ≤ 60 ^ k * (((2 : ℝ) ^ k * L ^ (k : ℝ)) * (3 ^ k * (10 ^ 14 * 30 ^ k *
              (2 * L ^ (-((kMk k θ2 g - 1) / 5)))))) := by gcongr
         _ = Kconst * (L ^ (k : ℝ) * L ^ (-((kMk k θ2 g - 1) / 5))) := by dsimp [Kconst]; ring
         _ ≤ L * (L ^ (k : ℝ) * L ^ (-((kMk k θ2 g - 1) / 5))) :=
           mul_le_mul_of_nonneg_right hK (by positivity)
         _ = L ^ (1 + (k : ℝ) + -((kMk k θ2 g - 1) / 5)) := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by unfold kEMaj; linarith)
  · rw [D.marks]
    have hr : P.rawSaving m ≤ 33 := by linarith only [hsave, hneg]
    rw [max_eq_left hr]
    calc (180 : ℝ) ^ k * 33 ≤ L := by
           linarith [hA, (by positivity : (0 : ℝ) ≤ (180 : ℝ) ^ k)]
         _ ≤ _ := by rw [Real.rpow_two]; nlinarith

theorem k_raw_schur_absorb {k : ℕ} {L Ep Em A M U D C : ℝ} (hL : 1 ≤ L) (hE : Ep ≤ Em)
    (hA : A ≤ L ^ (-Em)) (hM : M ≤ L ^ (-(2 * Em + 2))) (hU : U ≤ L ^ (2 : ℝ))
    (hD : D ≤ 4 ^ k * C * L ^ (-Ep)) :
    A + 2 * (Real.sqrt M * Real.sqrt U) + 2 * D ≤ (3 + 2 * 4 ^ k * C) * L ^ (-Ep) := by
  have hp := zero_lt_one.trans_le hL
  have hr : Real.sqrt M * Real.sqrt U ≤ L ^ (-Em) := by
    calc _ ≤ Real.sqrt (L ^ (-(2 * Em + 2))) * Real.sqrt (L ^ (2 : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
         _ = L ^ (-(2 * Em + 2) * (1 / 2) + 2 * (1 / 2)) := by
           rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
             ← Real.rpow_add hp]
         _ = _ := by congr 1; ring
  have hz := Real.rpow_le_rpow_of_exponent_le hL (show -Em ≤ -Ep by linarith)
  linarith only [hA, hr, hD, hz]

set_option maxHeartbeats 2400000 in
theorem k_raw_bound {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hg0 : 0 < g) (hg : g ≤ kg k θ2) : KRawBound k θ2 g := by
  have hk1 : 1 ≤ k := by omega
  have hMk_lo : 400 * (k : ℝ) + 201 ≤ kMk k θ2 g := by
    have h1 : 400 * (k : ℝ) + 20 * kEPure k θ2 g + 300 ≤ kMk k θ2 g := le_max_right _ _
    have hE := kEPure_gt_three hk hθ0 hg0 hg
    linarith
  have hι0 := kIota_pos hk hθ0 hg0 hg
  have hι1 := (kIota_lt_one hθ0 hg0).le
  obtain ⟨C, hC, hpure⟩ := k_pure_contraction hk1 hMk_lo hι0 hι1
  refine ⟨3 + 2 * 4 ^ k * C, by positivity, ?_⟩
  filter_upwards [hpure, k_raw_rows_budget hk hθ0 hg0 hg, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hgm hrows hL hlog
  intro P D
  let m := P.k * (2 * P.R)
  obtain ⟨_, _, hη⟩ := isBump_bump0
  obtain ⟨_, _, _, he, hψ⟩ := isCutoff_cutoff0
  have hη' : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1 := D.window ▸ hη
  have hψ' : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1 := D.cutoff ▸ hψ
  have he' : ∀ t, P.ψ (-t) = P.ψ t := D.cutoff ▸ he
  have hbound := hgm P m D.hFour D.yCap D.scales.dOne (lt_of_lt_of_le zero_lt_one D.scales.sRange.1)
    D.marks D.markRange D.separation D.yLower D.firstLower D.memory D.jHigh D.jLow hη' hψ' he' D.primeMass
  have h40 : 40 ≤ P.firstScale := by
    have hMk40 : (40 : ℝ) ≤ kMk k θ2 g := by linarith [hMk_lo, (by positivity : (0 : ℝ) ≤ k)]
    nlinarith [D.firstLower, hlog]
  have hnon : P.Jp.Nonempty := D.markRange ▸ ⟨0, mem_range.mpr (by omega)⟩
  have hb := raw_off_bound P m (sharpSource P) (fun _ _ h => h) D.hFour D.scales hnon hη' hψ' he'
    D.yCap h40 D.primeMass (fun z hz => (hbound z hz).1)
  obtain ⟨hA, hM, hU⟩ := hrows P D
  apply P.weighted_bound_mono _ hb
  refine k_raw_schur_absorb (k := k) hL (by unfold kEMaj; linarith) hA ?_ hU ?_
  · simpa only [mixedRowBound, mixedSaving, neg_div] using hM
  · rw [D.markRange, card_range]
    change 4 ^ k * (C * L ^ (-((k : ℝ) * kIota θ2 g / 2))) ≤ 4 ^ k * C * L ^ (-(kEPure k θ2 g))
    unfold kEPure
    exact le_of_eq (by ring)

set_option maxHeartbeats 2400000 in
theorem k_off_major {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hg0 : 0 < g) (hg : g ≤ kg k θ2) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
      KModelData k θ2 g L P →
      weightedBound P.weight (restrictKernel (sharpSource P)
        (P.offMatrix (majorKernel P.ψ P.level P.Y) (P.k * (2 * P.R))))
        (L ^ (-(kEMaj k θ2 g)) / 3) := by
  filter_upwards [eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k),
    eventually_ge_atTop (6 : ℝ)] with L hC hL
  intro P D
  let m := P.k * (2 * P.R)
  let c := kCMaj k θ2 g
  let E := kEMaj k θ2 g
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hEp : 3 < kEPure k θ2 g := kEPure_gt_three hk hθ0 hg0 hg
  have hMk_maj : 5 * (2 * E + 2 * c + 5) + 10 ≤ kMk k θ2 g := le_max_left _ _
  have hA0pos : 0 ≤ kA0 k θ2 g := by unfold kA0; linarith
  have hc0 : 0 ≤ c := by unfold c kCMaj; positivity
  have hE0 : 0 ≤ E := by unfold E kEMaj; linarith
  have hP : 1 ≤ P.level := by
    change 1 ≤ (LL P.H) ^ P.A
    rw [← D.logEq, D.arc]; exact Real.one_le_rpow hL1 hA0pos
  have he : 2 * Real.exp (-P.firstScale) ≤ L ^ (-2 * E - 2 * c - 5) := by
    calc _ ≤ L * L ^ (-kMk k θ2 g) := by
           apply mul_le_mul (by linarith) _ (Real.exp_pos _).le hLp.le
           rw [Real.rpow_def_of_pos hLp]
           exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
         _ = L ^ (1 + (-kMk k θ2 g)) := by rw [Real.rpow_add hLp, Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hy : L ^ (5 * (2 * E + 2 * c + 5)) ≤ (P.Y : ℝ) := by
    calc _ ≤ L ^ (kMk k θ2 g - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
         _ ≤ _ := by
           have h := calc 4 * L ^ (kMk k θ2 g - 1) ≤ L * L ^ (kMk k θ2 g - 1) := by gcongr; linarith
                          _ = L ^ (kMk k θ2 g) := by
                            conv_lhs => lhs; rw [← Real.rpow_one L]
                            rw [← Real.rpow_add hLp]; congr 1; ring
           linarith only [h, D.yLower]
  have hs := P.numeric_major E c D.hFour (by rw [← D.logEq]; linarith)
    (by rw [D.arc, D.marks]; rfl) (by rw [← D.logEq, D.marks]; exact hC) m
    (D.logEq ▸ D.memory) (D.logEq ▸ he) (D.logEq ▸ hy)
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQ : 0 ≤ Q := by have hh : 0 ≤ P.level := zero_le_one.trans hP; dsimp [Q]; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold KcThm26.CM.MomentParams.majorSaving; positivity
  obtain ⟨_, _, hη⟩ := isBump_bump0
  obtain ⟨_, _, _, heven, hψ⟩ := isCutoff_cutoff0
  have heven' : ∀ t, P.ψ (-t) = P.ψ t := D.cutoff ▸ heven
  have hη' : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1 := D.window ▸ hη
  have hψ' : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1 := D.cutoff ▸ hψ
  have hmaj := P.off_schur (major_symmetry heven' P.level P.Y) m D.hFour (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      apply le_trans _ hall
      apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf; exact (hf trivial).elim)
  rw [← D.logEq] at hs
  exact restrict_weightedBound _ _ P.weight_nonneg _ (by positivity) (P.weighted_bound_mono _ hmaj
    (schur_absorb hL (mul_nonneg hQ hMs) hQ hs.1 hs.2))

set_option maxHeartbeats 2400000 in
theorem k_kernel_of_raw {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) (hg0 : 0 < g) (hg : g ≤ kg k θ2)
    (hraw : KRawBound k θ2 g) : KKernelBound k θ2 g := by
  obtain ⟨C, hC, hr⟩ := hraw
  obtain ⟨_, _, hη⟩ := isBump_bump0
  obtain ⟨hψ, _, hψ0, _, _⟩ := isCutoff_cutoff0
  have hEp : 3 < kEPure k θ2 g := kEPure_gt_three hk hθ0 hg0 hg
  have hA0 : 0 < kA0 k θ2 g := by unfold kA0; linarith
  have hMk_lo : 400 * (k : ℝ) + 20 * kEPure k θ2 g + 300 ≤ kMk k θ2 g := le_max_right _ _
  have hMk1 : 10 * kA0 k θ2 g + 2 ≤ kMk k θ2 g := by unfold kA0; linarith [hMk_lo, (by positivity : (0 : ℝ) ≤ k)]
  have hMk2 : kA0 k θ2 g + 3 ≤ kMk k θ2 g := by unfold kA0; linarith [hMk_lo, (by positivity : (0 : ℝ) ≤ k)]
  obtain ⟨U, hU, hu⟩ := sharp_unlinked_k k hA0 hθ0 hMk1 hMk2 bump0 cutoff0 hη hψ hψ0
  have hθhalf : θ2 < 1 / 2 := theta_lt_half hk hθ
  filter_upwards [hr, k_off_major hk hθ0 hg0 hg, eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hg0).eventually_ge_atTop (U + C + 1)] with L hraw hmajor hL hlarge
  intro P D
  let m := P.k * (2 * P.R)
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hdiag := hu P D.window D.cutoff D.marks D.arc D.hFour D.scales D.primeMass
    (D.logEq ▸ hL) (D.logEq ▸ D.yLower) (D.logEq ▸ D.logY) m
  rw [← D.logEq] at hdiag
  have hs := bound_sum (bound_sum hdiag (hraw P D)) (bound_neg (hmajor P D))
  have hmat : restrictKernel (sharpSource P) (P.matrix m) = fun x y =>
      restrictKernel (sharpSource P) (P.diagMatrix m) x y +
      restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
        -restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y := by
    funext x y
    by_cases h : sharpSource P x ∧ sharpSource P y
    · simp only [restrictKernel, ite_eq_left h]
      by_cases hxy : x.2 = y.2
      · simp [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix, hxy]
      · simpa only [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix,
          ite_eq_right hxy, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
    · simp [restrictKernel, h]
  change weightedBound _ (restrictKernel _ (P.matrix m)) _
  rw [hmat]
  apply P.weighted_bound_mono _ hs
  have h1' := Real.rpow_le_rpow_of_exponent_le h1 (show -(kA0 k θ2 g - θ2) ≤ -(kEPure k θ2 g) by unfold kA0; linarith)
  have h2' := Real.rpow_le_rpow_of_exponent_le h1 (show -(kEMaj k θ2 g) ≤ -(kEPure k θ2 g) by unfold kEMaj; linarith)
  calc U * L ^ (-(kA0 k θ2 g - θ2)) + C * L ^ (-(kEPure k θ2 g)) + L ^ (-(kEMaj k θ2 g)) / 3 ≤
      (U + C + 1) * L ^ (-(kEPure k θ2 g)) := by
        have hz := Real.rpow_nonneg hp.le (-(kEMaj k θ2 g))
        linarith only [mul_le_mul_of_nonneg_left h1' hU.le, h2', hz]
       _ ≤ L ^ g * L ^ (-(kEPure k θ2 g)) := mul_le_mul_of_nonneg_right hlarge (by positivity)
       _ = L ^ (g + -(kEPure k θ2 g)) := (Real.rpow_add hp _ _).symm
       _ = L ^ (-(kEKer k θ2 g)) := by congr 1; unfold kEKer; ring

set_option maxHeartbeats 3500000 in
private theorem weak_from_sharp_k (P : KcThm26.CM.MomentParams) (hY : 1 ≤ P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ)) :
    ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ) := by
  intro b hb l hl
  have hy : 1 ≤ (P.Y : ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7 : ℝ) / 10) ≤ -(51 / 100 : ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

set_option maxHeartbeats 3500000 in
theorem kMoment_of_kernel {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) (hg0 : 0 < g) (hg : g ≤ kg k θ2)
    (hb : KKernelBound k θ2 g) :
    SharpMomentAt θ2 (kZeta g) (kIota θ2 g) (kRho θ2 g) (kE0 k θ2 g) (kA0 k θ2 g) (kB0 k θ2 g)
      k bump0 cutoff0 := by
  let ϱ := kRho θ2 g
  let ι := kIota θ2 g
  let B0 := kB0 k θ2 g
  let Mk := kMk k θ2 g
  have hg_le : g ≤ 1 / 100 := hg.trans (kg_le_cent k θ2)
  have hθhalf := theta_lt_half hk hθ
  have hϱ0 : 0 < ϱ := by unfold ϱ kRho; linarith
  have h1mϱ : 0 < 1 - ϱ := by unfold ϱ kRho; linarith
  have h1mθ : 0 < 1 - θ2 := by linarith
  have hk1 : 1 ≤ k := by omega
  have hEp : 3 < kEPure k θ2 g := kEPure_gt_three hk hθ0 hg0 hg
  have hMk_lo : 400 * (k : ℝ) + 20 * kEPure k θ2 g + 300 ≤ Mk := le_max_right _ _
  have hMkB : Mk + 10 ≤ B0 := le_max_right _ _
  have hB2 : (2 : ℝ) ≤ B0 := by linarith [hMk_lo, hMkB, (by positivity : (0 : ℝ) ≤ k)]
  have hB0 : 0 < B0 := by linarith
  intro δ _hδ _hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 2 * (k : ℝ) ≤ x ^ (1 - ϱ) ∧ 8 ≤ x ^ (1 - θ2) :=
    (Filter.eventually_ge_atTop _).and (((tendsto_rpow_atTop h1mϱ).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop h1mθ).eventually_ge_atTop _))
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually (hevx.and hb))
  refine ⟨1, one_pos, max Ne 4, le_max_right .., ?_⟩
  intro N hN lam hF
  have hN4 : 4 ≤ N := (le_max_right ..).trans hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨⟨hL20, hLϱ, hLθ⟩, hkernel⟩ := hNe N ((le_max_left ..).trans hN)
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 hθhalf hL20
  intro L J R P V_i V isProdCard M1 M2 Y D hM1 hM2 hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t0 ht0 r hr
    A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlam1 := MinRed.lam_one_pos hF hB0 hN3
  have hle1 := MinRed.lam_one_le hF hB0 hN3
  have h7 := MinRed.lam_seven_le hF hB0 hN3
  have hmono := MinRed.lam_mono hF hB0 hN3
  have hlamk' : lam k ≤ L ^ θ2 := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg_sc : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := Vj_eq hg_sc ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : KcThm26.CM.MomentParams :=
    ⟨lam, J, R, kA0 k θ2 g, k, bump0, cutoff0, N, range k, M1, M2, Y, D, s, t0, r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold KcThm26.CM.MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg_sc.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B0 * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B0 - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B0 ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      change B0 * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B0 = L ^ (B0 - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ L ^ (B0 - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ2) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ2) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ2) * L ^ θ2 = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ2 ≤ L := by
    calc 8 * L ^ θ2 ≤ L ^ (1 - θ2) * L ^ θ2 := by gcongr
      _ = L := hθsplit
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ2) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M1 M2 Y D s t0 r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht0, hr⟩
  have hYlarge : L ^ Mk ≤ 4 * (Y : ℝ) := by
    have hy := (Real.rpow_le_rpow_of_exponent_le hL1 (show Mk ≤ B0 - 2 by linarith)).trans hYlow
    linarith
  have hfirst : Mk * Real.log L ≤ PP.firstScale :=
    (mul_le_mul_of_nonneg_right (show Mk ≤ B0 by linarith) (Real.log_nonneg hL1)).trans hfsB
  have hsep (j : ℕ) (hj : j < k - 1) : 7 * PP.logScale j ≤ PP.logScale (j + 1) := by
    change 7 * sc lam j ≤ sc lam (j + 1)
    rw [hg_sc.1 j (by omega), hg_sc.1 (j + 1) (by omega)]
    exact hF.2.2 _ (by omega) (by omega)
  have hpower : L ^ ϱ / 2 ≤ (R : ℝ) := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hfr := Nat.lt_floor_add_one (ϱ * Real.log L / Real.log 2)
    have hreal : L ^ ϱ = (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) := by
      rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [hreal]
    calc _ ≤ (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℝ) + 1) :=
           Real.rpow_le_rpow_of_exponent_le (by norm_num) hfr.le
         _ = (R : ℝ) * 2 := by
           rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]; norm_cast
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ2 := by
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0 < (Y : ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hdata : KModelData k θ2 g L PP := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hN4, hsc, hv, hYH, hYlarge, hlogY,
    hfirst, hsep, hJ1, Nat.floor_le (Real.rpow_nonneg hLpos.le _), hm, hR, hpower⟩
  have hbound := hkernel PP hdata
  have hAY : A_Y = PP.active := AY_eq hg_sc hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg_sc).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, KcThm26.CM.MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, KcThm26.CM.MomentParams.productsOn]
    exact and_congr_right (fun _ => prodOn_iff hg_sc U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ ∧
      (∀ b ∈ PP.divisors cc, ∀ l ∈ Icc 1 ⌊(PP.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
       (PP.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * ρ)) := by
    intro cc ρ
    simp only [goodState, KcThm26.CM.MomentParams.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp_k PP hY1 cc ρ h.1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩)
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg_sc.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := VV_map hg_sc _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [KcThm26.CM.MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, KcThm26.CM.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg_sc (J + 1) cc)
  have hstates : relStates = sharpStates PP := by
    ext u
    simp only [relStates, sharpStates, KcThm26.CM.MomentParams.states, Finset.mem_filter,
      Finset.mem_product]
    rw [hcset u.2, hgood]
    exact and_assoc.symm
  have hmoment : M_R = sharpMoment PP (2 * R) := by
    unfold M_R sharpMoment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, KcThm26.CM.MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [KcThm26.CM.MomentParams.edge, hVV]
    rfl
  have hRn : 0 < R := by dsimp [R]; positivity
  have hV : 0 < VV PP.lam PP.H PP.Jp := prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv _ hj)
  have hκenergy := PP.boundary_energy hN4 (by change (range k).card = k; simp) hV
  rw [one_mul, hmoment, sharp_moment_pairing PP hN4 (by change (range k).card = k; simp) (2 * R) (by omega)]
  have hg_iter := ChowlaRMC.pairing_iterate_bound PP.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-(kEKer k θ2 g))) hbound PP.boundary (2 * R)
  apply (hg_iter.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  have hker_le : kE0 k θ2 g ≤ kEKer k θ2 g := by unfold kE0 kEKer; linarith
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) R, hker_le]

theorem k_moment {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) (hg0 : 0 < g) (hg : g ≤ kg k θ2) :
    SharpMomentAt θ2 (kZeta g) (kIota θ2 g) (kRho θ2 g) (kE0 k θ2 g) (kA0 k θ2 g) (kB0 k θ2 g)
      k bump0 cutoff0 :=
  kMoment_of_kernel hk hθ0 hθ hg0 hg (k_kernel_of_raw hk hθ0 hθ hg0 hg (k_raw_bound hk hθ0 hg0 hg))

private theorem eventually_rough_cutoff_k {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N : ℝ)) ^ ζ) ≤ (N : ℝ) ^ δ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp hl
  filter_upwards [hp.eventually_ge_atTop δ⁻¹, hl.eventually_gt_atTop 0, eventually_ge_atTop 2] with N h hx hN
  let L := Real.log (N : ℝ)
  change 0 < L at hx
  change δ⁻¹ ≤ L ^ (1 - ζ) at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : L ^ (1 - ζ) * L ^ ζ = L := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hc := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le ζ)
  rw [he, ← div_eq_inv_mul] at hc
  rw [Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hδ).mp hc)

/-- Total dyadic quadratic form bound for arbitrary k ≥ 7, 0 < θ2 < (k - 6)/(2*k + 4), and 0 < g ≤ kg k θ2. -/
theorem k_blocks {k : ℕ} (hk : 7 ≤ k) {θ2 g : ℝ} (hθ0 : 0 < θ2)
    (hθ : θ2 < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4)) (hg0 : 0 < g) (hg : g ≤ kg k θ2)
    {δ ηc : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hηc : 0 < ηc) (hηc2 : ηc ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lam : ℕ → ℝ, Family N k lam (kB0 k θ2 g) θ2 →
    ∀ M B a b u v : ℕ, Ranges N δ ηc M B a b u v →
    ∀ α β : ℕ → ℂ, Coeffs N (kC g) (kZeta g) a b u v α β →
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
      Real.exp ((Real.log (N : ℝ)) ^ (kZeta g)) < p) →
    CondM N (kA0 k θ2 g) (kTwist k θ2 g) M α → HypP N (kA0 k θ2 g) (kTwist k θ2 g) (lam 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
      QY N k lam bump0 (Ioc a b) (Ioc u v) α β Y ≤
        K * ((M : ℝ) * B) * Y * (Real.log (N : ℝ)) ^ (-(kE k θ2 g)) := by
  have hg_le : g ≤ 1 / 100 := hg.trans (kg_le_cent k θ2)
  have hθhalf := theta_lt_half hk hθ
  have hEp := kEPure_gt_three hk hθ0 hg0 hg
  have hι0 := kIota_pos hk hθ0 hg0 hg
  have hι1 := kIota_lt_one hθ0 hg0
  have hθζ : θ2 < kZeta g := by unfold kZeta; linarith
  have hζ1 : kZeta g < 1 := by unfold kZeta; linarith
  have hθιϱ : θ2 + kIota θ2 g < kRho θ2 g := by unfold kIota kRho; linarith
  have hϱ : kRho θ2 g < 1 - θ2 := by unfold kRho; linarith
  have hC : 0 < kC g := hg0
  have hE0 : 0 < kE0 k θ2 g := by unfold kE0; linarith
  have hE : 0 < kE k θ2 g := by unfold kE kE0 kZeta kC; linarith
  have hF : kE0 k θ2 g = kE k θ2 g + 4 * kC g - 2 * kZeta g := by unfold kE; ring
  have hA0 : 0 < kA0 k θ2 g := by unfold kA0; linarith
  have hk1 : 1 ≤ k := by omega
  have hMk_lo : 400 * (k : ℝ) + 20 * kEPure k θ2 g + 300 ≤ kMk k θ2 g := le_max_right _ _
  have hB2 : 2 ≤ kB0 k θ2 g := by
    have h1 : kMk k θ2 g + 10 ≤ kB0 k θ2 g := le_max_right _ _
    linarith [hMk_lo, h1, (by positivity : (0 : ℝ) ≤ k)]
  have hBtwist : kTwist k θ2 g + 2 ≤ kB0 k θ2 g :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hBb : 50 * (2 * (k : ℝ) * kIota θ2 g + (kE k θ2 g + 2) + 4 * kC g + 3 * kA0 k θ2 g + 3) ≤ kB0 k θ2 g :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hBaux : 2 * (4 * kC g + 3 * kA0 k θ2 g + kE k θ2 g) + kIota θ2 g + 10 ≤ kB0 k θ2 g := by
    have hki : 0 ≤ (k : ℝ) * kIota θ2 g := by positivity
    linarith
  have hmi := MinRed.sharp_minor_of_moment (θ₂ := θ2) (ζ := kZeta g) (ι := kIota θ2 g)
    (ϱ := kRho θ2 g) (C := kC g) (E := kE k θ2 g) (E₀ := kE0 k θ2 g) (A₀ := kA0 k θ2 g)
    (k := k) (B₀ := kB0 k θ2 g) hθ0 hθhalf hθζ hζ1 hι0 hθιϱ hϱ hC hE hE0 hF hA0 hk1 hB2 hBb hBaux
    isBump_bump0 isCutoff_cutoff0 (k_moment hk hθ0 hθ hg0 hg)
  obtain ⟨Kmi, hKmi, Nmi, hmin⟩ := hmi δ ηc hδ hδ2 hηc hηc2
  obtain ⟨Kma, hKma, Nma, hmaj⟩ := explicitMajor θ2 (kZeta g) hθ0 hθhalf hθζ hζ1
    (kC g) (kE k θ2 g) (kA0 k θ2 g) hC hE hA0 bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
    k hk1 (kB0 k θ2 g) hB2 hBtwist δ ηc hδ hδ2 hηc hηc2
  refine ⟨Kmi + Kma, add_pos hKmi hKma, ?_⟩
  filter_upwards [eventually_ge_atTop Nmi, eventually_ge_atTop Nma, eventually_ge_atTop 1,
    eventually_rough_cutoff_k hζ1 hδ] with N hNmi hNma hN hz
  have : NeZero N := ⟨by omega⟩
  intro lam hFam M B a b u v hRanges α β hCo hrough hCM hP Y hY hAY
  have hm := hmin N hNmi hz lam hFam M B a b u v hRanges α β hCo hrough Y hY hAY
  have ha := hmaj N hNma lam hFam M B a b u v hRanges α β hCo hCM hP Y hY hAY
  let Q := QY N k lam bump0 (Ioc a b) (Ioc u v) α β Y
  let T := QmajY N k lam bump0 cutoff0 (kA0 k θ2 g) (Ioc a b) (Ioc u v) α β Y
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have h := (norm_add_le ((Q : ℂ) - T) T).trans (add_le_add hm ha)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hQ] at h
  exact h.trans_eq (by ring)

end
end KcOmegaHalfJ50.KBlocks
