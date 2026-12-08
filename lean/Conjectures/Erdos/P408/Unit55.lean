import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Conjectures.Erdos.P408.Unit53
import Conjectures.Erdos.P408.Unit54
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Ghost
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
theorem normLe_ghostChoiceOp {N j: ℕ} {a: ChainState x d Y d₀ u v r B → GhostChoice x d → ℂ}
    (ha : ∀ s c, ‖a s c‖ ≤ ‖chainGhostCoef q x d Y d₀ u v r B N j s c‖)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hsurv : 0 ≤ (1 - dampDefect q N j) / pendingWeight q ^ 2) {v₀ R C : ℝ} (hv₀ : 0 < v₀)
    (hdel : (1 - dampDefect q N j) / pendingWeight q ^ 2 +
      |-dampDefect q N j / pendingWeight q| / v₀ ≤ 1)
    (hcre : ∀ xp : Particle x d, (1 - dampDefect q N j) / pendingWeight q ^ 2 +
      |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| / v₀ ≤ 1)
    (hR : ∀ z : ℤ × ℤ, Real.exp (v₀ * ∑ xp with HitsAt x d z xp,
      |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
        primeWeight q x d N xp.1.1) ≤ R)
    (hC : ∀ z : ℤ × ℤ, Real.exp (v₀ * |-dampDefect q N j / pendingWeight q| *
      ∑ xp with HitsAt x d z xp, primeWeight q x d N xp.1.1) ≤ C) :
    NormLe (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (choiceOp (multBox B ×ˢ multBox B) a (chainGhostOut x d Y d₀ u v r B))
      (Real.sqrt (R * C)) := by
  classical
  have hν' : ∀ xp : Particle x d, 0 ≤ primeWeight q x d N xp.1.1 := fun xp => hν _
  refine normLe_choiceOp (h := fun s => v₀ ^ memSize s.2.2.1)
    (h' := fun s => v₀ ^ memSize s.2.2.1) ((Real.exp_pos _).le.trans (hR 0))
    ((Real.exp_pos _).le.trans (hC 0))
    (fun s => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg hν' _))
    (fun s => pow_pos hv₀ _) (fun s => ?_) (fun T => ?_)
  ·
    calc ∑ c ∈ multBox B ×ˢ multBox B,
          ‖a s c‖ * v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B s c).2.2.1
        ≤ ∑ c ∈ multBox B ×ˢ multBox B,
          ‖chainGhostCoef q x d Y d₀ u v r B N j s c‖ *
            v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B s c).2.2.1 :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (ha s c) (pow_nonneg hv₀.le _)
      _ ≤ Real.exp (v₀ * ∑ xp with HitsAt x d s.1.1 xp,
            |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
              primeWeight q x d N xp.1.1) * v₀ ^ memSize s.2.2.1 :=
          ghost_row hν' hsurv hv₀ hdel s.2.2
      _ ≤ R * v₀ ^ memSize s.2.2.1 := mul_le_mul_of_nonneg_right (hR _) (pow_nonneg hv₀.le _)
  ·
    have hpos : ∀ (z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r))
        (y : ↥(lists x d (padCount x)) × MemState (Particle x d) B) (c : GhostChoice x d),
        chainGhostOut x d Y d₀ u v r B (z, y) c = T → z = T.1 :=
      fun z y c h => congrArg Prod.fst h
    have hlist : ∀ (l : ↥(lists x d (padCount x))) (S : MemState (Particle x d) B)
        (c : GhostChoice x d), chainGhostOut x d Y d₀ u v r B (T.1, l, S) c = T → l = T.2.1 :=
      fun l S c h => congrArg (fun t => t.2.1) h
    have hmem : ∀ (S : MemState (Particle x d) B) (c : GhostChoice x d),
        chainGhostOut x d Y d₀ u v r B (T.1, T.2.1, S) c = T ↔
          ghostOut (HitsAt x d T.1.1) B S c = T.2.2 := by
      intro S c
      refine ⟨fun h => congrArg (fun t => t.2.2) h, fun h => ?_⟩
      change (T.1, T.2.1, ghostOut (HitsAt x d T.1.1) B S c) = T
      rw [h]
    set P := ∏ i, ∏ h, primeWeight q x d N (T.2.1.1 i h) with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => prod_nonneg fun h _ => hν _
    calc ∑ s, ∑ c ∈ multBox B ×ˢ multBox B with chainGhostOut x d Y d₀ u v r B s c = T,
          chainMeasure q x d Y d₀ u v r B N s * ‖a s c‖ * v₀ ^ memSize s.2.2.1
        ≤ ∑ s, ∑ c ∈ multBox B ×ˢ multBox B with chainGhostOut x d Y d₀ u v r B s c = T,
          chainMeasure q x d Y d₀ u v r B N s * ‖chainGhostCoef q x d Y d₀ u v r B N j s c‖ *
            v₀ ^ memSize s.2.2.1 := by
          refine sum_le_sum fun s _ => sum_le_sum fun c _ => ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha s c) ?_)
            (pow_nonneg hv₀.le _)
          exact mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
            (memWeight_nonneg hν' _)
      _ = P * ∑ S : MemState (Particle x d) B,
          ∑ c ∈ multBox B ×ˢ multBox B with ghostOut (HitsAt x d T.1.1) B S c = T.2.2,
            memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) S.1 *
              ‖ghostCoef (HitsAt x d T.1.1)
                (fun xp : Particle x d => primeWeight q x d N xp.1.1)
                (-dampDefect q N j / pendingWeight q)
                ((1 - dampDefect q N j) / pendingWeight q ^ 2)
                (fun xp : Particle x d => -dampDefect q N j * primeMass x d xp.1.1 /
                  pendingWeight q) B S c‖ * v₀ ^ memSize S.1 := by
          rw [Fintype.sum_prod_type, sum_eq_single T.1, Fintype.sum_prod_type,
            sum_eq_single T.2.1, mul_sum]
          · refine sum_congr rfl fun S _ => ?_
            rw [filter_congr fun c _ => hmem S c, mul_sum]
            refine sum_congr rfl fun c _ => ?_
            simp only [chainMeasure, chainGhostCoef, hP]
            ring
          · intro l _ hl
            refine sum_eq_zero fun S _ => sum_eq_zero fun c hc => ?_
            exact absurd (hlist l S c (mem_filter.1 hc).2) hl
          · intro h
            exact absurd (mem_univ _) h
          · intro z _ hz
            refine sum_eq_zero fun y _ => sum_eq_zero fun c hc => ?_
            exact absurd (hpos z y c (mem_filter.1 hc).2) hz
          · intro h
            exact absurd (mem_univ _) h
      _ ≤ P * (Real.exp (v₀ * |-dampDefect q N j / pendingWeight q| *
            ∑ xp with HitsAt x d T.1.1 xp, primeWeight q x d N xp.1.1) *
          (memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) T.2.2.1 *
            v₀ ^ memSize T.2.2.1)) :=
          mul_le_mul_of_nonneg_left (ghost_col hν' hsurv hv₀ hcre T.2.2) hP0
      _ ≤ P * (C * (memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) T.2.2.1 *
            v₀ ^ memSize T.2.2.1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _)
            (mul_nonneg (memWeight_nonneg hν' _) (pow_nonneg hv₀.le _))) hP0
      _ = C * (chainMeasure q x d Y d₀ u v r B N T * v₀ ^ memSize T.2.2.1) := by
          simp only [chainMeasure, hP]
          ring
private theorem dampDefect_mem_Icc {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem half_le_baseline {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {N p: ℕ}
    (hp : 2 * N + 1 ≤ p) : 1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (dampDefect_mem_Icc hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
private theorem eventually_two_mul_add_one_le {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
private theorem harmonicMass_nonneg (S: Finset ℕ): 0 ≤ harmonicMass S :=
  sum_nonneg fun p _ => by positivity
private theorem fst_mem_bandPrimes (xp: Particle x d): xp.1.1 ∈ bandPrimes x d := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 xp.2
  obtain ⟨ℓ, -, hℓ⟩ := mem_image.1 hxp
  rw [← hℓ]
  exact hp
private theorem primeMass_nonneg (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact harmonicMass_nonneg _
    · exact le_rfl
private theorem half_le_primeMass (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {p: ℕ}
    (hp : p ∈ bandPrimes x d) : 1 / 2 ≤ primeMass x d p := by
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  calc 1 / 2 ≤ harmonicMass (band x (d.a i)) := hV i
    _ = if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0 := (ite_eq_left hpi).symm
    _ ≤ primeMass x d p :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by split_ifs; exact harmonicMass_nonneg _; exact le_rfl)
          (mem_univ i)
private theorem primeMass_le (hV: ∀ i, harmonicMass (band x (d.a i)) ≤ 1) (p: ℕ) :
    primeMass x d p ≤ K :=
  calc primeMass x d p ≤ ∑ _i : Fin K, (1 : ℝ) :=
        sum_le_sum fun i _ => by
          split_ifs
          · exact hV i
          · norm_num
    _ = K := by simp
private theorem primeWeight_nonneg {N: ℕ} (hb: ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p)
    (p : ℕ) : 0 ≤ primeWeight q x d N p := by
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg (primeMass_nonneg p) (by positivity))
      (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    rw [h0]
    simp
private theorem primeWeight_le {N: ℕ} (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {p : ℕ} (hp : p ∈ bandPrimes x d) :
    primeWeight q x d N p ≤ 4 * (1 / p) ∧
      primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p) := by
  have hV₁ := half_le_primeMass hV hp
  have hb₁ := hb p hp
  have hp0 : (0 : ℝ) < p := by
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    exact_mod_cast (TypeII.band_prime hpi).pos
  unfold primeWeight
  constructor
  · calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)
        ≤ 1 / (1 / 2 * p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (mul_le_mul hV₁ (by linarith) hp0.le (by linarith)) hb₁ (by norm_num)
              (mul_nonneg (by linarith) (by linarith)))
      _ = 4 * (1 / p) := by field_simp; norm_num
  · have hV0 : primeMass x d p ≠ 0 := by linarith
    have hb0 : baseline q N p ≠ 0 := by linarith
    calc primeMass x d p * (1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p))
        = 1 / (((p : ℝ) + 1) * baseline q N p) := by field_simp
      _ ≤ 1 / (p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (by linarith) hb₁ (by norm_num) (by linarith))
      _ = 2 * (1 / p) := by field_simp
private theorem sum_hits_le_sum_bandPrimes (z: ℤ × ℤ) {f: ℕ → ℝ} (hf: ∀ p, 0 ≤ f p) :
    ∑ xp with HitsAt x d z xp, f xp.1.1 ≤ ∑ p ∈ bandPrimes x d, f p := by
  rw [← sum_image (f := f) (g := fun xp : Particle x d => xp.1.1)]
  · exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun xp _ => fst_mem_bandPrimes xp) fun p _ _ => hf p
  · intro xp hxp yp hyp h
    have hxp' : lineOf xp.1.1 z = xp.1.2 := (mem_filter.1 (mem_coe.1 hxp)).2
    have hyp' : lineOf yp.1.1 z = yp.1.2 := (mem_filter.1 (mem_coe.1 hyp)).2
    refine Subtype.ext (Prod.ext h ?_)
    rw [← hxp', ← hyp']
    exact congrArg (lineOf · z) h
private theorem sum_one_div_bandPrimes_le (hV: ∀ i, harmonicMass (band x (d.a i)) ≤ 1) :
    ∑ p ∈ bandPrimes x d, (1 : ℝ) / p ≤ K :=
  calc ∑ p ∈ bandPrimes x d, (1 : ℝ) / p
      ≤ ∑ p ∈ bandPrimes x d, ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
        calc (1 : ℝ) / p = if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              (ite_eq_left hpi).symm
          _ ≤ ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              single_le_sum (f := fun i => if p ∈ band x (d.a i) then (1 : ℝ) / p else 0)
                (fun j _ => by split_ifs <;> positivity) (mem_univ i)
    _ = ∑ i, ∑ p ∈ bandPrimes x d, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := sum_comm
    _ = ∑ i, harmonicMass (band x (d.a i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_mem, inter_eq_right.2
          (show band x (d.a i) ⊆ bandPrimes x d from fun p hp => mem_biUnion.2 ⟨i, mem_univ i, hp⟩)]
        rfl
    _ ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => hV i
    _ = K := by simp
private theorem pendingWeight_pow_four {q: ℝ} (hq: 0 < q) :
    pendingWeight q ^ 4 = Real.sqrt q := by
  unfold pendingWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]
  norm_num
theorem exists_ghostChoiceOp_normLe {q C CX alo ahi g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ (Y d₀ u v r : ℝ) (B j : ℕ) (a : ChainState x d Y d₀ u v r B → GhostChoice x d → ℂ),
        (∀ s c, ‖a s c‖ ≤ ‖chainGhostCoef q x d Y d₀ u v r B (2 * momentPower x) j s c‖) →
        NormLe (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (choiceOp (multBox B ×ˢ multBox B) a (chainGhostOut x d Y d₀ u v r B)) C₀ := by
  set ρ := pendingWeight q with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set w := 1 - ρ ^ 2 with hw
  have hw0 : 0 < w := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set v₀ := ((K : ℝ) + 1) / (ρ * w) with hv
  have hv₀ : 0 < v₀ := by positivity
  have hdiv : ∀ M : ℝ, 0 ≤ M → M ≤ K + 1 → M / ρ / v₀ ≤ w := by
    intro M hM0 hM
    rw [div_div, show ρ * v₀ = ((K : ℝ) + 1) / w by rw [hv]; field_simp, div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    calc M * w ≤ ((K : ℝ) + 1) * w := mul_le_mul_of_nonneg_right hM hw0.le
      _ = w * ((K : ℝ) + 1) := mul_comm _ _
  refine ⟨Real.sqrt (Real.exp (v₀ * (2 * K / ρ)) * Real.exp (v₀ * (1 / ρ) * (4 * K))), ?_⟩
  filter_upwards [eventually_harmonicMass_band halo.le, eventually_two_mul_add_one_le halo]
    with x hV hbig d hd Y d₀ u v r B j a ha
  set N := 2 * momentPower x with hN
  have hV₀ : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV _ (hd.window i).1).1
  have hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1 := fun i => (hV _ (hd.window i).1).2
  have hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p :=
    fun p hp => half_le_baseline hq hq₁ (hbig d hd p hp)
  have hν := primeWeight_nonneg hb
  obtain ⟨hη0, hη1⟩ := dampDefect_mem_Icc hq hq₁ N j
  have hsurv0 : 0 ≤ (1 - dampDefect q N j) / ρ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hsurv1 : (1 - dampDefect q N j) / ρ ^ 2 ≤ ρ ^ 2 := by
    have hqs : q ≤ Real.sqrt q := by
      have h₁ := Real.mul_self_sqrt hq.le
      have h₂ : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
      calc q = Real.sqrt q * Real.sqrt q := h₁.symm
        _ ≤ Real.sqrt q * 1 := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)
        _ = Real.sqrt q := mul_one _
    have hqj : 1 - dampDefect q N j ≤ ρ ^ 4 := by
      rw [hρ, pendingWeight_pow_four hq]
      unfold dampDefect
      split_ifs <;> linarith
    rw [div_le_iff₀ (by positivity)]
    calc 1 - dampDefect q N j ≤ ρ ^ 4 := hqj
      _ = ρ ^ 2 * ρ ^ 2 := by ring
  have hdel : |-dampDefect q N j / ρ| ≤ 1 / ρ := by
    rw [abs_div, abs_neg, abs_of_nonneg hη0, abs_of_pos hρ0]
    exact div_le_div_of_nonneg_right hη1 hρ0.le
  have hcre : ∀ p, |-dampDefect q N j * primeMass x d p / ρ| =
      dampDefect q N j / ρ * primeMass x d p := by
    intro p
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hη0, abs_of_nonneg (primeMass_nonneg p),
      abs_of_pos hρ0]
    ring
  have hη : dampDefect q N j / ρ ≤ 1 / ρ := div_le_div_of_nonneg_right hη1 hρ0.le
  have hη' : 0 ≤ dampDefect q N j / ρ := div_nonneg hη0 hρ0.le
  refine normLe_ghostChoiceOp ha hν hsurv0 hv₀ ?_ (fun xp => ?_) (fun z => ?_) (fun z => ?_)
  · calc (1 - dampDefect q N j) / ρ ^ 2 + |-dampDefect q N j / ρ| / v₀
        ≤ ρ ^ 2 + 1 / ρ / v₀ := add_le_add hsurv1 (div_le_div_of_nonneg_right hdel hv₀.le)
      _ ≤ ρ ^ 2 + w := add_le_add le_rfl (hdiv 1 zero_le_one (by linarith))
      _ = 1 := by rw [hw]; ring
  · have hcreK : |-dampDefect q N j * primeMass x d xp.1.1 / ρ| ≤ K / ρ := by
      rw [hcre]
      calc dampDefect q N j / ρ * primeMass x d xp.1.1 ≤ 1 / ρ * K :=
            mul_le_mul hη (primeMass_le hV₁ _) (primeMass_nonneg _) (by positivity)
        _ = K / ρ := by ring
    calc (1 - dampDefect q N j) / ρ ^ 2 + |-dampDefect q N j * primeMass x d xp.1.1 / ρ| / v₀
        ≤ ρ ^ 2 + K / ρ / v₀ := add_le_add hsurv1 (div_le_div_of_nonneg_right hcreK hv₀.le)
      _ ≤ ρ ^ 2 + w := add_le_add le_rfl (hdiv K hK0 (by linarith))
      _ = 1 := by rw [hw]; ring
  · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hv₀.le)
    calc ∑ xp with HitsAt x d z xp,
          |-dampDefect q N j * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1
        ≤ ∑ xp with HitsAt x d z xp, 2 / ρ * (1 / (xp.1.1 : ℝ)) := by
          refine sum_le_sum fun xp _ => ?_
          have h := (primeWeight_le hV₀ hb (fst_mem_bandPrimes xp)).2
          rw [hcre]
          calc dampDefect q N j / ρ * primeMass x d xp.1.1 * primeWeight q x d N xp.1.1
              = dampDefect q N j / ρ * (primeMass x d xp.1.1 * primeWeight q x d N xp.1.1) :=
                mul_assoc _ _ _
            _ ≤ 1 / ρ * (2 * (1 / (xp.1.1 : ℝ))) :=
                mul_le_mul hη h (mul_nonneg (primeMass_nonneg _) (hν _)) (by positivity)
            _ = 2 / ρ * (1 / (xp.1.1 : ℝ)) := by ring
      _ ≤ ∑ p ∈ bandPrimes x d, 2 / ρ * (1 / (p : ℝ)) :=
          sum_hits_le_sum_bandPrimes z (f := fun p => 2 / ρ * (1 / (p : ℝ))) fun p => by positivity
      _ = 2 / ρ * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
      _ ≤ 2 / ρ * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_le hV₁) (by positivity)
      _ = 2 * K / ρ := by ring
  · refine Real.exp_le_exp.2 (mul_le_mul (mul_le_mul_of_nonneg_left hdel hv₀.le) ?_
      (sum_nonneg fun xp _ => hν _) (by positivity))
    calc ∑ xp with HitsAt x d z xp, primeWeight q x d N xp.1.1
        ≤ ∑ xp with HitsAt x d z xp, 4 * (1 / (xp.1.1 : ℝ)) :=
          sum_le_sum fun xp _ => (primeWeight_le hV₀ hb (fst_mem_bandPrimes xp)).1
      _ ≤ ∑ p ∈ bandPrimes x d, 4 * (1 / (p : ℝ)) :=
          sum_hits_le_sum_bandPrimes z (f := fun p => 4 * (1 / (p : ℝ))) fun p => by positivity
      _ = 4 * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
      _ ≤ 4 * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_le hV₁) (by norm_num)
end Ghost
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
def presInd (π o: Option ℕ): ℝ := if π = none ∨ o = π then 1 else 0
def atomCost (c: ℝ) (ν: ℕ → ℝ) (π: Option ℕ): ℝ := π.elim 1 fun p => c * ν p
theorem presInd_nonneg (π o: Option ℕ): 0 ≤ presInd π o := by
  unfold presInd
  split_ifs <;> norm_num
theorem presInd_le_one (π o: Option ℕ): presInd π o ≤ 1 := by
  unfold presInd
  split_ifs <;> norm_num
theorem presInd_none (o: Option ℕ): presInd none o = 1 :=
  ite_eq_left (Or.inl rfl)
theorem presInd_some (p: ℕ) (o: Option ℕ) :
    presInd (some p) o = if o = some p then 1 else 0 := by
  unfold presInd
  simp
theorem atomCost_nonneg {c: ℝ} {ν: ℕ → ℝ} (hc: 0 ≤ c) (hν: ∀ p, 0 ≤ ν p) (π: Option ℕ) :
    0 ≤ atomCost c ν π := by
  cases π with
  | none => exact zero_le_one
  | some p => exact mul_nonneg hc (hν p)
theorem atomCost_mono {c c' : ℝ} {ν: ℕ → ℝ} (hcc: c ≤ c') (hν: ∀ p, 0 ≤ ν p)
    (π : Option ℕ) : atomCost c ν π ≤ atomCost c' ν π := by
  cases π with
  | none => exact le_rfl
  | some p => exact mul_le_mul_of_nonneg_right hcc (hν p)
section Rows
variable {x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
private theorem chainVisit_cons_succ {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N)
    (j : Fin (N + 1)) :
    chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) j.succ =
      chainVisit (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [chainVisit] at ih ⊢
    rw [Fin.induction_succ, Fin.induction_succ, ← Fin.succ_castSucc, ih]
    simp
private theorem chainEnd_cons {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N) :
    chainEnd (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) =
      chainEnd (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
  rw [chainEnd, ← Fin.succ_last, chainVisit_cons_succ]
  rfl
private theorem sum_histories_zero (F: History x d Y d₀ u v r 0 → ℝ) :
    ∑ h ∈ histories x d Y d₀ u v r B 0, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, F (fun _ => c, Fin.elim0) := by
  refine sum_nbij' (fun h => h.1 0) (fun c => (fun _ => c, Fin.elim0)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact hh.1 0
  · intro c hc
    simp only [histories, mem_product, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun _ => hc, fun i => i.elim0⟩
  · intro h _
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
  · intro c _
    rfl
  · intro h _
    congr 1
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
private theorem sum_histories_succ {N: ℕ} (F: History x d Y d₀ u v r (N + 1) → ℝ) :
    ∑ h ∈ histories x d Y d₀ u v r B (N + 1), F h =
      ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        ∑ h ∈ histories x d Y d₀ u v r B N, F (Fin.cons c h.1, Fin.cons e h.2) := by
  simp only [← sum_product']
  refine sum_nbij' (fun h => (h.1 0, h.2 0, Fin.tail h.1, Fin.tail h.2))
    (fun t => (Fin.cons t.1 t.2.2.1, Fin.cons t.2.1 t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨hh.1 0, hh.2 0, fun i => hh.1 _, fun i => hh.2 _⟩
  · intro t ht
    simp only [histories, mem_product, Fintype.mem_piFinset] at ht ⊢
    exact ⟨fun i => Fin.cases ht.1 ht.2.2.1 i, fun i => Fin.cases ht.2.1 ht.2.2.2 i⟩
  · intro h _
    simp
  · intro t _
    simp
  · intro h _
    simp
theorem sum_history_le_of_rows {h f: ChainState x d Y d₀ u v r B → ℝ} (hf: ∀ t, f t ≤ h t)
    (N : ℕ) :
    ∀ (G : Fin (N + 1) → ChainState x d Y d₀ u v r B → GhostChoice x d → ℝ)
      (E : Fin N → ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℝ)
      (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ),
      (∀ j t c, 0 ≤ G j t c) → (∀ j t e, 0 ≤ E j t e) → (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ b j) →
      (∀ j t, ∑ c ∈ multBox B ×ˢ multBox B,
        G j t c * h (chainGhostOut x d Y d₀ u v r B t c) ≤ a j * h t) →
      (∀ j t, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        E j t e * h (chainEdgeOut x d Y d₀ u v r B t e) ≤ b j * h t) →
      ∀ s : ChainState x d Y d₀ u v r B,
        ∑ hh ∈ histories x d Y d₀ u v r B N,
          (∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
            (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
              (hh.1 j.castSucc)) (hh.2 j)) *
            f (chainEnd s hh) ≤ (∏ j, a j) * (∏ j, b j) * h s := by
  induction N with
  | zero =>
    intro G E a b hG0 _ _ _ hG _ s
    rw [sum_histories_zero]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    calc ∑ c ∈ multBox B ×ˢ multBox B, G 0 s c * f (chainGhostOut x d Y d₀ u v r B s c)
        ≤ ∑ c ∈ multBox B ×ˢ multBox B, G 0 s c * h (chainGhostOut x d Y d₀ u v r B s c) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hf _) (hG0 _ _ _)
      _ ≤ a 0 * h s := hG 0 s
  | succ N ih =>
    intro G E a b hG0 hE0 ha hb hG hE s
    rw [sum_histories_succ]
    have h0 : ∀ hh : History x d Y d₀ u v r N, ∀ c e,
        chainVisit (N := N + 1) s (Fin.cons c hh.1, Fin.cons e hh.2) 0 = s := fun _ _ _ => rfl
    simp only [Fin.prod_univ_succ (n := N + 1), Fin.prod_univ_succ (n := N),
      ← Fin.succ_castSucc, Fin.castSucc_zero, chainVisit_cons_succ, chainEnd_cons, Fin.cons_succ,
      Fin.cons_zero, h0]
    set P := (∏ j : Fin (N + 1), a j.succ) * ∏ j : Fin N, b j.succ with hP
    have hP0 : 0 ≤ P :=
      mul_nonneg (prod_nonneg fun j _ => ha _) (prod_nonneg fun j _ => hb _)
    calc _
        = ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
          G 0 s c * E 0 (chainGhostOut x d Y d₀ u v r B s c) e *
            ∑ hh ∈ histories x d Y d₀ u v r B N,
              (∏ j : Fin (N + 1), G j.succ (chainVisit (chainEdgeOut x d Y d₀ u v r B
                  (chainGhostOut x d Y d₀ u v r B s c) e) hh j) (hh.1 j)) *
                (∏ j : Fin N, E j.succ (chainGhostOut x d Y d₀ u v r B (chainVisit
                  (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) hh
                    j.castSucc) (hh.1 j.castSucc)) (hh.2 j)) *
                f (chainEnd (chainEdgeOut x d Y d₀ u v r B
                  (chainGhostOut x d Y d₀ u v r B s c) e) hh) := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun hh _ => ?_
          simp only [Fin.prod_univ_succ (n := N)]
          ring
      _ ≤ ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
          G 0 s c * E 0 (chainGhostOut x d Y d₀ u v r B s c) e *
            (P * h (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e)) :=
          sum_le_sum fun c _ => sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left
              (ih (fun j => G j.succ) (fun j => E j.succ) (fun j => a j.succ)
                (fun j => b j.succ) (fun j => hG0 j.succ) (fun j => hE0 j.succ)
                (fun j => ha j.succ) (fun j => hb j.succ) (fun j => hG j.succ)
                (fun j => hE j.succ) _)
              (mul_nonneg (hG0 _ _ _) (hE0 _ _ _))
      _ = P * ∑ c ∈ multBox B ×ˢ multBox B, G 0 s c *
            ∑ e ∈ edgeChoices x d Y d₀ u v r, E 0 (chainGhostOut x d Y d₀ u v r B s c) e *
              h (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) := by
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ P * ∑ c ∈ multBox B ×ˢ multBox B, G 0 s c *
            (b 0 * h (chainGhostOut x d Y d₀ u v r B s c)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hE 0 _) (hG0 _ _ _)) hP0
      _ = P * b 0 * ∑ c ∈ multBox B ×ˢ multBox B,
            G 0 s c * h (chainGhostOut x d Y d₀ u v r B s c) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ ≤ P * b 0 * (a 0 * h s) := mul_le_mul_of_nonneg_left (hG 0 s) (mul_nonneg hP0 (hb 0))
      _ = _ := by
          rw [hP]
          simp only [Fin.prod_univ_succ (n := N)]
          ring
end Rows
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section EdgeAtoms
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem memSize_chainEdgeOut_le (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤ memSize s.2.2.1 + K := by
  classical
  unfold chainEdgeOut
  split_ifs with hv
  ·
    change memSize (edgeMem s c) ≤ _
    have hstored : ∑ xp : Particle x d, (c.2.1.filter fun i => edgeStored s c i = xp.1).card ≤
        K := by
      simp only [card_filter]
      rw [sum_comm]
      calc ∑ i ∈ c.2.1, ∑ xp : Particle x d, (if edgeStored s c i = xp.1 then 1 else 0)
          ≤ ∑ _i ∈ c.2.1, 1 := sum_le_sum fun i _ => by
            rw [← card_filter]
            exact card_le_one.2 fun a ha b hb =>
              Subtype.ext ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
        _ = c.2.1.card := by simp
        _ ≤ K := card_le_univ _ |>.trans_eq (Fintype.card_fin K)
    calc memSize (edgeMem s c)
        ≤ ∑ xp : Particle x d,
            (s.2.2.1 xp + (c.2.1.filter fun i => edgeStored s c i = xp.1).card) :=
          sum_le_sum fun xp _ => by unfold edgeMem; omega
      _ ≤ memSize s.2.2.1 + K := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left hstored _
  · exact Nat.le_add_right _ _
theorem sum_chainEdge_pres_le (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p) {v₀ c₀ : ℝ} (hv₀ : 1 ≤ v₀)
    (hc₀ : 1 ≤ c₀) (π : Fin K → Option ℕ) (s : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
        (∏ i, presInd (π i) (if (c.2.2.2.1 i).2 then none else some (c.2.2.2.1 i).1)) *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤
      v₀ ^ K * 2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀))) *
        (∏ i, atomCost c₀ (primeWeight q x d N) (π i)) * v₀ ^ memSize s.2.2.1 := by
  classical
  set M := padCount x with hM
  set r₀ := (((M + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set Kz := 16 * (1 + 52 * Real.log x ^ (3 * A₀)) with hKz
  set ω : ℕ × Bool → ℝ := fun pf =>
    if pf.2 then 2 * primeMult x d s.2.2.1 pf.1 else primeWeight q x d N pf.1 with hω
  set β : ℕ × Bool → Option ℕ := fun pf => if pf.2 then none else some pf.1 with hβ
  set Dσ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ => ∏ i, ∏ h : Fin M, s.2.1.1 i (σ i h.castSucc) with hDσ
  set bσ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ => ∏ i, s.2.1.1 i (σ i (Fin.last M)) with hbσ
  set F : (Fin K → Equiv.Perm (Fin (M + 1))) → ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) →
      (Fin K → ℕ × Bool) → ℝ := fun σ z' lab =>
    r₀ * (∏ i, ω (lab i) * presInd (π i) (β (lab i))) *
      crudeKernel A₀ x Y (Dσ σ) (bσ σ) (∏ i, (lab i).1)
        (s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1) with hF
  set W := v₀ ^ K * v₀ ^ memSize s.2.2.1 with hWdef
  have hv0 : 0 ≤ v₀ := by linarith
  have hW0 : 0 ≤ W := by positivity
  have hr0 : 0 ≤ r₀ := by positivity
  have hω0 : ∀ pf, 0 ≤ ω pf := fun pf => by
    simp only [hω]
    split_ifs
    exacts [mul_nonneg (by norm_num) (primeMult_nonneg _ _), hν _]
  have hD0 : ∀ σ, 0 < Dσ σ := fun σ =>
    prod_pos fun i _ => prod_pos fun h _ =>
      (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _)).pos
  have hpt : ∀ c ∈ edgeChoices x d Y d₀ u v r,
      ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
          (∏ i, presInd (π i) (β (c.2.2.2.1 i))) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤
        W * F c.1 c.2.2.1 c.2.2.2.1 := by
    intro c hc
    have hpres0 : 0 ≤ ∏ i, presInd (π i) (β (c.2.2.2.1 i)) :=
      prod_nonneg fun i _ => presInd_nonneg _ _
    have hwt : crudeWeight q x d Y d₀ u v r B N s c ≤ ∏ i, ω (c.2.2.2.1 i) := by
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · split_ifs
        · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
            (sum_nonneg fun i _ => by
              split_ifs
              · exact sum_nonneg fun p _ => by positivity
              · exact le_rfl)
        · exact hν _
      · have hVi := hV i _ (mem_band_of_mem_edgeChoices hc i)
        simp only [hω]
        split_ifs with hf
        · have hnum : (∑ xp : Particle x d,
              if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) ≤
                primeMult x d s.2.2.1 (c.2.2.2.1 i).1 := by
            refine sum_le_sum fun xp _ => ?_
            split_ifs with h₁ h₂ h₂
            · exact le_rfl
            · exact absurd (congrArg Prod.fst h₁) h₂
            · positivity
            · exact le_rfl
          rw [div_le_iff₀ (by linarith)]
          have hm0 := primeMult_nonneg s.2.2.1 (c.2.2.2.1 i).1
          calc (∑ xp : Particle x d,
                if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0)
              ≤ primeMult x d s.2.2.1 (c.2.2.2.1 i).1 := hnum
            _ ≤ 2 * primeMult x d s.2.2.1 (c.2.2.2.1 i).1 * (1 / 2) := by linarith
            _ ≤ 2 * primeMult x d s.2.2.1 (c.2.2.2.1 i).1 * primeMass x d (c.2.2.2.1 i).1 :=
                mul_le_mul_of_nonneg_left hVi (by linarith)
        · exact le_rfl
    have hcoef := (norm_chainEdgeCoef_le_crude (A₀ := A₀) hq hq₁ hd₀ hν s c).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hr0)
        (crudeKernel_nonneg _ _ _ _ _ _ _))
    have hsize : v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤ W := by
      rw [hWdef, ← pow_add, add_comm]
      exact pow_le_pow_right₀ hv₀ (memSize_chainEdgeOut_le s c)
    calc ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
          (∏ i, presInd (π i) (β (c.2.2.2.1 i))) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1
        ≤ r₀ * (∏ i, ω (c.2.2.2.1 i)) *
            crudeKernel A₀ x Y (edgePad s c) (∏ i, edgeSrc s c i (Fin.last _))
              (∏ i, (c.2.2.2.1 i).1) (edgeDet s c) *
            (∏ i, presInd (π i) (β (c.2.2.2.1 i))) * W :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoef hpres0) hsize (pow_nonneg hv0 _)
            (mul_nonneg (mul_nonneg (mul_nonneg hr0 (prod_nonneg fun i _ => hω0 _))
              (crudeKernel_nonneg _ _ _ _ _ _ _)) hpres0)
      _ = W * F c.1 c.2.2.1 c.2.2.2.1 := by
          have hD : edgePad s c = Dσ c.1 := rfl
          have hb : ∏ i, edgeSrc s c i (Fin.last _) = bσ c.1 := rfl
          have hdet : edgeDet s c = s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 := rfl
          rw [hD, hb, hdet]
          simp only [hF, prod_mul_distrib]
          ring
  have hlab : ∀ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool),
      ω pf * presInd (π i) (β pf) ≤ (2 * B + 4) * atomCost c₀ (primeWeight q x d N) (π i) := by
    intro i
    cases hπ : π i with
    | none =>
      simp only [presInd_none, mul_one, atomCost, Option.elim]
      rw [sum_product]
      simp only [Fintype.sum_bool, hω, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
        ← mul_sum]
      have h₁ := sum_primeMult_le s.2.2.1 (band x (d.a i))
      have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
      linarith [hνi i]
    | some p =>
      simp only [presInd_some, atomCost, Option.elim]
      rw [sum_product]
      simp only [Fintype.sum_bool, hβ, ite_true, Bool.false_eq_true, ite_false,
        reduceCtorEq, mul_zero, Option.some.injEq, hω, zero_add, mul_ite, mul_one,
        sum_ite_eq']
      have h1 : (1 : ℝ) ≤ (2 * B + 4) * c₀ :=
        one_le_mul_of_one_le_of_one_le (by linarith [(B.cast_nonneg : (0 : ℝ) ≤ B)]) hc₀
      calc (if p ∈ band x (d.a i) then primeWeight q x d N p else 0)
          ≤ primeWeight q x d N p := by
            split_ifs
            exacts [le_rfl, hν p]
        _ ≤ (2 * B + 4) * c₀ * primeWeight q x d N p := le_mul_of_one_le_left (hν p) h1
        _ = (2 * B + 4) * (c₀ * primeWeight q x d N p) := mul_assoc _ _ _
  have hinner : ∀ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
        ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)), F σ z' lab ≤
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz *
            ∏ i, atomCost c₀ (primeWeight q x d N) (π i))) := by
    intro σ
    have hcard : (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
        (((M + 1).factorial ^ K : ℕ) : ℝ) := by
      simp [Fintype.card_perm]
    simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [sum_comm]
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F σ z' lab
        ≤ ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
            r₀ * (∏ i, ω (lab i) * presInd (π i) (β (lab i))) * Kz := by
          refine sum_le_sum fun lab _ => ?_
          simp only [hF, ← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_crudeKernel_le A₀ hL hY hU s.1.2 (hD0 σ) _ _)
            (mul_nonneg hr0 (prod_nonneg fun i _ =>
              mul_nonneg (hω0 _) (presInd_nonneg _ _)))
      _ = r₀ * Kz * ∏ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool),
            ω pf * presInd (π i) (β pf) := by
          rw [prod_univ_sum, mul_sum]
          exact sum_congr rfl fun lab _ => by ring
      _ ≤ r₀ * Kz * ∏ i, ((2 * (B : ℝ) + 4) * atomCost c₀ (primeWeight q x d N) (π i)) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun pf _ =>
            mul_nonneg (hω0 pf) (presInd_nonneg _ _)) fun i _ => hlab i)
            (mul_nonneg hr0 (by positivity))
      _ = r₀ * ((2 * B + 4) ^ K * Kz * ∏ i, atomCost c₀ (primeWeight q x d N) (π i)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          ring
  calc ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
        (∏ i, presInd (π i) (if (c.2.2.2.1 i).2 then none else some (c.2.2.2.1 i).1)) *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1
      ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, W * F c.1 c.2.2.1 c.2.2.2.1 := sum_le_sum hpt
    _ = W * ∑ σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
            ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
              ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)), F σ z' lab := by
        rw [← mul_sum]
        simp only [edgeChoices, sum_product]
        rfl
    _ ≤ W * ∑ _σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz *
            ∏ i, atomCost c₀ (primeWeight q x d N) (π i))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => sum_le_sum fun _ _ => hinner σ) hW0
    _ = v₀ ^ K * 2 ^ K * (2 * B + 4) ^ K * Kz *
          (∏ i, atomCost c₀ (primeWeight q x d N) (π i)) * v₀ ^ memSize s.2.2.1 := by
        have hf : (((M + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_fin,
          hr₀, hWdef]
        rw [show (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
          (((M + 1).factorial ^ K : ℕ) : ℝ) by simp [Fintype.card_perm]]
        field_simp
        push_cast
        ring
end EdgeAtoms
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
section Generic
variable {X: Type*} [Fintype X] [DecidableEq X]
theorem sum_exp_tail_le {B m: ℕ} {e: ℝ} (he: 0 ≤ e) :
    ∑ n ∈ range (B + 1), e ^ n / n.factorial * (if m ≤ n then 1 else 0) ≤ e ^ m * Real.exp e := by
  set g : ℕ → ℝ := fun k => e ^ k / k.factorial with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hpt : ∀ n ∈ range (B + 1), e ^ n / n.factorial * (if m ≤ n then 1 else 0) ≤
      e ^ m * ((if m ≤ n then 1 else 0) * g (n - m)) := by
    intro n _
    split_ifs with hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [Nat.add_sub_cancel_left, hg, mul_one, one_mul, pow_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_left k m)
    · simp
  have hshift : ∑ n ∈ range (B + 1), (if m ≤ n then 1 else 0) * g (n - m) ≤
      ∑ k ∈ range (B + 1), g k := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, ← sum_image (g := fun n => n - m) (f := g) fun n hn n' hn' h => by
      rw [mem_coe, mem_filter] at hn hn'
      simp only at h
      omega]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hg0 k
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
    simp only [mem_filter, mem_range] at hn ⊢
    omega
  calc ∑ n ∈ range (B + 1), e ^ n / n.factorial * (if m ≤ n then 1 else 0)
      ≤ ∑ n ∈ range (B + 1), e ^ m * ((if m ≤ n then 1 else 0) * g (n - m)) := sum_le_sum hpt
    _ = e ^ m * ∑ n ∈ range (B + 1), (if m ≤ n then 1 else 0) * g (n - m) := (mul_sum _ _ _).symm
    _ ≤ e ^ m * ∑ k ∈ range (B + 1), g k := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ ≤ e ^ m * Real.exp e :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg he _) (by positivity)
omit [Fintype X] [DecidableEq X] in
theorem sum_binom_exp_req_le {B s m: ℕ} {a b e: ℝ} (P: Prop) [Decidable P] (ha: 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hab : a + b ≤ 1) (hs : s ≤ B) (hP : ¬P → s = 0) :
    ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1),
        (if d ≤ s ∧ (P ∨ n = 0) then
          s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) *
          (if m ≤ n then 1 else 0) ≤
      if P then e ^ m * Real.exp e else 1 := by
  by_cases hP' : P
  · simp only [hP', true_or, and_true, ite_true]
    have h₁ : ∀ d ∈ range (B + 1), ∑ n ∈ range (B + 1),
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) *
          (if m ≤ n then 1 else 0) =
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) *
          ∑ n ∈ range (B + 1), e ^ n / n.factorial * (if m ≤ n then 1 else 0) := by
      intro d _
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl h₁, ← sum_mul]
    have h₂ : ∑ d ∈ range (B + 1), (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) =
        (a + b) ^ s := by
      rw [← sum_filter, add_pow]
      have : (range (B + 1)).filter (· ≤ s) = range (s + 1) := by
        ext d; simp only [mem_filter, mem_range]; omega
      rw [this]
      exact sum_congr rfl fun d _ => by ring
    rw [h₂]
    calc (a + b) ^ s * ∑ n ∈ range (B + 1), e ^ n / n.factorial * (if m ≤ n then 1 else 0)
        ≤ 1 * (e ^ m * Real.exp e) :=
          mul_le_mul (pow_le_one₀ (add_nonneg ha hb) hab) (sum_exp_tail_le he)
            (sum_nonneg fun n _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
            zero_le_one
      _ = e ^ m * Real.exp e := one_mul _
  ·
    have h := sum_binom_exp_le (B := B) P ha hb he hab hs hP
    simp only [hP', ↓reduceIte] at h ⊢
    refine le_trans (sum_le_sum fun d _ => sum_le_sum fun n _ => ?_) h
    refine mul_le_of_le_one_right ?_ (by split_ifs <;> norm_num)
    split_ifs
    · positivity
    · exact le_rfl
variable {hit: X → Prop} [DecidablePred hit] {ν: X → ℝ} {del surv: ℝ} {cre: X → ℝ}
theorem ghost_row_req (hν: ∀ x, 0 ≤ ν x) (hsurv: 0 ≤ surv) {v₀: ℝ} (hv₀: 0 < v₀)
    (hdel : surv + |del| / v₀ ≤ 1) (m : X → ℕ) {B : ℕ} (S : MemState X B) :
    ∑ c ∈ multBox B ×ˢ multBox B,
        ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut hit B S c).1 ≤
      (∏ x, if hit x then (|cre x| * ν x * v₀) ^ m x else 1) *
        (Real.exp (v₀ * ∑ x with hit x, |cre x| * ν x) * v₀ ^ memSize S.1) := by
  set G : X → ℕ → ℕ → ℝ := fun x d n =>
    (if d ≤ hitPart hit S.1 x ∧ (hit x ∨ n = 0) then
      (hitPart hit S.1 x).choose d * (|del| / v₀) ^ d * surv ^ (hitPart hit S.1 x - d) *
        ((|cre x| * ν x * v₀) ^ n / n.factorial)
    else 0) * (if m x ≤ n then 1 else 0) with hG
  have hG0 : ∀ x d n, 0 ≤ G x d n := by
    intro x d n
    simp only [hG]
    refine mul_nonneg ?_ (by split_ifs <;> norm_num)
    split_ifs
    · have := hν x
      positivity
    · exact le_rfl
  have hterm : ∀ c ∈ multBox B ×ˢ multBox B,
      ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut hit B S c).1 ≤
        v₀ ^ memSize S.1 * ∏ x, G x (c.1 x) (c.2 x) := by
    intro c _
    by_cases hc : GhostValid hit B S.1 c
    · rw [norm_ghostCoef hν hsurv S hc, ghostOut, dite_eq_left hc]
      simp only [memSize]
      rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
        ← prod_mul_distrib, ← prod_mul_distrib]
      refine le_of_eq (prod_congr rfl fun x _ => ?_)
      have hd := hc.1 x
      have hn : hit x ∨ c.2 x = 0 := by
        by_cases hx : hit x
        · exact Or.inl hx
        · exact Or.inr (hc.2.1 x hx)
      have hhs : hitPart hit S.1 x ≤ S.1 x := by
        unfold hitPart; split_ifs <;> omega
      rw [hG]
      dsimp only
      rw [ite_eq_left (show c.1 x ≤ hitPart hit S.1 x ∧ (hit x ∨ c.2 x = 0) from ⟨hd, hn⟩)]
      obtain ⟨r, hr⟩ : ∃ r, S.1 x = r + c.1 x := ⟨S.1 x - c.1 x, by omega⟩
      rw [hr, show r + c.1 x - c.1 x + c.2 x = r + c.2 x by omega, pow_add, pow_add]
      have hv : v₀ ≠ 0 := hv₀.ne'
      simp only [div_pow, mul_pow]
      field_simp
    · rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
      exact mul_nonneg (pow_nonneg hv₀.le _) (prod_nonneg fun x _ => hG0 x _ _)
  have hfac : ∀ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n ≤
      if hit x then (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1 := by
    intro x
    have hhB : hitPart hit S.1 x ≤ B := by
      have := mem_memStates.1 S.2
      have := le_memSize S.1 x
      unfold hitPart; split_ifs <;> omega
    refine sum_binom_exp_req_le (hit x) (div_nonneg (abs_nonneg _) hv₀.le) hsurv
      (by have := hν x; positivity) (by linarith) hhB fun hx => ?_
    simp [hitPart, hx]
  calc ∑ c ∈ multBox B ×ˢ multBox B,
        ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut hit B S c).1
      ≤ ∑ c ∈ multBox B ×ˢ multBox B, v₀ ^ memSize S.1 * ∏ x, G x (c.1 x) (c.2 x) :=
        sum_le_sum hterm
    _ = v₀ ^ memSize S.1 * ∏ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n := by
        rw [← mul_sum, sum_multBox_prod]
    _ ≤ v₀ ^ memSize S.1 * ∏ x, (if hit x then
          (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun x _ => sum_nonneg fun d _ => sum_nonneg fun n _ => hG0 x d n)
          (fun x _ => hfac x)) (pow_nonneg hv₀.le _)
    _ = (∏ x, if hit x then (|cre x| * ν x * v₀) ^ m x else 1) *
          (Real.exp (v₀ * ∑ x with hit x, |cre x| * ν x) * v₀ ^ memSize S.1) := by
        have hsplit : ∀ x, (if hit x then
            (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1) =
            (if hit x then (|cre x| * ν x * v₀) ^ m x else 1) *
              (if hit x then Real.exp (|cre x| * ν x * v₀) else 1) := fun x => by
          split_ifs <;> ring
        simp only [hsplit, prod_mul_distrib]
        rw [prod_ite (fun x => Real.exp (|cre x| * ν x * v₀)), prod_const_one, mul_one,
          ← Real.exp_sum, mul_sum]
        have hexp : ∑ x with hit x, |cre x| * ν x * v₀ = ∑ x with hit x, v₀ * (|cre x| * ν x) :=
          sum_congr rfl fun x _ => by ring
        rw [hexp]
        ring
end Generic
theorem card_le_count_of_getElem {p: ℕ} :
    ∀ (l : List ℕ) (T : Finset ℕ), (∀ k ∈ T, l[k]? = some p) → T.card ≤ l.count p
  | [], T, hT => by
    have hT0 : T = ∅ := eq_empty_of_forall_notMem fun k hk => by simpa using hT k hk
    simp [hT0]
  | a :: l, T, hT => by
    have hT' : ∀ k ∈ (T.erase 0).image (· - 1), l[k]? = some p := by
      intro k hk
      obtain ⟨k₀, hk₀, rfl⟩ := mem_image.1 hk
      obtain ⟨hk₀0, hk₀T⟩ := mem_erase.1 hk₀
      have := hT k₀ hk₀T
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀0
      simpa using this
    have hinj : Set.InjOn (· - 1) ((T.erase 0 : Finset ℕ) : Set ℕ) := fun k hk k' hk' h => by
      rw [mem_coe, mem_erase] at hk hk'
      simp only at h
      omega
    have ih := card_le_count_of_getElem l _ hT'
    rw [card_image_of_injOn hinj] at ih
    rw [List.count_cons]
    by_cases h0 : 0 ∈ T
    · have ha : a = p := by simpa using hT 0 h0
      have := card_erase_add_one h0
      simp only [ha, beq_self_eq_true, ite_true]
      omega
    · rw [erase_eq_of_notMem h0] at ih
      omega
variable {K: ℕ}
section Chain
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
theorem count_batchPrimes (n: Particle x d → ℕ) (p: ℕ) :
    (batchPrimes x d n).count p = ∑ xp : Particle x d, if xp.1.1 = p then n xp else 0 := by
  rw [batchPrimes, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_sum']
  exact sum_congr rfl fun xp _ => Multiset.count_replicate _ _ _
theorem hitsAt_eq_of_prime {z: ℤ × ℤ} {xp yp: Particle x d} (hx: HitsAt x d z xp)
    (hy : HitsAt x d z yp) (h : xp.1.1 = yp.1.1) : xp = yp := by
  refine Subtype.ext (Prod.ext h ?_)
  rw [← hx, ← hy, h]
theorem count_batchPrimes_of_valid {z: ℤ × ℤ} {S: Particle x d → ℕ}
    {c : GhostChoice x d} (hc : GhostValid (HitsAt x d z) B S c) (p : ℕ) :
    (batchPrimes x d c.2).count p ≤ 0 ∨
      ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p ∧ (batchPrimes x d c.2).count p = c.2 xp := by
  rw [count_batchPrimes]
  by_cases hex : ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p
  · obtain ⟨xp, hxp, rfl⟩ := hex
    refine Or.inr ⟨xp, hxp, rfl, ?_⟩
    rw [sum_eq_single xp]
    · rw [ite_eq_left rfl]
    · intro yp _ hne
      refine ite_eq_right_iff.2 fun hp => ?_
      by_cases hyp : HitsAt x d z yp
      · exact absurd (hitsAt_eq_of_prime hyp hxp hp) hne
      · exact hc.2.1 yp hyp
    · intro h
      exact absurd (mem_univ _) h
  · refine Or.inl (le_of_eq (sum_eq_zero fun yp _ => ite_eq_right_iff.2 fun hp => ?_))
    by_contra hne
    exact hex ⟨yp, by_contra fun hyp => hne (hc.2.1 yp hyp), hp⟩
theorem sum_chainGhost_pres_le {N j: ℕ} (hν: ∀ p, 0 ≤ primeWeight q x d N p)
    (hsurv : 0 ≤ (1 - dampDefect q N j) / pendingWeight q ^ 2) {v₀ c₀ : ℝ} (hv₀ : 0 < v₀)
    (hc₀0 : 0 ≤ c₀)
    (hdel : (1 - dampDefect q N j) / pendingWeight q ^ 2 +
      |-dampDefect q N j / pendingWeight q| / v₀ ≤ 1)
    (hc₀ : ∀ xp : Particle x d, |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
      primeWeight q x d N xp.1.1 * v₀ ≤ c₀ * primeWeight q x d N xp.1.1)
    (π : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
        (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) *
        v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
      (∏ k, atomCost c₀ (primeWeight q x d N) (π k)) *
        (Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
          |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
            primeWeight q x d N xp.1.1) * v₀ ^ memSize t.2.2.1) := by
  classical
  set z := t.1.1 with hz
  set ν : ℕ → ℝ := primeWeight q x d N with hνdef
  set cre : Particle x d → ℝ :=
    fun xp => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q with hcre
  have hRHS0 : 0 ≤ (∏ k, atomCost c₀ ν (π k)) *
      (Real.exp (v₀ * ∑ xp with HitsAt x d z xp, |cre xp| * ν xp.1.1) * v₀ ^ memSize t.2.2.1) :=
    mul_nonneg (prod_nonneg fun k _ => atomCost_nonneg hc₀0 hν _)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _))
  have hmet : ∀ c : GhostChoice x d, GhostValid (HitsAt x d z) B t.2.2.1 c →
      (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) ≠ 0 →
      ∀ p, (univ.filter fun k : Fin B => π k = some p).card ≤ (batchPrimes x d c.2).count p := by
    intro c _ hW p
    rw [← card_image_of_injective _ Fin.val_injective]
    refine card_le_count_of_getElem _ _ fun k hk => ?_
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
    have hkp := (mem_filter.1 hk').2
    have hne := (prod_ne_zero_iff.1 hW) k' (mem_univ _)
    unfold presInd at hne
    rw [hkp] at hne
    by_contra h
    exact hne (ite_eq_right (by simp [h]))
  by_cases hall : ∀ k p, π k = some p → ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p
  ·
    set m : Particle x d → ℕ := fun xp =>
      if HitsAt x d z xp then (univ.filter fun k : Fin B => π k = some xp.1.1).card else 0
      with hm
    have hle : ∀ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
        (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) *
        v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        ‖ghostCoef (HitsAt x d z) (fun xp : Particle x d => ν xp.1.1)
            (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
            cre B t.2.2 c‖ * (∏ xp, if m xp ≤ c.2 xp then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut (HitsAt x d z) B t.2.2 c).1 := by
      intro c _
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv₀.le _)
      by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
      · by_cases hW : (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) = 0
        · rw [hW, mul_zero]
          exact mul_nonneg (norm_nonneg _) (prod_nonneg fun xp _ => by split_ifs <;> norm_num)
        ·
          have hreq : ∀ xp, m xp ≤ c.2 xp := by
            intro xp
            simp only [hm]
            split_ifs with hxp
            · have h₁ := hmet c hc hW xp.1.1
              rcases count_batchPrimes_of_valid hc xp.1.1 with h₂ | ⟨yp, hyp, hp, h₂⟩
              · omega
              · have hxy := hitsAt_eq_of_prime hxp hyp hp.symm
                subst hxy
                omega
            · exact Nat.zero_le _
          rw [prod_eq_one fun xp _ => ite_eq_left (hreq xp), mul_one]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (prod_le_one₀ (fun k _ => presInd_nonneg _ _) fun k _ => presInd_le_one _ _)
      · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ ≤ _
        rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
    have hconv : (∏ xp : Particle x d, if HitsAt x d z xp then
        (|cre xp| * ν xp.1.1 * v₀) ^ m xp else 1) ≤ ∏ k, atomCost c₀ ν (π k) := by
      have hk : ∀ k, atomCost c₀ ν (π k) = ∏ xp : Particle x d,
          if HitsAt x d z xp ∧ π k = some xp.1.1 then c₀ * ν xp.1.1 else 1 := by
        intro k
        cases hπ : π k with
        | none => simp [atomCost]
        | some p =>
          obtain ⟨x₀, hx₀, rfl⟩ := hall k _ hπ
          rw [prod_eq_single x₀]
          · simp [atomCost, hx₀]
          · intro xp _ hne
            refine ite_eq_right fun h => absurd (hitsAt_eq_of_prime h.1 hx₀ ?_) hne
            exact (Option.some_injective _ h.2).symm
          · intro h
            exact absurd (mem_univ _) h
      simp only [hk]
      rw [prod_comm]
      have he0 : ∀ xp : Particle x d, 0 ≤ |cre xp| * ν xp.1.1 * v₀ := fun xp =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (hν _)) hv₀.le
      refine prod_le_prod₀ (fun xp _ => by
        split_ifs
        exacts [pow_nonneg (he0 xp) _, zero_le_one]) fun xp _ => ?_
      by_cases hxp : HitsAt x d z xp
      · simp only [hxp, true_and, ite_true, hm]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_left₀ (he0 xp) (hc₀ xp) _
      · simp [hxp]
    calc _ ≤ ∑ c ∈ multBox B ×ˢ multBox B,
          ‖ghostCoef (HitsAt x d z) (fun xp : Particle x d => ν xp.1.1)
              (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
              cre B t.2.2 c‖ * (∏ xp, if m xp ≤ c.2 xp then (1 : ℝ) else 0) *
            v₀ ^ memSize (ghostOut (HitsAt x d z) B t.2.2 c).1 := sum_le_sum hle
      _ ≤ (∏ xp : Particle x d, if HitsAt x d z xp then
            (|cre xp| * ν xp.1.1 * v₀) ^ m xp else 1) *
          (Real.exp (v₀ * ∑ xp with HitsAt x d z xp, |cre xp| * ν xp.1.1) *
            v₀ ^ memSize t.2.2.1) :=
          ghost_row_req (fun xp => hν _) hsurv hv₀ hdel m t.2.2
      _ ≤ _ := mul_le_mul_of_nonneg_right hconv
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _))
  ·
    push Not at hall
    obtain ⟨k₀, p, hk₀, hp⟩ := hall
    refine le_trans (le_of_eq (sum_eq_zero fun c _ => ?_)) hRHS0
    by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
    · by_cases hW : (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) = 0
      · rw [hW, mul_zero, zero_mul]
      · have h₁ := hmet c hc hW p
        have h₀ : 1 ≤ (univ.filter fun k : Fin B => π k = some p).card :=
          card_pos.2 ⟨k₀, mem_filter.2 ⟨mem_univ _, hk₀⟩⟩
        rcases count_batchPrimes_of_valid hc p with h₂ | ⟨yp, hyp, hyp', -⟩
        · omega
        · exact absurd hyp' (hp yp hyp)
    · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ * _ = 0
      rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
end Chain
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset
variable {K: ℕ}
section Facts
variable {q x: ℝ} {d: Data K}
private theorem dampDefect_mem_IccFromHighRank (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem half_le_baselineFromHighRank (hq: 0 < q) (hq₁: q < 1) {N p: ℕ}
    (hp : 2 * N + 1 ≤ p) : 1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (dampDefect_mem_IccFromHighRank hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
private theorem eventually_two_mul_add_one_leFromHighRank {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
private theorem harmonicMass_nonnegFromHighRank (S: Finset ℕ): 0 ≤ harmonicMass S :=
  sum_nonneg fun p _ => by positivity
private theorem fst_mem_bandPrimesFromHighRank (xp: Particle x d): xp.1.1 ∈ bandPrimes x d := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 xp.2
  obtain ⟨ℓ, -, hℓ⟩ := mem_image.1 hxp
  rw [← hℓ]
  exact hp
private theorem primeMass_nonnegFromHighRank (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact harmonicMass_nonnegFromHighRank _
    · exact le_rfl
private theorem half_le_primeMassFromHighRank (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {i: Fin K}
    {p : ℕ} (hpi : p ∈ band x (d.a i)) : 1 / 2 ≤ primeMass x d p :=
  calc 1 / 2 ≤ harmonicMass (band x (d.a i)) := hV i
    _ = if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0 := (ite_eq_left hpi).symm
    _ ≤ primeMass x d p :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by split_ifs; exact harmonicMass_nonnegFromHighRank _; exact le_rfl)
          (mem_univ i)
private theorem primeMass_leFromHighRank (hV: ∀ i, harmonicMass (band x (d.a i)) ≤ 1) (p: ℕ) :
    primeMass x d p ≤ K :=
  calc primeMass x d p ≤ ∑ _i : Fin K, (1 : ℝ) :=
        sum_le_sum fun i _ => by
          split_ifs
          · exact hV i
          · norm_num
    _ = K := by simp
private theorem primeWeight_nonnegFromHighRank {N: ℕ} (hb: ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p)
    (p : ℕ) : 0 ≤ primeWeight q x d N p := by
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg (primeMass_nonnegFromHighRank p) (by positivity))
      (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    rw [h0]
    simp
private theorem primeWeight_leFromHighRank {N: ℕ} (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {p : ℕ} (hp : p ∈ bandPrimes x d) :
    primeWeight q x d N p ≤ 4 * (1 / p) ∧
      primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p) := by
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hV₁ := half_le_primeMassFromHighRank hV hpi
  have hb₁ := hb p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (TypeII.band_prime hpi).pos
  unfold primeWeight
  constructor
  · calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)
        ≤ 1 / (1 / 2 * p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (mul_le_mul hV₁ (by linarith) hp0.le (by linarith)) hb₁ (by norm_num)
              (mul_nonneg (by linarith) (by linarith)))
      _ = 4 * (1 / p) := by field_simp; norm_num
  · have hV0 : primeMass x d p ≠ 0 := by linarith
    have hb0 : baseline q N p ≠ 0 := by linarith
    calc primeMass x d p * (1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p))
        = 1 / (((p : ℝ) + 1) * baseline q N p) := by field_simp
      _ ≤ 1 / (p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (by linarith) hb₁ (by norm_num) (by linarith))
      _ = 2 * (1 / p) := by field_simp
private theorem sum_hits_le_sum_bandPrimesFromHighRank (z: ℤ × ℤ) {f: ℕ → ℝ} (hf: ∀ p, 0 ≤ f p) :
    ∑ xp with HitsAt x d z xp, f xp.1.1 ≤ ∑ p ∈ bandPrimes x d, f p := by
  rw [← sum_image (f := f) (g := fun xp : Particle x d => xp.1.1)]
  · exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun xp _ => fst_mem_bandPrimesFromHighRank xp) fun p _ _ => hf p
  · intro xp hxp yp hyp h
    exact hitsAt_eq_of_prime (mem_filter.1 (mem_coe.1 hxp)).2 (mem_filter.1 (mem_coe.1 hyp)).2 h
private theorem sum_one_div_bandPrimes_leFromHighRank (hV: ∀ i, harmonicMass (band x (d.a i)) ≤ 1) :
    ∑ p ∈ bandPrimes x d, (1 : ℝ) / p ≤ K :=
  calc ∑ p ∈ bandPrimes x d, (1 : ℝ) / p
      ≤ ∑ p ∈ bandPrimes x d, ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
        calc (1 : ℝ) / p = if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              (ite_eq_left hpi).symm
          _ ≤ ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              single_le_sum (f := fun i => if p ∈ band x (d.a i) then (1 : ℝ) / p else 0)
                (fun j _ => by split_ifs <;> positivity) (mem_univ i)
    _ = ∑ i, ∑ p ∈ bandPrimes x d, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := sum_comm
    _ = ∑ i, harmonicMass (band x (d.a i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_mem, inter_eq_right.2
          (show band x (d.a i) ⊆ bandPrimes x d from fun p hp => mem_biUnion.2 ⟨i, mem_univ i, hp⟩)]
        rfl
    _ ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => hV i
    _ = K := by simp
private theorem pendingWeight_pow_fourFromHighRank (hq: 0 < q): pendingWeight q ^ 4 = Real.sqrt q := by
  unfold pendingWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]
  norm_num
private theorem births_mem_bandPrimes {Y d₀ u v r: ℝ} {B N: ℕ} (s: ChainState x d Y d₀ u v r B)
    {hh : History x d Y d₀ u v r N} (hhh : hh ∈ histories x d Y d₀ u v r B N)
    (a : BirthAddr (K := K) x B N) {p : ℕ} (hp : births s hh a = some p) : p ∈ bandPrimes x d := by
  simp only [histories, mem_product, Fintype.mem_piFinset] at hhh
  rcases a with ⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩
  · simp only [births, Option.some.injEq] at hp
    subst hp
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_lists s.2.1.2 i k⟩
  · simp only [births] at hp
    split_ifs at hp
    simp only [Option.some.injEq] at hp
    subst hp
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_edgeChoices (hhh.2 j) i⟩
  · simp only [births] at hp
    have hmem := List.mem_of_getElem? hp
    rw [batchPrimes, Multiset.mem_sort, Multiset.mem_sum] at hmem
    obtain ⟨xp, -, hxp⟩ := hmem
    rw [Multiset.eq_of_mem_replicate hxp]
    exact fst_mem_bandPrimesFromHighRank xp
end Facts
section Prescribed
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem sum_chainInit_pres_le (hν: ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4) {c₀ : ℝ} (hc₀ : 1 ≤ c₀)
    (π : Fin K × Fin (padCount x + 1) → Option ℕ) :
    ∑ s : ChainState x d Y d₀ u v r B, chainMeasure q x d Y d₀ u v r B N s *
        ‖chainInit x d Y d₀ u v r B s‖ * ∏ a, presInd (π a) (some (s.2.1.1 a.1 a.2)) ≤
      4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ (primeWeight q x d N) (π a) := by
  classical
  set ν := primeWeight q x d N with hνdef
  set g : Lists K (padCount x) → ℝ := fun l =>
    ∏ i, ∏ h, ν (l i h) * presInd (π (i, h)) (some (l i h))
    with hg
  set k : MemState (Particle x d) B → ℝ := fun S => if memSize S.1 = 0 then 1 else 0 with hk
  set f : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ :=
    fun z => if z.1 = (1, 0) then 1 else 0 with hf
  have hg0 : ∀ l, 0 ≤ g l := fun l =>
    prod_nonneg fun i _ => prod_nonneg fun h _ => mul_nonneg (hν _) (presInd_nonneg _ _)
  have hterm : ∀ s : ChainState x d Y d₀ u v r B, chainMeasure q x d Y d₀ u v r B N s *
      ‖chainInit x d Y d₀ u v r B s‖ * ∏ a, presInd (π a) (some (s.2.1.1 a.1 a.2)) =
      f s.1 * (g s.2.1.1 * k s.2.2) := by
    intro s
    have hw : memSize s.2.2.1 = 0 →
        memWeight (fun xp : Particle x d => ν xp.1.1) s.2.2.1 = 1 := by
      intro h0
      have : ∀ xp, s.2.2.1 xp = 0 := fun xp => by have := le_memSize s.2.2.1 xp; omega
      simp [memWeight, this]
    have hsplit : chainMeasure q x d Y d₀ u v r B N s *
        ∏ a, presInd (π a) (some (s.2.1.1 a.1 a.2)) =
        g s.2.1.1 * memWeight (fun xp : Particle x d => ν xp.1.1) s.2.2.1 := by
      simp only [chainMeasure, hg, Fintype.prod_prod_type, prod_mul_distrib]
      ring
    unfold chainInit
    by_cases h₁ : s.1.1 = (1, 0) <;> by_cases h₂ : memSize s.2.2.1 = 0
    · rw [ite_eq_left ⟨h₁, h₂⟩, norm_one, mul_one, hsplit, hw h₂]
      simp only [hf, hk, h₁, h₂, ↓reduceIte]
      ring
    all_goals
      rw [ite_eq_right (by tauto), norm_zero, mul_zero, zero_mul]
      simp only [hf, hk, h₁, h₂, ↓reduceIte]
      ring
  have hfz : ∑ z, f z ≤ 1 := by
    rw [hf, sum_boole]
    have h : (univ.filter fun z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
        z.1 = (1, 0)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb =>
        Subtype.ext (((mem_filter.1 ha).2).trans ((mem_filter.1 hb).2).symm)
    exact_mod_cast h
  have hkS : ∑ S, k S ≤ 1 := by
    rw [hk, sum_boole]
    exact_mod_cast card_le_one.2 fun a ha b hb => Subtype.ext (funext fun xp => by
      have h₁ := (mem_filter.1 ha).2
      have h₂ := (mem_filter.1 hb).2
      have := le_memSize a.1 xp
      have := le_memSize b.1 xp
      omega)
  have hslot : ∀ πa : Option ℕ, ∀ i, ∑ p ∈ band x (d.a i), ν p * presInd πa (some p) ≤
      4 * atomCost c₀ ν πa := by
    intro πa i
    cases πa with
    | none =>
      simp only [presInd_none, mul_one, atomCost, Option.elim]
      linarith [hνi i]
    | some p₀ =>
      simp only [presInd_some, Option.some.injEq, mul_ite, mul_one, mul_zero, sum_ite_eq',
        atomCost, Option.elim]
      have h4 : (1 : ℝ) ≤ 4 * c₀ := by linarith
      calc (if p₀ ∈ band x (d.a i) then ν p₀ else 0) ≤ ν p₀ := by
            split_ifs
            exacts [le_rfl, hν p₀]
        _ ≤ 4 * c₀ * ν p₀ := le_mul_of_one_le_left (hν p₀) h4
        _ = 4 * (c₀ * ν p₀) := mul_assoc _ _ _
  have hgl : ∑ l : ↥(lists x d (padCount x)), g l.1 ≤
      4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π a) := by
    rw [sum_coe_sort (lists x d (padCount x)) g]
    calc ∑ l ∈ lists x d (padCount x), g l
        ≤ ∑ l ∈ Fintype.piFinset (fun i => Fintype.piFinset fun _ : Fin (padCount x + 1) =>
            band x (d.a i)), g l :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ => hg0 l
      _ = ∏ i, ∏ h : Fin (padCount x + 1),
            ∑ p ∈ band x (d.a i), ν p * presInd (π (i, h)) (some p) := by
          simp only [hg, prod_univ_sum]
      _ ≤ ∏ i, ∏ h : Fin (padCount x + 1), 4 * atomCost c₀ ν (π (i, h)) :=
          prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => sum_nonneg fun p _ =>
            mul_nonneg (hν _) (presInd_nonneg _ _))
            fun i _ => prod_le_prod₀ (fun h _ => sum_nonneg fun p _ =>
              mul_nonneg (hν _) (presInd_nonneg _ _)) fun h _ => hslot _ i
      _ = 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π a) := by
          rw [Fintype.prod_prod_type]
          simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          ring
  calc _ = ∑ s : ChainState x d Y d₀ u v r B, f s.1 * (g s.2.1.1 * k s.2.2) :=
        sum_congr rfl fun s _ => hterm s
    _ = (∑ z, f z) * ((∑ l : ↥(lists x d (padCount x)), g l.1) * ∑ S, k S) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
    _ ≤ 1 * ((4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π a)) * 1) := by
        have hf0 : 0 ≤ ∑ z, f z := sum_nonneg fun z _ => by simp only [hf]; split_ifs <;> norm_num
        have hk0 : 0 ≤ ∑ S, k S := sum_nonneg fun S _ => by simp only [hk]; split_ifs <;> norm_num
        have hg' : 0 ≤ ∑ l : ↥(lists x d (padCount x)), g l.1 := sum_nonneg fun l _ => hg0 _
        have hX : 0 ≤ 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π a) :=
          mul_nonneg (by positivity) (prod_nonneg fun a _ => atomCost_nonneg (by linarith) hν _)
        exact mul_le_mul hfz (mul_le_mul hgl hkS hk0 hX) (mul_nonneg hg' hk0) zero_le_one
    _ = 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π a) := by ring
theorem sum_history_pres_le (hν: ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4) {v₀ c₀ RG RE : ℝ}
    (hv₀ : 1 ≤ v₀) (hc₀ : 1 ≤ c₀) (hRG : 0 ≤ RG) (hRE : 0 ≤ RE)
    (hG : ∀ (j : Fin (N + 1)) (πg : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
          (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        RG * (∏ k, atomCost c₀ (primeWeight q x d N) (πg k)) * v₀ ^ memSize t.2.2.1)
    (hE : ∀ (πe : Fin K → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ e ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
          (∏ i, presInd (πe i) (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1)) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t e).2.2.1 ≤
        RE * (∏ i, atomCost c₀ (primeWeight q x d N) (πe i)) * v₀ ^ memSize t.2.2.1)
    (π : BirthAddr (K := K) x B N → Option ℕ) :
    ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ * ∏ a, presInd (π a) (births s hh a) ≤
      4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N *
        ∏ a, atomCost c₀ (primeWeight q x d N) (π a) := by
  classical
  set ν := primeWeight q x d N with hνdef
  set G : Fin (N + 1) → ChainState x d Y d₀ u v r B → GhostChoice x d → ℝ := fun j t c =>
    ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
      ∏ k : Fin B, presInd (π (.inr (.inr (j, k)))) (batchPrimes x d c.2)[k.1]? with hGdef
  set E : Fin N → ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℝ := fun j t e =>
    ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
      ∏ i, presInd (π (.inr (.inl (j, i))))
        (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1) with hEdef
  set ag : Fin (N + 1) → ℝ := fun j => RG * ∏ k, atomCost c₀ ν (π (.inr (.inr (j, k))))
    with hag
  set be : Fin N → ℝ := fun j => RE * ∏ i, atomCost c₀ ν (π (.inr (.inl (j, i)))) with hbe
  set ini : ChainState x d Y d₀ u v r B → ℝ := fun s =>
    ∏ a : Fin K × Fin (padCount x + 1), presInd (π (.inl a)) (some (s.2.1.1 a.1 a.2)) with hini
  have hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s := fun s =>
    mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  have hini0 : ∀ s, 0 ≤ ini s := fun s => prod_nonneg fun a _ => presInd_nonneg _ _
  have hagb : 0 ≤ (∏ j, ag j) * ∏ j, be j :=
    mul_nonneg (prod_nonneg fun j _ => mul_nonneg hRG (prod_nonneg fun k _ =>
      atomCost_nonneg (by linarith) hν _))
      (prod_nonneg fun j _ => mul_nonneg hRE (prod_nonneg fun k _ =>
        atomCost_nonneg (by linarith) hν _))
  have hrow : ∀ s, ∑ hh ∈ histories x d Y d₀ u v r B N,
      (∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
        (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
          (hh.1 j.castSucc)) (hh.2 j)) *
        ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ ≤
      (∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1 :=
    sum_history_le_of_rows (h := fun t => v₀ ^ memSize t.2.2.1)
      (f := fun t => ‖chainInit x d Y d₀ u v r B t‖)
      (fun t => by
        refine le_trans ?_ (one_le_pow₀ hv₀)
        unfold chainInit
        split_ifs <;> simp) N G E ag be
      (fun j t c => mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ => presInd_nonneg _ _))
      (fun j t e => mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ => presInd_nonneg _ _))
      (fun j => mul_nonneg hRG (prod_nonneg fun k _ => atomCost_nonneg (by linarith) hν _))
      (fun j => mul_nonneg hRE (prod_nonneg fun k _ => atomCost_nonneg (by linarith) hν _))
      (fun j t => hG j _ t) (fun j t => hE _ t)
  have hfac : ∀ s hh, ‖chainWeight q A₀ s hh‖ * ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
      ∏ a, presInd (π a) (births s hh a) =
      ini s * ((∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
        (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
          (hh.1 j.castSucc)) (hh.2 j)) *
        ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖) := by
    intro s hh
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [births, Fintype.prod_prod_type, chainWeight, norm_mul, norm_prod, hGdef, hEdef,
      hini, prod_mul_distrib]
    ring
  have hstart : ∀ s, ‖chainInit x d Y d₀ u v r B s‖ * v₀ ^ memSize s.2.2.1 =
      ‖chainInit x d Y d₀ u v r B s‖ := by
    intro s
    unfold chainInit
    split_ifs with h
    · rw [h.2, pow_zero, mul_one]
    · rw [norm_zero, zero_mul]
  calc ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ * ∏ a, presInd (π a) (births s hh a)
      = ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
          (ini s * ∑ hh ∈ histories x d Y d₀ u v r B N,
            (∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
              (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
                (hh.1 j.castSucc)) (hh.2 j)) *
              ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖) := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_congr rfl fun hh _ => hfac s hh, ← mul_sum]
    _ ≤ ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
          (ini s * ((∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrow s) (hini0 s))
          (mul_nonneg (hμ s) (norm_nonneg _))
    _ = (∏ j, ag j) * (∏ j, be j) * ∑ s, chainMeasure q x d Y d₀ u v r B N s *
          ‖chainInit x d Y d₀ u v r B s‖ * ini s := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        calc chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
              (ini s * ((∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1))
            = (∏ j, ag j) * (∏ j, be j) * (chainMeasure q x d Y d₀ u v r B N s *
              (‖chainInit x d Y d₀ u v r B s‖ * v₀ ^ memSize s.2.2.1) * ini s) := by ring
          _ = _ := by rw [hstart s]
    _ ≤ (∏ j, ag j) * (∏ j, be j) *
          (4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π (.inl a))) :=
        mul_le_mul_of_nonneg_left (sum_chainInit_pres_le hν hνi hc₀ _) hagb
    _ = 4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N * ∏ a, atomCost c₀ ν (π a) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [hag, hbe, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          Fintype.prod_prod_type]
        ring
end Prescribed
section Blocks
variable {α: Type*} [Fintype α] [DecidableEq α]
omit [Fintype α] [DecidableEq α] in
open scoped Classical in
theorem realized_le_sum (β: α → Option ℕ) {P: Finset ℕ} (hβ: ∀ a p, β a = some p → p ∈ P)
    {C : Finset α} (hC : C.Nonempty) :
    (if BlockRealized β C then (1 : ℝ) else 0) ≤ ∑ p ∈ P, ∏ a ∈ C, presInd (some p) (β a) := by
  have h0 : ∀ p, 0 ≤ ∏ a ∈ C, presInd (some p) (β a) := fun p =>
    prod_nonneg fun a _ => presInd_nonneg _ _
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    obtain ⟨a₀, ha₀⟩ := hC
    calc (1 : ℝ) = ∏ a ∈ C, presInd (some p) (β a) :=
          (prod_eq_one fun a ha => by rw [presInd_some, hp a ha, ite_eq_left rfl]).symm
      _ ≤ _ := single_le_sum (fun p _ => h0 p) (hβ a₀ p (hp a₀ ha₀))
  · exact sum_nonneg fun p _ => h0 p
open scoped Classical in
def blockPres (𝒞: Finset (Finset α)) (p: ↥𝒞 → ℕ) (a: α): Option ℕ :=
  if h : ∃ C : ↥𝒞, a ∈ C.1 then some (p h.choose) else none
theorem prod_blockPres {𝒞: Finset (Finset α)}
    (h𝒞 : (𝒞 : Set (Finset α)).PairwiseDisjoint id) (p : ↥𝒞 → ℕ) (Φ : α → Option ℕ → ℝ)
    (hΦ : ∀ a, Φ a none = 1) :
    ∏ a, Φ a (blockPres 𝒞 p a) = ∏ C : ↥𝒞, ∏ a ∈ C.1, Φ a (some (p C)) := by
  classical
  have hdisj : ((univ : Finset ↥𝒞) : Set ↥𝒞).PairwiseDisjoint fun C : ↥𝒞 => C.1 :=
    fun C _ C' _ hne => h𝒞 C.2 C'.2 fun h => hne (Subtype.ext h)
  have hval : ∀ C : ↥𝒞, ∀ a ∈ C.1, blockPres 𝒞 p a = some (p C) := by
    intro C a ha
    have h : ∃ C : ↥𝒞, a ∈ C.1 := ⟨C, ha⟩
    rw [blockPres, dite_eq_left h]
    by_contra hne
    have hCC : h.choose ≠ C := fun e => hne (by rw [e])
    exact disjoint_left.1 (h𝒞 h.choose.2 C.2 fun e => hCC (Subtype.ext e)) h.choose_spec ha
  have hnone : ∀ a ∈ univ, a ∉ univ.biUnion (fun C : ↥𝒞 => C.1) →
      Φ a (blockPres 𝒞 p a) = 1 := by
    intro a _ ha
    have h : ¬∃ C : ↥𝒞, a ∈ C.1 := fun ⟨C, hC⟩ => ha (mem_biUnion.2 ⟨C, mem_univ _, hC⟩)
    rw [blockPres, dite_eq_right h, hΦ]
  rw [← prod_subset (subset_univ _) hnone, prod_biUnion hdisj]
  exact prod_congr rfl fun C _ => prod_congr rfl fun a ha => by rw [hval C a ha]
theorem sum_pow_atom_le {ν: ℕ → ℝ} {P: Finset ℕ} {c Δ S: ℝ} (hc: 1 ≤ c)
    (hν : ∀ p, 0 ≤ ν p) (hΔ : ∀ p ∈ P, ν p ≤ Δ) (hΔ0 : 0 ≤ Δ) (hS : ∑ p ∈ P, ν p ≤ S)
    (hS0 : 0 ≤ S) {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ P, (c * ν p) ^ n ≤ (c ^ 2 * (S + 1) * Δ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc0 : 0 ≤ c := by linarith
  rw [show m + 2 - 1 = m + 1 by omega]
  calc ∑ p ∈ P, (c * ν p) ^ (m + 2)
      ≤ ∑ p ∈ P, c ^ (m + 2) * Δ ^ (m + 1) * ν p := by
        refine sum_le_sum fun p hp => ?_
        rw [show (c * ν p) ^ (m + 2) = c ^ (m + 2) * ν p ^ (m + 1) * ν p by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hν p) (hΔ p hp) _) (pow_nonneg hc0 _)) (hν p)
    _ = c ^ (m + 2) * Δ ^ (m + 1) * ∑ p ∈ P, ν p := (mul_sum _ _ _).symm
    _ ≤ c ^ (m + 2) * Δ ^ (m + 1) * S :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (c ^ 2) ^ (m + 1) * Δ ^ (m + 1) * (S + 1) ^ (m + 1) := by
        have h₁ : c ^ (m + 2) ≤ (c ^ 2) ^ (m + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hc (by omega)
        have h₂ : S ≤ (S + 1) ^ (m + 1) :=
          (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) (by omega))
        exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hΔ0 _)) h₂ hS0
          (mul_nonneg (pow_nonneg (pow_nonneg hc0 _) _) (pow_nonneg hΔ0 _))
    _ = (c ^ 2 * (S + 1) * Δ) ^ (m + 1) := by rw [mul_pow, mul_pow]; ring
end Blocks
section Realized
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
open scoped Classical in
theorem sum_history_realized_le (hν: ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (hνS : ∑ p ∈ bandPrimes x d, primeWeight q x d N p ≤ 4 * K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ p ∈ bandPrimes x d, primeWeight q x d N p ≤ Δ) {v₀ c₀ RG RE : ℝ}
    (hv₀ : 1 ≤ v₀) (hc₀ : 1 ≤ c₀) (hRG : 0 ≤ RG) (hRE : 0 ≤ RE)
    (hG : ∀ (j : Fin (N + 1)) (πg : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
          (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        RG * (∏ k, atomCost c₀ (primeWeight q x d N) (πg k)) * v₀ ^ memSize t.2.2.1)
    (hE : ∀ (πe : Fin K → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ e ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
          (∏ i, presInd (πe i) (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1)) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t e).2.2.1 ≤
        RE * (∏ i, atomCost c₀ (primeWeight q x d N) (πe i)) * v₀ ^ memSize t.2.2.1)
    {𝒞 : Finset (Finset (BirthAddr (K := K) x B N))}
    (h𝒞 : 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N)) :
    ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∏ C ∈ 𝒞, (if BlockRealized (births s hh) C then 1 else 0) ≤
      4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N *
        (c₀ ^ 2 * (4 * K + 1) * Δ) ^ blockRank 𝒞 := by
  set ν := primeWeight q x d N with hνdef
  have h𝒞' := h𝒞
  simp only [blockSystems, mem_filter, mem_univ, true_and] at h𝒞'
  obtain ⟨hdisj, h2⟩ := h𝒞'
  set Ps := Fintype.piFinset fun _ : ↥𝒞 => bandPrimes x d with hPs
  set T := 4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N with hT
  have hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s := fun s =>
    mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  have hreal : ∀ s, ∀ hh ∈ histories x d Y d₀ u v r B N,
      ∏ C ∈ 𝒞, (if BlockRealized (births s hh) C then (1 : ℝ) else 0) ≤
        ∑ p ∈ Ps, ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) := by
    intro s hh hhh
    rw [← prod_coe_sort 𝒞 fun C => if BlockRealized (births s hh) C then (1 : ℝ) else 0]
    calc ∏ C : ↥𝒞, (if BlockRealized (births s hh) C.1 then (1 : ℝ) else 0)
        ≤ ∏ C : ↥𝒞, ∑ p ∈ bandPrimes x d, ∏ a ∈ C.1, presInd (some p) (births s hh a) :=
          prod_le_prod₀ (fun C _ => by split_ifs <;> norm_num) fun C _ =>
            realized_le_sum _ (fun a p hp => births_mem_bandPrimes s hhh a hp)
              (card_pos.1 (lt_of_lt_of_le two_pos (h2 C.1 C.2)))
      _ = ∑ p ∈ Ps, ∏ C : ↥𝒞, ∏ a ∈ C.1, presInd (some (p C)) (births s hh a) :=
          prod_univ_sum _ _
      _ = ∑ p ∈ Ps, ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) :=
          sum_congr rfl fun p _ =>
            (prod_blockPres hdisj p (fun a o => presInd o (births s hh a))
              fun a => presInd_none _).symm
  have hfix : ∀ p : ↥𝒞 → ℕ,
      ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) ≤
        T * ∏ C : ↥𝒞, (c₀ * ν (p C)) ^ (C.1.card) := by
    intro p
    refine (sum_history_pres_le hν hνi hv₀ hc₀ hRG hRE hG hE (blockPres 𝒞 p)).trans
      (le_of_eq ?_)
    rw [prod_blockPres hdisj p (fun _ o => atomCost c₀ ν o) fun _ => rfl]
    simp only [atomCost, Option.elim, prod_const, hT]
  calc ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∏ C ∈ 𝒞, (if BlockRealized (births s hh) C then 1 else 0)
      ≤ ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∑ p ∈ Ps, ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun hh hhh =>
          mul_le_mul_of_nonneg_left (hreal s hh hhh)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (mul_nonneg (hμ s) (norm_nonneg _))
    _ = ∑ p ∈ Ps, ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) := by
        simp only [mul_sum]
        exact (sum_congr rfl fun s _ => sum_comm).trans sum_comm
    _ ≤ ∑ p ∈ Ps, T * ∏ C : ↥𝒞, (c₀ * ν (p C)) ^ (C.1.card) := sum_le_sum fun p _ => hfix p
    _ = T * ∏ C : ↥𝒞, ∑ p ∈ bandPrimes x d, (c₀ * ν p) ^ (C.1.card) := by
        rw [← mul_sum, prod_univ_sum]
    _ ≤ T * ∏ C : ↥𝒞, (c₀ ^ 2 * (4 * K + 1) * Δ) ^ (C.1.card - 1) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun C _ => sum_nonneg fun p _ =>
          pow_nonneg (mul_nonneg (by linarith) (hν _)) _) fun C _ => ?_)
          (by positivity)
        exact sum_pow_atom_le hc₀ hν hΔ hΔ0 hνS (by positivity) (h2 C.1 C.2)
    _ = T * (c₀ ^ 2 * (4 * K + 1) * Δ) ^ blockRank 𝒞 := by
        rw [prod_pow_eq_pow_sum, blockRank, sum_coe_sort 𝒞 fun C => C.card - 1]
end Realized
open scoped Classical in
theorem exists_realized_history_le_aux {q C CX alo ahi g A₀: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) :
    ∃ C₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
        ∑ s, chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s *
            ‖chainInit x d (2 ^ j) (2 ^ k) u v r B s‖ *
          ∑ h ∈ histories x d (2 ^ j) (2 ^ k) u v r B N,
            ‖chainWeight q A₀ s h‖ * ‖chainInit x d (2 ^ j) (2 ^ k) u v r B (chainEnd s h)‖ *
              ∏ C ∈ 𝒞, (if BlockRealized (births s h) C then 1 else 0) ≤
          Real.log x ^ (C₁ * (N + 1)) *
            (C₁ * Real.exp (-Real.log x ^ alo)) ^ blockRank 𝒞 := by
  set ρ := pendingWeight q with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set w := 1 - ρ ^ 2 with hw
  have hw0 : 0 < w := by linarith
  have hw1 : w ≤ 1 := by have := pow_nonneg hρ0.le 2; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set v₀ := ((K : ℝ) + 1) / (ρ * w) with hv
  have hv₀ : 0 < v₀ := by positivity
  have hv₁ : 1 ≤ v₀ := by
    rw [hv, le_div_iff₀ (by positivity)]
    have : ρ * w ≤ 1 * 1 := mul_le_mul hρ1.le hw1 hw0.le zero_le_one
    linarith
  have hdiv : ∀ M : ℝ, 0 ≤ M → M ≤ K + 1 → M / ρ / v₀ ≤ w := by
    intro M hM0 hM
    rw [div_div, show ρ * v₀ = ((K : ℝ) + 1) / w by rw [hv]; field_simp, div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    calc M * w ≤ ((K : ℝ) + 1) * w := mul_le_mul_of_nonneg_right hM hw0.le
      _ = w * ((K : ℝ) + 1) := mul_comm _ _
  set cG := v₀ * K / ρ with hcG
  have hcG0 : 0 ≤ cG := by positivity
  set c₀ := 1 + cG with hc₀def
  have hc₀ : 1 ≤ c₀ := by linarith
  set RG := Real.exp (v₀ * (2 * K / ρ)) with hRG
  set A₁ := (2 * v₀) ^ K * 6 ^ K * 848 with hA₁
  set e := 3 * (K : ℝ) + 3 * |A₀| + 1 with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨max (e + 2) (4 * c₀ ^ 2 * (4 * K + 1)), ?_⟩
  filter_upwards [eventually_harmonicMass_band halo.le, eventually_two_mul_add_one_leFromHighRank halo,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (max 1 ((4 : ℝ) ^ K)) (max RG A₁)),
    eventually_gt_atTop (0 : ℝ)]
    with x hV hbig hL hx0 d hd j k u v r _ _ _ _ _ _ B N hB hN 𝒞 h𝒞
  set C₁ := max (e + 2) (4 * c₀ ^ 2 * (4 * K + 1)) with hC₁
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := le_of_max_le_left (le_of_max_le_left hL)
  have hL4 : (4 : ℝ) ^ K ≤ L := le_of_max_le_right (le_of_max_le_left hL)
  have hLG : RG ≤ L := le_of_max_le_left (le_of_max_le_right hL)
  have hLA : A₁ ≤ L := le_of_max_le_right (le_of_max_le_right hL)
  have hL0 : 0 < L := by linarith
  have hV₀ : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV _ (hd.window i).1).1
  have hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1 := fun i => (hV _ (hd.window i).1).2
  have hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p := fun p hp =>
    half_le_baselineFromHighRank hq hq₁ (hN ▸ hbig d hd p hp)
  have hν : ∀ p, 0 ≤ primeWeight q x d N p := primeWeight_nonnegFromHighRank hb
  have hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4 := fun i =>
    calc ∑ p ∈ band x (d.a i), primeWeight q x d N p
        ≤ ∑ p ∈ band x (d.a i), 4 * (1 / (p : ℝ)) :=
          sum_le_sum fun p hp => (primeWeight_leFromHighRank hV₀ hb (mem_biUnion.2 ⟨i, mem_univ i, hp⟩)).1
      _ = 4 * harmonicMass (band x (d.a i)) := (mul_sum _ _ _).symm
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (hV₁ i) (by norm_num)
      _ = 4 := mul_one 4
  have hVp : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p := fun i p hp =>
    half_le_primeMassFromHighRank hV₀ hp
  have hνS : ∑ p ∈ bandPrimes x d, primeWeight q x d N p ≤ 4 * K :=
    calc ∑ p ∈ bandPrimes x d, primeWeight q x d N p
        ≤ ∑ p ∈ bandPrimes x d, 4 * (1 / (p : ℝ)) :=
          sum_le_sum fun p hp => (primeWeight_leFromHighRank hV₀ hb hp).1
      _ = 4 * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
      _ ≤ 4 * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_leFromHighRank hV₁) (by norm_num)
  set Δ := 4 * Real.exp (-L ^ alo) with hΔdef
  have hΔ : ∀ p ∈ bandPrimes x d, primeWeight q x d N p ≤ Δ := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    have hp1 : Real.exp (L ^ alo) ≤ p :=
      (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (hd.window i).1)).trans
        (exp_le_of_mem_band hpi)
    calc primeWeight q x d N p ≤ 4 * (1 / p) := (primeWeight_leFromHighRank hV₀ hb hp).1
      _ ≤ 4 * (1 / Real.exp (L ^ alo)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.exp_pos _) hp1)
            (by norm_num)
      _ = Δ := by rw [hΔdef, Real.exp_neg, one_div]
  have hG : ∀ (jj : Fin (N + 1)) (πg : Fin B → Option ℕ)
      (t : ChainState x d (2 ^ j) (2 ^ k) u v r B),
      ∑ c ∈ multBox B ×ˢ multBox B,
          ‖chainGhostCoef q x d (2 ^ j) (2 ^ k) u v r B N jj t c‖ *
          (∏ kk : Fin B, presInd (πg kk) (batchPrimes x d c.2)[kk.1]?) *
          v₀ ^ memSize (chainGhostOut x d (2 ^ j) (2 ^ k) u v r B t c).2.2.1 ≤
        RG * (∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk)) * v₀ ^ memSize t.2.2.1 := by
    intro jj πg t
    obtain ⟨hη0, hη1⟩ := dampDefect_mem_IccFromHighRank hq hq₁ N jj
    have hsurv0 : 0 ≤ (1 - dampDefect q N jj) / ρ ^ 2 := div_nonneg (by linarith) (by positivity)
    have hsurv1 : (1 - dampDefect q N jj) / ρ ^ 2 ≤ ρ ^ 2 := by
      have hqs : q ≤ Real.sqrt q := by
        have h₁ := Real.mul_self_sqrt hq.le
        have h₂ : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
        calc q = Real.sqrt q * Real.sqrt q := h₁.symm
          _ ≤ Real.sqrt q * 1 := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)
          _ = Real.sqrt q := mul_one _
      have hqj : 1 - dampDefect q N jj ≤ ρ ^ 4 := by
        rw [hρ, pendingWeight_pow_fourFromHighRank hq]
        unfold dampDefect
        split_ifs <;> linarith
      rw [div_le_iff₀ (by positivity)]
      calc 1 - dampDefect q N jj ≤ ρ ^ 4 := hqj
        _ = ρ ^ 2 * ρ ^ 2 := by ring
    have hdel : |-dampDefect q N jj / ρ| ≤ 1 / ρ := by
      rw [abs_div, abs_neg, abs_of_nonneg hη0, abs_of_pos hρ0]
      exact div_le_div_of_nonneg_right hη1 hρ0.le
    have hdelj : (1 - dampDefect q N jj) / ρ ^ 2 + |-dampDefect q N jj / ρ| / v₀ ≤ 1 :=
      calc (1 - dampDefect q N jj) / ρ ^ 2 + |-dampDefect q N jj / ρ| / v₀
          ≤ ρ ^ 2 + 1 / ρ / v₀ := add_le_add hsurv1 (div_le_div_of_nonneg_right hdel hv₀.le)
        _ ≤ ρ ^ 2 + w := add_le_add le_rfl (hdiv 1 zero_le_one (by linarith))
        _ = 1 := by rw [hw]; ring
    have hcre : ∀ p, |-dampDefect q N jj * primeMass x d p / ρ| =
        dampDefect q N jj / ρ * primeMass x d p := by
      intro p
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hη0, abs_of_nonneg (primeMass_nonnegFromHighRank p),
        abs_of_pos hρ0]
      ring
    have hη : dampDefect q N jj / ρ ≤ 1 / ρ := div_le_div_of_nonneg_right hη1 hρ0.le
    have hcGj : ∀ xp : Particle x d, |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| *
        primeWeight q x d N xp.1.1 * v₀ ≤ cG * primeWeight q x d N xp.1.1 := by
      intro xp
      have hcreK : |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| ≤ K / ρ := by
        rw [hcre]
        calc dampDefect q N jj / ρ * primeMass x d xp.1.1 ≤ 1 / ρ * K :=
              mul_le_mul hη (primeMass_leFromHighRank hV₁ _) (primeMass_nonnegFromHighRank _) (by positivity)
          _ = K / ρ := by ring
      calc |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1 * v₀
          ≤ K / ρ * primeWeight q x d N xp.1.1 * v₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcreK (hν _)) hv₀.le
        _ = cG * primeWeight q x d N xp.1.1 := by rw [hcG]; ring
    have hsum : Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
        |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1) ≤ RG := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hv₀.le)
      calc ∑ xp with HitsAt x d t.1.1 xp,
            |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1
          ≤ ∑ xp with HitsAt x d t.1.1 xp, 2 / ρ * (1 / (xp.1.1 : ℝ)) := by
            refine sum_le_sum fun xp _ => ?_
            have h := (primeWeight_leFromHighRank hV₀ hb (fst_mem_bandPrimesFromHighRank xp)).2
            rw [hcre]
            calc dampDefect q N jj / ρ * primeMass x d xp.1.1 * primeWeight q x d N xp.1.1
                = dampDefect q N jj / ρ * (primeMass x d xp.1.1 * primeWeight q x d N xp.1.1) :=
                  mul_assoc _ _ _
              _ ≤ 1 / ρ * (2 * (1 / (xp.1.1 : ℝ))) :=
                  mul_le_mul hη h (mul_nonneg (primeMass_nonnegFromHighRank _) (hν _)) (by positivity)
              _ = 2 / ρ * (1 / (xp.1.1 : ℝ)) := by ring
        _ ≤ ∑ p ∈ bandPrimes x d, 2 / ρ * (1 / (p : ℝ)) :=
            sum_hits_le_sum_bandPrimesFromHighRank t.1.1 (f := fun p => 2 / ρ * (1 / (p : ℝ)))
              fun p => by positivity
        _ = 2 / ρ * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
        _ ≤ 2 / ρ * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_leFromHighRank hV₁) (by positivity)
        _ = 2 * K / ρ := by ring
    refine (sum_chainGhost_pres_le hν hsurv0 hv₀ hcG0 hdelj hcGj πg t).trans ?_
    have hprod : ∏ kk, atomCost cG (primeWeight q x d N) (πg kk) ≤
        ∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk) :=
      prod_le_prod₀ (fun kk _ => atomCost_nonneg hcG0 hν _)
        fun kk _ => atomCost_mono (by linarith) hν _
    calc (∏ kk, atomCost cG (primeWeight q x d N) (πg kk)) *
          (Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
            |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1) *
            v₀ ^ memSize t.2.2.1)
        ≤ (∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk)) * (RG * v₀ ^ memSize t.2.2.1) :=
          mul_le_mul hprod (mul_le_mul_of_nonneg_right hsum (pow_nonneg hv₀.le _))
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _))
            (prod_nonneg fun kk _ => atomCost_nonneg (by linarith) hν _)
      _ = RG * (∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk)) * v₀ ^ memSize t.2.2.1 := by
          ring
  set RE := v₀ ^ K * 2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) with hRE
  have hRE0 : 0 ≤ RE := by positivity
  have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm := by
    have h₁ := hd.Hm_ge
    have h₂ : 0 < x ^ d.γ := Real.rpow_pos_of_pos hx0 _
    have : 0 < d.Hm := by linarith
    positivity
  have hE : ∀ (πe : Fin K → Option ℕ) (t : ChainState x d (2 ^ j) (2 ^ k) u v r B),
      ∑ e ∈ edgeChoices x d (2 ^ j) (2 ^ k) u v r,
          ‖chainEdgeCoef q A₀ x d (2 ^ j) (2 ^ k) u v r B N t e‖ *
          (∏ i, presInd (πe i) (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1)) *
          v₀ ^ memSize (chainEdgeOut x d (2 ^ j) (2 ^ k) u v r B t e).2.2.1 ≤
        RE * (∏ i, atomCost c₀ (primeWeight q x d N) (πe i)) * v₀ ^ memSize t.2.2.1 :=
    fun πe t => sum_chainEdge_pres_le hq hq₁ (by positivity) (one_le_pow₀ (by norm_num)) hU hL0
      hν hνi hVp hv₁ hc₀ πe t
  refine (sum_history_realized_le hν hνi hνS (by positivity) hΔ hv₁ hc₀ (Real.exp_pos _).le
    hRE0 hG hE h𝒞).trans ?_
  have hMN : padCount x ≤ N := by
    have h₁ : (padCount x : ℝ) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h₂ : L ^ (1 / 100 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h₃ : L ^ (1 / 2 : ℝ) / 2 ≤ momentPower x := Nat.le_ceil _
    have : (padCount x : ℝ) ≤ N := by
      rw [hN]
      push_cast
      linarith
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ (K * (padCount x + 1)) ≤ L ^ (N + 1) :=
    calc (4 : ℝ) ^ (K * (padCount x + 1)) = ((4 : ℝ) ^ K) ^ (padCount x + 1) := pow_mul _ _ _
      _ ≤ L ^ (padCount x + 1) := pow_le_pow_left₀ (by positivity) hL4 _
      _ ≤ L ^ (N + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hGN : RG ^ (N + 1) ≤ L ^ (N + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hLG _
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
  have hA0 : 1 ≤ L ^ (3 * |A₀|) := Real.one_le_rpow hL1 (by positivity)
  have hA1 : L ^ (3 * A₀) ≤ L ^ (3 * |A₀|) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A₀])
  have hREe : RE ≤ L ^ e :=
    calc RE = (2 * v₀) ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) := by
          rw [hRE, mul_pow]
          ring
      _ ≤ (2 * v₀) ^ K * (6 * L ^ 3) ^ K * (16 * (53 * L ^ (3 * |A₀|))) := by
          have h₁ : (2 * (B : ℝ) + 4) ^ K ≤ (6 * L ^ 3) ^ K :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          have h₂ : 16 * (1 + 52 * L ^ (3 * A₀)) ≤ 16 * (53 * L ^ (3 * |A₀|)) := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
            (by positivity)
      _ = A₁ * ((L ^ 3) ^ K * L ^ (3 * |A₀|)) := by
          rw [hA₁, mul_pow 6]
          ring
      _ ≤ L * ((L ^ 3) ^ K * L ^ (3 * |A₀|)) := mul_le_mul_of_nonneg_right hLA (by positivity)
      _ = L ^ e := by
          rw [he, Real.rpow_add hL0, Real.rpow_add hL0, ← pow_mul,
            show 3 * (K : ℝ) = ((3 * K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            Real.rpow_one]
          ring
  have hEN : RE ^ N ≤ L ^ (e * N) := by
    rw [Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ hRE0 hREe _
  have hTot : (4 : ℝ) ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N ≤ L ^ (C₁ * (N + 1)) := by
    have hN1 : (L ^ (N + 1) : ℝ) = L ^ ((N : ℝ) + 1) := by
      rw [← Real.rpow_natCast]
      push_cast
      ring_nf
    calc (4 : ℝ) ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N
        ≤ L ^ (N + 1) * L ^ (N + 1) * L ^ (e * N) :=
          mul_le_mul (mul_le_mul h4 hGN (pow_nonneg (Real.exp_pos _).le _) (by positivity))
            hEN (pow_nonneg hRE0 _) (by positivity)
      _ = L ^ (((N : ℝ) + 1) + ((N : ℝ) + 1) + e * N) := by
          rw [hN1, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      _ ≤ L ^ (C₁ * (N + 1)) := by
          refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have h₁ : ((N : ℝ) + 1) + ((N : ℝ) + 1) + e * N = (e + 2) * (N + 1) - e := by ring
          have h₂ : (e + 2) * ((N : ℝ) + 1) ≤ C₁ * (N + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          linarith
  have hpow : (c₀ ^ 2 * (4 * K + 1) * Δ) ^ blockRank 𝒞 ≤
      (C₁ * Real.exp (-L ^ alo)) ^ blockRank 𝒞 := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hΔdef, show c₀ ^ 2 * (4 * K + 1) * (4 * Real.exp (-L ^ alo)) =
      (4 * c₀ ^ 2 * (4 * K + 1)) * Real.exp (-L ^ alo) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  exact mul_le_mul hTot hpow (by positivity) (by positivity)
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section History
variable {x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
private theorem chainVisit_cons_succFromHistory {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N)
    (j : Fin (N + 1)) :
    chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) j.succ =
      chainVisit (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [chainVisit] at ih ⊢
    rw [Fin.induction_succ, Fin.induction_succ, ← Fin.succ_castSucc, ih]
    simp
private theorem chainEnd_consFromHistory {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N) :
    chainEnd (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) =
      chainEnd (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
  rw [chainEnd, ← Fin.succ_last, chainVisit_cons_succFromHistory]
  rfl
private theorem sum_histories_zeroFromHistory (F: History x d Y d₀ u v r 0 → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B 0, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, F (fun _ => c, Fin.elim0) := by
  refine sum_nbij' (fun h => h.1 0) (fun c => (fun _ => c, Fin.elim0)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact hh.1 0
  · intro c hc
    simp only [histories, mem_product, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun _ => hc, fun i => i.elim0⟩
  · intro h _
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
  · intro c _
    rfl
  · intro h _
    congr 1
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) (Subsingleton.elim _ _)
private theorem sum_histories_succFromHistory {N: ℕ} (F: History x d Y d₀ u v r (N + 1) → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B (N + 1), F h =
      ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        ∑ h ∈ histories x d Y d₀ u v r B N, F (Fin.cons c h.1, Fin.cons e h.2) := by
  simp only [← sum_product']
  refine sum_nbij' (fun h => (h.1 0, h.2 0, Fin.tail h.1, Fin.tail h.2))
    (fun t => (Fin.cons t.1 t.2.2.1, Fin.cons t.2.1 t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨hh.1 0, hh.2 0, fun i => hh.1 _, fun i => hh.2 _⟩
  · intro t ht
    simp only [histories, mem_product, Fintype.mem_piFinset] at ht ⊢
    exact ⟨fun i => Fin.cases ht.1 ht.2.2.1 i, fun i => Fin.cases ht.2.1 ht.2.2.2 i⟩
  · intro h _
    simp
  · intro t _
    simp
  · intro h _
    simp
theorem foldr_finRange_eq_sum_history (f: ChainState x d Y d₀ u v r B → ℂ) (N: ℕ) :
    ∀ (G : Fin (N + 1) → ChainState x d Y d₀ u v r B → GhostChoice x d → ℂ)
      (E : Fin N → ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℂ)
      (s : ChainState x d Y d₀ u v r B),
      (List.finRange N).foldr
          (fun j g => choiceOp (multBox B ×ˢ multBox B) (G j.castSucc)
            (chainGhostOut x d Y d₀ u v r B)
            (choiceOp (edgeChoices x d Y d₀ u v r) (E j) (chainEdgeOut x d Y d₀ u v r B) g))
          (choiceOp (multBox B ×ˢ multBox B) (G (Fin.last N)) (chainGhostOut x d Y d₀ u v r B)
            f) s =
        ∑ h ∈ histories x d Y d₀ u v r B N,
          (∏ j : Fin (N + 1), G j (chainVisit s h j) (h.1 j)) *
            (∏ j : Fin N,
              E j (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc))
                (h.2 j)) *
            f (chainEnd s h) := by
  induction N with
  | zero =>
    intro G E s
    rw [sum_histories_zeroFromHistory]
    simp only [List.finRange_zero, List.foldr_nil, choiceOp, Fin.prod_univ_succ,
      Fin.prod_univ_zero, mul_one]
    rfl
  | succ N ih =>
    intro G E s
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, sum_histories_succFromHistory]
    simp only [← Fin.succ_castSucc, ← Fin.succ_last, Fin.castSucc_zero]
    rw [funext (ih (fun j => G j.succ) (fun j => E j.succ))]
    have h0 : ∀ h : History x d Y d₀ u v r N, ∀ c e,
        chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) 0 = s := fun _ _ _ => rfl
    simp only [choiceOp, Fin.prod_univ_succ (n := N + 1), Fin.prod_univ_succ (n := N),
      ← Fin.succ_castSucc, Fin.castSucc_zero, chainVisit_cons_succFromHistory, chainEnd_consFromHistory, Fin.cons_succ,
      Fin.cons_zero, h0, mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun h _ => by ring
end History
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Phased
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
def phasedGhostCoef (N j: ℕ) (ψ: Fin B → Option ℕ → ℂ) (s: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d) : ℂ :=
  chainGhostCoef q x d Y d₀ u v r B N j s c * ∏ k : Fin B, ψ k (batchPrimes x d c.2)[k.1]?
def phasedGhost (N j: ℕ) (ψ: Fin B → Option ℕ → ℂ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (multBox B ×ˢ multBox B) (phasedGhostCoef q x d Y d₀ u v r B N j ψ)
    (chainGhostOut x d Y d₀ u v r B)
def phasedEdgeCoef (N: ℕ) (ψ: Fin K → Option ℕ → ℂ) (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) : ℂ :=
  chainEdgeCoef q A₀ x d Y d₀ u v r B N s c *
    ∏ i, ψ i (if (c.2.2.2.1 i).2 then none else some (c.2.2.2.1 i).1)
def phasedEdge (N: ℕ) (ψ: Fin K → Option ℕ → ℂ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgeChoices x d Y d₀ u v r) (phasedEdgeCoef q A₀ x d Y d₀ u v r B N ψ)
    (chainEdgeOut x d Y d₀ u v r B)
def phasedProduct (N: ℕ) (ψ: BirthAddr (K := K) x B N → Option ℕ → ℂ)
    (f : ChainState x d Y d₀ u v r B → ℂ) : ChainState x d Y d₀ u v r B → ℂ :=
  (List.finRange N).foldr
    (fun (j : Fin N) g =>
      phasedGhost q x d Y d₀ u v r B N j (fun k => ψ (.inr (.inr (j.castSucc, k))))
        (phasedEdge q A₀ x d Y d₀ u v r B N (fun i => ψ (.inr (.inl (j, i)))) g))
    (phasedGhost q x d Y d₀ u v r B N N (fun k => ψ (.inr (.inr (Fin.last N, k)))) f)
theorem phasedProduct_eq_sum_history (N: ℕ) (ψ: BirthAddr (K := K) x B N → Option ℕ → ℂ)
    (f : ChainState x d Y d₀ u v r B → ℂ) (s : ChainState x d Y d₀ u v r B) :
    phasedProduct q A₀ x d Y d₀ u v r B N ψ f s =
      ∑ h ∈ histories x d Y d₀ u v r B N, chainWeight q A₀ s h *
        (∏ a : (Fin N × Fin K) ⊕ (Fin (N + 1) × Fin B), ψ (.inr a) (births s h (.inr a))) *
          f (chainEnd s h) := by
  refine (foldr_finRange_eq_sum_history f N
    (fun j => phasedGhostCoef q x d Y d₀ u v r B N j fun k => ψ (.inr (.inr (j, k))))
    (fun j => phasedEdgeCoef q A₀ x d Y d₀ u v r B N fun i => ψ (.inr (.inl (j, i)))) s).trans ?_
  refine sum_congr rfl fun h _ => ?_
  simp only [phasedGhostCoef, phasedEdgeCoef, prod_mul_distrib, Fintype.prod_sum_type,
    Fintype.prod_prod_type, births, chainWeight]
  ring
end Phased
theorem exists_phasedGhost_normLe {q C CX alo ahi g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ (Y d₀ u v r : ℝ) (B N j : ℕ), (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ ψ : Fin B → Option ℕ → ℂ, (∀ k o, ‖ψ k o‖ ≤ 1) →
        NormLe (fun s => chainMeasure q x d Y d₀ u v r B N s)
          (fun s => chainMeasure q x d Y d₀ u v r B N s)
          (phasedGhost q x d Y d₀ u v r B N j ψ) C₀ := by
  obtain ⟨C₀, hC₀⟩ := exists_ghostChoiceOp_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    (g := g) hq hq₁ halo
  refine ⟨C₀, ?_⟩
  filter_upwards [hC₀] with x hx d hd Y d₀ u v r B N j _ hN ψ hψ
  subst hN
  refine hx d hd Y d₀ u v r B j _ fun s c => ?_
  rw [phasedGhostCoef, norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => hψ k _)
theorem exists_phasedEdge_normLe {q C CX alo ahi g A₀: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hg : 0 < g) :
    ∃ Ce : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ ψ : Fin K → Option ℕ → ℂ, (∀ i o, ‖ψ i o‖ ≤ 1) →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (phasedEdge q A₀ x d (2 ^ j) (2 ^ k) u v r B N ψ) (Real.log x ^ Ce) := by
  obtain ⟨Ce, hCe⟩ := exists_edgeChoiceOp_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    A₀ hq hq₁ halo hg
  refine ⟨Ce, ?_⟩
  filter_upwards [hCe] with x hx d hd j k u v r _ _ _ _ _ _ B N hB hN ψ hψ
  subst hN
  refine hx d hd (2 ^ j) (2 ^ k) u v r B (one_le_pow₀ (by norm_num)) (by positivity) hB _
    fun s c => ?_
  rw [phasedEdgeCoef, norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hψ i _)
theorem eventually_chainEdge_normLe {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (chainEdge q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N)
          (Real.log x ^ (-edgePrec Dstar C)) :=
  eventually_chainEdge_normLe_of_parts hq hq₁ hC hD hCX halo hahi hK hg
open scoped Classical in
theorem exists_realized_history_le {q C CX alo ahi g A₀: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) :
    ∃ C₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
        ∑ s, chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s *
            ‖chainInit x d (2 ^ j) (2 ^ k) u v r B s‖ *
          ∑ h ∈ histories x d (2 ^ j) (2 ^ k) u v r B N,
            ‖chainWeight q A₀ s h‖ * ‖chainInit x d (2 ^ j) (2 ^ k) u v r B (chainEnd s h)‖ *
              ∏ C ∈ 𝒞, (if BlockRealized (births s h) C then 1 else 0) ≤
          Real.log x ^ (C₁ * (N + 1)) *
            (C₁ * Real.exp (-Real.log x ^ alo)) ^ blockRank 𝒞 :=
  exists_realized_history_le_aux hq hq₁ halo
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Filter Finset Real
theorem eventually_mul_rpow_add_one_le (c: ℝ) {a b: ℝ} (ha: 0 ≤ a) (hab: a < b) :
    ∀ᶠ L : ℝ in atTop, c * (L ^ a + 1) ≤ L ^ b := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (2 * |c|)] with L hL h
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  calc c * (L ^ a + 1) ≤ |c| * (L ^ a + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * (2 * L ^ a) := by gcongr; linarith
    _ = 2 * |c| * L ^ a := by ring
    _ ≤ L ^ (b - a) * L ^ a := by gcongr
    _ = L ^ b := by rw [← Real.rpow_add (by linarith), sub_add_cancel]
theorem eventually_log_le_const_mul_rpow {c ε: ℝ} (hc: 0 < c) (hε: 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L ^ ε := by
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound hc, eventually_ge_atTop 0] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ L ^ ε)] at h
  exact (le_abs_self _).trans h
theorem four_le_rpow_half {L: ℝ} (hL: 16 ≤ L): 4 ≤ L ^ (1 / 2: ℝ) := by
  calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
theorem rankCut_bounds {L: ℝ} (hL: 0 ≤ L) :
    L ^ (9 / 20 : ℝ) ≤ ⌈L ^ (9 / 20 : ℝ)⌉₊ ∧ (⌈L ^ (9 / 20 : ℝ)⌉₊ : ℝ) ≤ L ^ (9 / 20 : ℝ) + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
theorem eventually_addrCount_le (K: ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ N J B : ℕ, (N : ℝ) ≤ L ^ (1 / 2 : ℝ) + 2 →
      (J : ℝ) ≤ L ^ (1 / 100 : ℝ) → (B : ℝ) ≤ L ^ 2 + 1 →
      ((K * (J + 1) + (N * K + (N + 1) * B) : ℕ) : ℝ) ≤ L ^ 4 := by
  filter_upwards [eventually_ge_atTop (8 + 5 * (K : ℝ)), eventually_ge_atTop 1]
    with L hLK hL1 N J B hN hJ hB
  have hL0 : 0 ≤ L := by linarith
  have hs : L ^ (1 / 2 : ℝ) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have ht : L ^ (1 / 100 : ℝ) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 / 100 : ℝ) ≤ 1 by norm_num)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hN' : (N : ℝ) + 1 ≤ 4 * L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hB' : (B : ℝ) ≤ 2 * L ^ 2 := by linarith
  push_cast
  have h₁ : (K : ℝ) * (J + 1) + N * K ≤ 5 * K * L := by
    have a : (K : ℝ) * (J + 1) ≤ K * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hK
    have b : (N : ℝ) * K ≤ (L + 2) * K := mul_le_mul_of_nonneg_right (by linarith) hK
    have c : (K : ℝ) * (2 * L + 3) ≤ K * (5 * L) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h₂ : ((N : ℝ) + 1) * B ≤ 8 * L ^ 3 :=
    calc ((N : ℝ) + 1) * B ≤ (4 * L) * (2 * L ^ 2) :=
          mul_le_mul hN' hB' (Nat.cast_nonneg _) (by positivity)
      _ = 8 * L ^ 3 := by ring
  have h₃ : 5 * K * L ≤ 5 * K * L ^ 3 := by
    have : L ≤ L ^ 3 :=
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hL0
        _ = L ^ 3 := by ring
    exact mul_le_mul_of_nonneg_left this (by positivity)
  calc (K : ℝ) * (J + 1) + (N * K + (N + 1) * B) ≤ (8 + 5 * K) * L ^ 3 := by linarith
    _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right hLK (by positivity)
    _ = L ^ 4 := by ring
theorem eventually_highRank_sum_le {C₁ E alo: ℝ} (hC₁: 0 ≤ C₁) (hE: 0 ≤ E)
    (halo : 1 / 10 ≤ alo) :
    ∀ᶠ L : ℝ in atTop, ∀ N Q : ℕ, (N : ℝ) ≤ L ^ (1 / 2 : ℝ) + 2 → (Q : ℝ) ≤ L ^ 4 →
      ∑ r ∈ Ico ⌈L ^ (9 / 20 : ℝ)⌉₊ (Q + 1), (Q : ℝ) ^ (2 * r) *
          (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r) ≤
        L ^ (-((E + 2) * N)) := by
  set A := 3 * C₁ + 2 * E + 9 with hA
  have hA0 : 0 < A := by positivity
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    eventually_log_le_const_mul_rpow (show (0 : ℝ) < 1 / 32 by norm_num)
      (show (0 : ℝ) < 1 / 10 by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop
      (4 * Real.log (C₁ + 1)),
    eventually_log_le_const_mul_rpow (inv_pos.2 (mul_pos two_pos hA0))
      (show (0 : ℝ) < 1 / 20 by norm_num)] with L hL16 hlog₁ hC hlog₂ N Q hN hQ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set u := L ^ (1 / 10 : ℝ) with hu
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs4 : 4 ≤ s := four_le_rpow_half hL16
  have hu0 : 0 ≤ u := by positivity
  obtain ⟨hr₀, -⟩ := rankCut_bounds hL0.le
  set r₀ := ⌈L ^ (9 / 20 : ℝ)⌉₊
  set ρ := (Q : ℝ) ^ 2 * (C₁ * Real.exp (-L ^ alo)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ Real.exp (-(u / 2)) := by
    have hexp : Real.exp (-L ^ alo) ≤ Real.exp (-u) :=
      Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL1 halo))
    have hQ2 : (Q : ℝ) ^ 2 ≤ L ^ 8 :=
      calc (Q : ℝ) ^ 2 ≤ (L ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
        _ = L ^ 8 := by ring
    have hL8 : L ^ 8 = Real.exp (8 * Real.log L) := by
      rw [← Real.log_rpow hL0, Real.exp_log (by positivity)]
      norm_cast
    calc ρ ≤ L ^ 8 * ((C₁ + 1) * Real.exp (-u)) := by
          rw [hρ]
          gcongr
          linarith
      _ = Real.exp (8 * Real.log L + Real.log (C₁ + 1) - u) := by
          rw [hL8, Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_neg]
          ring
      _ ≤ Real.exp (-(u / 2)) := Real.exp_le_exp.2 (by linarith)
  have hρ1' : ρ ≤ 1 := hρ1.trans (by rw [Real.exp_le_one_iff]; linarith)
  have hρr₀ : ρ ^ r₀ ≤ Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := by
    have h₁ : L ^ (11 / 20 : ℝ) ≤ r₀ * u := by
      calc L ^ (11 / 20 : ℝ) = L ^ (9 / 20 : ℝ) * u := by
            rw [hu, ← Real.rpow_add hL0]
            norm_num
        _ ≤ r₀ * u := mul_le_mul_of_nonneg_right hr₀ hu0
    calc ρ ^ r₀ ≤ Real.exp (-(u / 2)) ^ r₀ := pow_le_pow_left₀ hρ0 hρ1 r₀
      _ = Real.exp (-(r₀ * u / 2)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := Real.exp_le_exp.2 (by linarith)
  have hterm : ∀ r ∈ Ico r₀ (Q + 1), (Q : ℝ) ^ (2 * r) *
      (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r) ≤
        L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := by
    intro r hr
    have hr' : r₀ ≤ r := (mem_Ico.1 hr).1
    calc (Q : ℝ) ^ (2 * r) * (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r)
        = L ^ (C₁ * (N + 1)) * ρ ^ r := by rw [hρ, mul_pow, pow_mul]; ring
      _ ≤ L ^ (C₁ * (N + 1)) * ρ ^ r₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1' hr') (by positivity)
      _ ≤ L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := by gcongr
  have hcard : ((Ico r₀ (Q + 1)).card : ℝ) ≤ L ^ 4 + 1 := by
    rw [Nat.card_Ico]
    calc ((Q + 1 - r₀ : ℕ) : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ L ^ 4 + 1 := by push_cast; linarith
  have hL5 : L ^ 4 + 1 ≤ Real.exp (5 * Real.log L) := by
    have : L ^ 5 = Real.exp (5 * Real.log L) := by
      rw [← Real.log_rpow hL0, Real.exp_log (by positivity)]
      norm_cast
    have h4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
    calc L ^ 4 + 1 ≤ L ^ 4 + L ^ 4 := by linarith
      _ ≤ L * L ^ 4 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (by positivity :
            (0 : ℝ) ≤ L ^ 4)
          linarith
      _ = Real.exp (5 * Real.log L) := by rw [← this]; ring
  have hexpo : 5 * Real.log L + Real.log L * (C₁ * (N + 1)) - L ^ (11 / 20 : ℝ) / 2 ≤
      Real.log L * (-((E + 2) * N)) := by
    have hN₂ : (N : ℝ) ≤ 2 * s := by linarith
    have hN₁ : (N : ℝ) + 1 ≤ 3 * s := by linarith
    have hlin : 5 + C₁ * (N + 1) + (E + 2) * N ≤ A * s := by
      have h₁ : C₁ * (N + 1) ≤ C₁ * (3 * s) := mul_le_mul_of_nonneg_left hN₁ hC₁
      have h₂ : (E + 2) * N ≤ (E + 2) * (2 * s) := mul_le_mul_of_nonneg_left hN₂ (by linarith)
      rw [hA]
      linarith
    have hmain : Real.log L * (A * s) ≤ L ^ (11 / 20 : ℝ) / 2 :=
      calc Real.log L * (A * s) ≤ ((2 * A)⁻¹ * L ^ (1 / 20 : ℝ)) * (A * s) :=
            mul_le_mul_of_nonneg_right hlog₂ (by positivity)
        _ = L ^ (1 / 20 : ℝ) * s / 2 := by field_simp
        _ = L ^ (11 / 20 : ℝ) / 2 := by
            rw [hs, ← Real.rpow_add hL0]
            norm_num
    have := mul_le_mul_of_nonneg_left hlin hlogL
    linarith
  calc ∑ r ∈ Ico r₀ (Q + 1), (Q : ℝ) ^ (2 * r) *
        (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r)
      ≤ ∑ _r ∈ Ico r₀ (Q + 1), L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) :=
        sum_le_sum hterm
    _ = (Ico r₀ (Q + 1)).card * (L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (5 * Real.log L) *
          (L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2))) := by
        gcongr
        exact hcard.trans hL5
    _ = Real.exp (5 * Real.log L + Real.log L * (C₁ * (N + 1)) - L ^ (11 / 20 : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hL0, Real.exp_sub, Real.exp_add, Real.exp_neg]
        ring
    _ ≤ Real.exp (Real.log L * (-((E + 2) * N))) := Real.exp_le_exp.2 hexpo
    _ = L ^ (-((E + 2) * N)) := (Real.rpow_def_of_pos hL0 _).symm
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
