import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.GramCountS

/-! Incidence estimate for the fixed-memory blocks in Appendix C. -/

namespace KcThm26.CM.KcShiftSharp.SMP

noncomputable section

open Classical ChowlaRMC KcThm26.CM KcThm26.CM.KSC

variable (P : KcThm26.CM.KcShiftSharp.SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- For a nonzero move, a prime that is active at either endpoint cannot be
simultaneously stored at that endpoint. -/
theorem nonzero_transition_coherent {u v : Vertex} {z t : P.Memory}
    (h : P.lineTransition u z v t ≠ 0) : P.coherent u z ∧ P.coherent v t := by
  have hn (q : P.primes) : lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
  constructor
  · intro q hu
    cases hz : z q with
    | none => rfl
    | some w =>
      have hq := hn q
      by_cases hv : q.val ∣ v.2 <;> cases ht : t q <;>
        simp [flag, primeFlags, hu, hv, hz, ht, lineStep] at hq
  · intro q hv
    cases ht : t q with
    | none => rfl
    | some w =>
      have hq := hn q
      by_cases hu : q.val ∣ u.2 <;> cases hz : z q <;>
        simp [flag, primeFlags, hu, hv, hz, ht, lineStep] at hq

/-- Recognize the storage part of the raw kernel from the two return index
sets and the line matches. -/
theorem liveStore_of_raw_entry (m : ℕ) {x y : P.Space} (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hk : P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y ≠ 0)
    (hI : P.returnIndices x.1.val x.2 y.1.val = ∅)
    (hS : P.returnIndices y.1.val y.2 x.1.val = P.Jp)
    (hlines : ∀ i ∈ P.Jp, P.matchesLine y.1.val y.2 x.1.val i) :
    P.liveStorePair m x y := by
  have hsupport : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧
      P.allowed x.1.val y.1.val := by
    by_contra h
    exact hk (by simp only [kernelMatrix, h, if_false])
  obtain ⟨hx, hy, ha⟩ := hsupport
  have ht : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := fun h =>
    hk (by simp [kernelMatrix, h])
  have hraw : rawDet x.1.val y.1.val := by
    by_contra h
    have he := (P.raw_hit_iff ha hD).not.mpr h
    exact hk (by simp only [kernelMatrix, rawH, rawKernel, hx, hy, ha, and_self, ite_true, he, ite_false, mul_zero, zero_mul])
  obtain ⟨hcx, hcy⟩ := P.nonzero_transition_coherent ht
  refine ⟨hx, hy, ha, hraw, hcx, hcy, hI, hS, hlines, ?_⟩
  intro q hn
  by_cases hu : q.val ∣ x.1.val.2
  · have hu' := (P.allowed_arithmetic hH x.1.property y.1.property ha).2.2.2.2
    have hdvd : q.val ∣ departing x.1.val y.1.val * divisor x.1.val y.1.val := hu' ▸ hu
    have hd : q.val ∣ divisor x.1.val y.1.val := ((P.primeFact q).out.dvd_mul.mp hdvd).resolve_left hn
    exact (hcx q hu).trans (hcy q (hd.trans (Nat.gcd_dvd_right _ _))).symm
  · by_cases hv : q.val ∣ y.1.val.2
    · have hempty : x.2 q = none := by
        by_contra h
        have hp : (P.returns x.1.val x.2 y.1.val).Nonempty :=
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, h⟩⟩
        have hi := P.return_index_exists hH x.1.property y.1.property ha x.2 hp
        simpa only [hI, Finset.not_nonempty_empty] using hi
      exact hempty.trans (hcy q hv).symm
    · by_contra h
      have hq : lineStep (P.flag x.1.val q) (x.2 q) (P.flag y.1.val q) (y.2 q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp ht q (Finset.mem_univ _)
      simp [flag, primeFlags, hu, hv, lineStep, h] at hq

/-- The common divisor determines which row of the terminal memory block
contains a given live storage move. -/
theorem liveStore_block {m : ℕ} {x y : P.Space} (h : P.liveStorePair m x y) :
    let r := (x.1, divisor x.1.val y.1.val)
    r ∈ P.storeRows ∧ P.rowColLive y.2 r y.1 ∧ P.rowState y.2 r = x := by
  intro r
  obtain ⟨_, _, ha, hraw, hx, hy, _, hret, hmatch, hsame⟩ := h
  refine ⟨P.mem_storeRows.mpr (P.admissible_divisor x.1.property ha).2,
    ⟨rfl, ha, hraw, hy, hret, hmatch⟩, Prod.ext rfl ?_⟩
  funext q
  change (if q.val ∣ departing x.1.val y.1.val then none else y.2 q) = x.2 q
  by_cases hq : q.val ∣ departing x.1.val y.1.val
  · rw [if_pos hq]
    exact (hx q (hq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))).symm
  · rw [if_neg hq]
    exact (hsame q hq).symm

/-- A row that meets a column determines its terminal memory from its source
and divisor. This gives the row multiplicity in (C.5). -/
theorem terminal_memory_eq {n n' : P.Memory} {r : ↥P.states × ℕ} {v v' : P.states}
    (hH : 4 ≤ P.H) (h : P.rowColLive n r v) (h' : P.rowColLive n' r v')
    (hsrc : P.rowState n r = P.rowState n' r) : n = n' := by
  have hd := P.rowColLive_data hH h
  have hd' := P.rowColLive_data hH h'
  have hb : r.1.val.2 / r.2 ≠ 0 := fun hz => by
    have he := hd.hu_eq
    rw [hz, zero_mul] at he
    exact (P.state_props r.1.property).2.1 he
  funext q
  by_cases hq : q.val ∣ r.1.val.2 / r.2
  · have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out, hq, hb⟩
    have hline := (hd.hlines q.val hmem).1.trans (hd'.hlines q.val hmem).1.symm
    simpa only [atPrime, q.property, dite_true] using hline
  · have he := congrArg (fun x : P.Space => x.2 q) hsrc
    simpa only [rowState, nMinus, hq, if_false] using he

/-- Discarding rows with no live column makes the source multiplicity at most the
number of possible shared divisors. -/
def incidentRows (x : P.Space) : Finset (P.Memory × (↥P.states × ℕ)) :=
  (Finset.univ ×ˢ P.storeRows).filter fun nr =>
    P.rowState nr.1 nr.2 = x ∧ ∃ v : P.states, P.rowColLive nr.1 nr.2 v

theorem incidentRows_card (x : P.Space) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) :
    (P.incidentRows x).card ≤ P.slotNumber := by
  let f : P.Memory × (↥P.states × ℕ) → ℕ := fun nr => nr.2.2
  have hmaps : Set.MapsTo f (P.incidentRows x : Set _) (P.cofactors x.1.val.2 : Set _) := by
    intro nr hnr
    simp only [Finset.mem_coe, incidentRows, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hnr
    obtain ⟨hrow, hsrc, _⟩ := hnr
    have hc := P.mem_storeRows.mp hrow
    have he : nr.2.1 = x.1 := congrArg Prod.fst hsrc
    exact Finset.mem_coe.mpr (by simpa only [f, he] using hc)
  have hinj : Set.InjOn f (P.incidentRows x : Set _) := by
    rintro ⟨n, r⟩ h₁ ⟨n', r'⟩ h₂ he
    simp only [Finset.mem_coe, incidentRows, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨_, hs, v, hv⟩ := h₁
    obtain ⟨_, hs', v', hv'⟩ := h₂
    have hs_eq : P.rowState n r = P.rowState n' r' := hs.trans hs'.symm
    have hr : r = r' := Prod.ext (Prod.ext_iff.mp hs_eq).1 he
    subst r'
    exact Prod.ext (P.terminal_memory_eq hH hv hv' hs_eq) rfl
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (P.cofactors_card hH hJ x.1.property)

/-- The number of neighbors of each column, summed over the neighbors of a row,
is the number of pairs in its Gram row. -/
theorem gramPairs_card_sum (n : P.Memory) (r : ↥P.states × ℕ) :
    ((P.gramPairs n r).card : ℝ) =
      ∑ v : P.states, if P.rowColLive n r v then
        ((P.storeRows.filter fun r' => P.rowColLive n r' v).card : ℝ) else 0 := by
  classical
  unfold gramPairs
  rw [← Finset.sum_boole, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : P.rowColLive n r v <;> simp [hv]

/-- Equation (C.6). Each column sum uses Cauchy--Schwarz on the incident rows.
Reordering the two sums then gives exactly the Gram row count. -/
theorem store_block_energy (n : P.Memory) (B : ℝ)
    (hB : ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ B)
    (x : ↥P.states × ℕ → ℝ) :
    ∑ v : P.states, (∑ r ∈ P.storeRows.filter (fun r => P.rowColLive n r v), x r) ^ 2 ≤
      B * ∑ r ∈ P.storeRows, (x r) ^ 2 := by
  classical
  let col := fun v : P.states => P.storeRows.filter fun r => P.rowColLive n r v
  calc
    _ ≤ ∑ v : P.states, ((col v).card : ℝ) * ∑ r ∈ col v, (x r) ^ 2 := by
        exact Finset.sum_le_sum fun v _ => sq_sum_le_card_mul_sum_sq
    _ = ∑ r ∈ P.storeRows, (x r) ^ 2 * ((P.gramPairs n r).card : ℝ) := by
        change (∑ v : P.states, ((col v).card : ℝ) * ∑ r ∈ col v, (x r) ^ 2) = _
        simp only [col, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [P.gramPairs_card_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : P.rowColLive n r v <;> simp [h, mul_comm]
    _ ≤ ∑ r ∈ P.storeRows, (x r) ^ 2 * B :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hB r hr) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Dual form of the energy estimate, for the bilinear pairing of a block. -/
theorem store_block_pairing (n : P.Memory) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ B)
    (x : ↥P.states × ℕ → ℝ) (y : P.states → ℝ) :
    ∑ v : P.states, (∑ r ∈ P.storeRows.filter (fun r => P.rowColLive n r v), x r) * y v ≤
      Real.sqrt B * Real.sqrt (∑ r ∈ P.storeRows, (x r) ^ 2) * Real.sqrt (∑ v, (y v) ^ 2) := by
  classical
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_
  rw [← Real.sqrt_mul hB₀]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (P.store_block_energy n B hB x))
    (Real.sqrt_nonneg _)

/-- Total energy of row copies, allowing only copies with a live column. -/
theorem incident_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (f : P.Space → ℝ) :
    ∑ n : P.Memory, ∑ r ∈ P.storeRows,
        (if ∃ v : P.states, P.rowColLive n r v then f (P.rowState n r) else 0) ^ 2 ≤
      P.slotNumber * ∑ x, (f x) ^ 2 := by
  classical
  let S := (Finset.univ ×ˢ P.storeRows).filter fun nr : P.Memory × (↥P.states × ℕ) =>
    ∃ v : P.states, P.rowColLive nr.1 nr.2 v
  let src := fun nr : P.Memory × (↥P.states × ℕ) => P.rowState nr.1 nr.2
  have hfib : ∀ x, S.filter (fun nr => src nr = x) = P.incidentRows x := by
    intro x
    ext nr
    simp [S, src, incidentRows, and_assoc, and_left_comm, and_comm]
  have he : (∑ n : P.Memory, ∑ r ∈ P.storeRows,
        (if ∃ v : P.states, P.rowColLive n r v then f (P.rowState n r) else 0) ^ 2) =
      ∑ nr ∈ S, (f (src nr)) ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp [src]
  rw [he, ← Finset.sum_fiberwise' S src (fun x => (f x) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hfib, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.incidentRows_card x hH hJ) (sq_nonneg _)

/-- Every move counted from a source contributes to its unique row in the
column's terminal memory. -/
theorem store_column_le (m : ℕ) (y : P.Space) (f : P.Space → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ Finset.univ.filter (fun x => P.liveStorePair m x y), f x ≤
      ∑ r ∈ P.storeRows.filter (fun r => P.rowColLive y.2 r y.1), f (P.rowState y.2 r) := by
  classical
  let e := fun x : P.Space => (x.1, divisor x.1.val y.1.val)
  have hh (x : P.Space) (h : x ∈ Finset.univ.filter (fun x => P.liveStorePair m x y)) :=
    P.liveStore_block (Finset.mem_filter.mp h).2
  apply Finset.sum_le_sum_of_injOn e
  · intro x hx x' hx' he
    exact (hh x hx).2.2.symm.trans ((congrArg (P.rowState y.2) he).trans (hh x' hx').2.2)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨(hh x hx).1, (hh x hx).2.1⟩
  · intro x hx
    exact le_of_eq (congrArg f (hh x hx).2.2.symm)
  · intro r _ _
    exact hf _

/-- Global squared incidence estimate for the directed storage moves. -/
theorem store_global_energy (m : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ n : P.Memory, (P.support n).card ≤ m →
      ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ B)
    (f : P.Space → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ y : P.Space, (∑ x ∈ Finset.univ.filter (fun x => P.liveStorePair m x y), f x) ^ 2 ≤
      B * (P.slotNumber : ℝ) * ∑ x, (f x) ^ 2 := by
  classical
  let a := fun (n : P.Memory) (r : ↥P.states × ℕ) =>
    if ∃ v : P.states, P.rowColLive n r v then f (P.rowState n r) else 0
  have hblock (n : P.Memory) :
      ∑ v : P.states, (∑ x ∈ Finset.univ.filter (fun x => P.liveStorePair m x (v,n)), f x) ^ 2 ≤
        B * ∑ r ∈ P.storeRows, (a n r) ^ 2 := by
    by_cases hn : (P.support n).card ≤ m
    · refine (Finset.sum_le_sum fun v _ => ?_).trans (P.store_block_energy n B (hB n hn) (a n))
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x)
      refine (P.store_column_le m (v,n) f hf).trans_eq ?_
      apply Finset.sum_congr rfl
      intro r hr
      dsimp only [a]
      exact (if_pos ⟨v, (Finset.mem_filter.mp hr).2⟩).symm
    · have he (v : P.states) : Finset.univ.filter (fun x => P.liveStorePair m x (v,n)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun x _ h => hn h.2.1
      simp only [he, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact mul_nonneg hB₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun n _ => hblock n).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.incident_energy hH hJ f) hB₀

/-- Equation (C.3) together with (C.5) and (C.6). The entry hypothesis is
the pointwise change from the weighted kernel to counting measure. -/
theorem store_weighted_bound (m : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    {B c : ℝ} (hB₀ : 0 ≤ B) (hc : 0 ≤ c)
    (hB : ∀ n : P.Memory, (P.support n).card ≤ m →
      ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ B)
    (K : P.Space → P.Space → ℂ)
    (hoff : ∀ x y, ¬ P.liveStorePair m x y → K x y = 0)
    (hentry : ∀ x y, P.liveStorePair m x y → P.weight x * ‖K x y‖ ≤
        c * Real.sqrt (P.weight x) * Real.sqrt (P.weight y)) :
    weightedBound P.weight K (c * Real.sqrt (B * (P.slotNumber : ℝ))) := by
  classical
  intro f g
  let F := fun x => Real.sqrt (P.weight x) * ‖f x‖
  let G := fun x => Real.sqrt (P.weight x) * ‖g x‖
  let col := fun y => Finset.univ.filter (fun x => P.liveStorePair m x y)
  let U := fun y => ∑ x ∈ col y, F x
  have hF : ∀ x, 0 ≤ F x := fun x => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hE (z : P.Space → ℂ) :
      ∑ x, (Real.sqrt (P.weight x) * ‖z x‖) ^ 2 = energy P.weight z := by
    simp only [energy, mul_pow, Real.sq_sqrt (P.weight_nonneg _)]
  have hentry' (x y : P.Space) : P.weight x * ‖f x‖ * ‖K x y * g y‖ ≤
      if P.liveStorePair m x y then c * F x * G y else 0 := by
    by_cases h : P.liveStorePair m x y
    · rw [if_pos h, norm_mul]
      calc _ = (P.weight x * ‖K x y‖) * (‖f x‖ * ‖g y‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (hentry x y h)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by dsimp [F, G]; ring)
    · simp [h, hoff x y h]
  have hpair : ‖pairing P.weight f (matVec K g)‖ ≤
      ∑ x : P.Space, ∑ y : P.Space, if P.liveStorePair m x y then c * F x * G y else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    calc ‖(P.weight x : ℂ) * (star (f x) * matVec K g x)‖ =
        (P.weight x * ‖f x‖) * ‖matVec K g x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.weight_nonneg x),
            norm_mul, norm_star, mul_assoc]
      _ ≤ (P.weight x * ‖f x‖) * ∑ y, ‖K x y * g y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (P.weight_nonneg x) (norm_nonneg _))
      _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => hentry' x y
  rw [Finset.sum_comm] at hpair
  have heq (y : P.Space) :
      (∑ x : P.Space, if P.liveStorePair m x y then c * F x * G y else 0) = c * (U y * G y) := by
    rw [← Finset.sum_filter]
    dsimp only [U, col]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [heq] at hpair
  rw [← Finset.mul_sum] at hpair
  have hglobal := P.store_global_energy m hH hJ hB₀ hB F hF
  change ∑ y, (U y) ^ 2 ≤ B * (P.slotNumber : ℝ) * ∑ x, (F x) ^ 2 at hglobal
  have hh := (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ U G).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hglobal) (Real.sqrt_nonneg _))
  refine hpair.trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq ?_)
  have hBs : 0 ≤ B * (P.slotNumber : ℝ) := mul_nonneg hB₀ (by positivity)
  rw [Real.sqrt_mul hBs, show (∑ x, (F x) ^ 2) = energy P.weight f from hE f,
    show (∑ x, (G x) ^ 2) = energy P.weight g from hE g]
  unfold length₂
  ring

private theorem balanced_entry {w z a b A B : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbal : w * a = z * b) (hA : a ≤ A) (hB : b ≤ B) :
    w * a ≤ Real.sqrt (A * B) * Real.sqrt w * Real.sqrt z := by
  have he : (w * a) ^ 2 = w * z * (a * b) := by
    calc (w * a) ^ 2 = (w * a) * (w * a) := sq _
      _ = (w * a) * (z * b) := congrArg ((w * a) * ·) hbal
      _ = _ := by ring
  have hprod := mul_le_mul hA hB hb (ha.trans hA)
  have hsq := he.le.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hw hz))
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg hw ha), Real.sqrt_mul (mul_nonneg hw hz), Real.sqrt_mul hw] at hs
  exact hs.trans_eq (by ring)

/-- Absolute value of a raw entry, with the reciprocal product of all born
primes retained. -/
theorem raw_entry_le (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hJ : P.Jp.card = P.k) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1) (hV : 0 < VV P.lam P.H P.Jp)
    (ha : P.allowed x.1.val y.1.val) :
    ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖ ≤ P.scalarFactor *
      (3 ^ P.k / (P.partProd x.1.val y.1.val (P.Jp \ P.returnIndices x.1.val x.2 y.1.val) : ℝ)) := by
  have hk (u : ℤ) (a b : ℕ) : ‖rawH P.hw P.ψ P.Y u a b‖ ≤ 1 := by
    refine (norm_hw_mul hh a b _).trans ?_
    unfold rawKernel
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ _).1]
      exact (hψ _).2
    · simp
  have ht := P.basic_row_weight hH hJ x.1.property y.1.property ha x.2
  have hsingle := Finset.single_le_sum
    (f := fun t : P.Memory => |P.lineTransition x.1.val x.2 y.1.val t|)
    (fun t _ => abs_nonneg _) (Finset.mem_univ y.2)
  unfold kernelMatrix
  dsimp only
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_real (P.lineTransition _ _ _ _), Real.norm_eq_abs]
    have hfac := (mul_le_mul (P.prefactor_norm ha hD hη hV)
      (hk (frequency x.1.val y.1.val) (y.1.val.2 / x.1.val.2.gcd y.1.val.2)
        (x.1.val.2 / x.1.val.2.gcd y.1.val.2))
      (norm_nonneg _) (P.factor_nonneg hV)).trans_eq (mul_one _)
    exact mul_le_mul hfac (hsingle.trans ht) (abs_nonneg _) (P.factor_nonneg hV)
  · rw [norm_zero]
    exact mul_nonneg (P.factor_nonneg hV) (by positivity)

/-- Pointwise estimate (C.4) for a pure-storage move; applying balance also
covers the reversed move with the two test vectors exchanged. -/
theorem store_raw_entry (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hY : 1 ≤ P.Y) (hJ : P.Jp.card = P.k) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (heven : ∀ t, P.ψ (-t) = P.ψ t) (hh : ∀ a, ‖P.hw a‖ ≤ 1)
    (hV : 0 < VV P.lam P.H P.Jp) (hl : P.liveStorePair m x y) :
    let K := P.kernelMatrix (rawH P.hw P.ψ P.Y) m
    let A := P.scalarFactor * 3 ^ P.k
    P.weight x * ‖K x y‖ ≤ (A / Real.sqrt P.Y) * Real.sqrt (P.weight x) * Real.sqrt (P.weight y) := by
  intro K A
  obtain ⟨_, _, ha, _, _, _, hx, hy, _, _⟩ := hl
  have hfw := P.raw_entry_le m x y hH hD hJ hη hψ hh hV ha
  have hrev := P.raw_entry_le m y x hH hD hJ hη hψ hh hV (P.allowed_symm ha)
  have hinc : P.partProd x.1.val y.1.val P.Jp = incoming x.1.val y.1.val :=
    (factors_spec (Finset.mem_filter.mp ha.2.1).2).2.symm
  rw [hx, Finset.sdiff_empty, hinc] at hfw
  simp only [hy, Finset.sdiff_self, partProd, Finset.prod_empty, Nat.cast_one, div_one] at hrev
  have haY : P.Y ≤ incoming x.1.val y.1.val :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ha.2.1).1).1
  have hYpos : (0 : ℝ) < P.Y := by exact_mod_cast hY
  have hf : ‖K x y‖ ≤ A / (P.Y : ℝ) := by
    refine hfw.trans ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_left (mul_nonneg (P.factor_nonneg hV) (by positivity)) hYpos
      (by exact_mod_cast haY)
  have hA : 0 ≤ A := mul_nonneg (P.factor_nonneg hV) (by positivity)
  have h := balanced_entry (P.weight_nonneg x) (P.weight_nonneg y) (norm_nonneg (K x y))
    (norm_nonneg (K y x)) (P.kernel_balance (rawH_symm P.hw heven P.Y) m x y) hf hrev
  have heq : A / (P.Y : ℝ) * A = A ^ 2 / (P.Y : ℝ) := by ring
  rwa [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hA] at h

/-- Proposition C.1 for storage, including entrywise factors of modulus at
most one. The dependence on the number of slots is explicit. -/
theorem store_raw_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hY : 1 ≤ P.Y) (hJ : P.Jp.card = P.k) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (heven : ∀ t, P.ψ (-t) = P.ψ t) (hh : ∀ a, ‖P.hw a‖ ≤ 1)
    (hv : ∀ i ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H i) {C : ℝ} (hC : 0 ≤ C)
    (hgram : ∀ n : P.Memory, (P.support n).card ≤ m →
      ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ C * (P.Y : ℝ))
    (K : P.Space → P.Space → ℂ)
    (hoff : ∀ x y, ¬ P.liveStorePair m x y → K x y = 0)
    (hon : ∀ x y, P.liveStorePair m x y →
      ‖K x y‖ ≤ ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖) :
    weightedBound P.weight K ((90 : ℝ) ^ P.k * Real.sqrt C / Real.sqrt P.slotNumber) := by
  have hV₀ := VV_lower hJ hv
  have hV : 0 < VV P.lam P.H P.Jp := lt_of_lt_of_le (by positivity) hV₀
  have hVinv : (1 / VV P.lam P.H P.Jp : ℝ) ≤ (30 : ℝ) ^ P.k := by
    simpa only [one_div, inv_pow, inv_inv] using inv_anti₀ (by positivity : (0 : ℝ) < (1/30 : ℝ) ^ P.k) hV₀
  have hYpos : (0 : ℝ) < P.Y := by exact_mod_cast hY
  have hNpos : (0 : ℝ) < P.slotNumber := by unfold slotNumber; positivity
  have hc : 0 ≤ P.scalarFactor * 3 ^ P.k / Real.sqrt P.Y :=
    div_nonneg (mul_nonneg (P.factor_nonneg hV) (by positivity)) (Real.sqrt_nonneg _)
  have hb := P.store_weighted_bound m hH hJ (mul_nonneg hC hYpos.le) hc hgram K hoff
    (fun x y h => (mul_le_mul_of_nonneg_left (hon x y h) (P.weight_nonneg x)).trans
      (P.store_raw_entry m x y hH hD hY hJ hη hψ heven hh hV h))
  intro f g
  refine (hb f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (mul_nonneg hC hYpos.le), Real.sqrt_mul hC]
  have hs : Real.sqrt (P.slotNumber : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hsY : Real.sqrt (P.Y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hYpos).ne'
  calc
    _ = (1 / VV P.lam P.H P.Jp) * (3 : ℝ) ^ P.k * Real.sqrt C / Real.sqrt P.slotNumber := by
      unfold scalarFactor
      have alg (u v w z a c : ℝ) (hu : u ≠ 0) (hv' : v ≠ 0) (hw : w ≠ 0)
          (hz : z = u ^ 2) : (1 / (z * v) * a / w) * ((c * w) * u) = (1 / v) * a * c / u := by
        subst z
        field_simp [hu, hv', hw] <;> ring
      exact alg _ _ _ _ _ _ hs hV.ne' hsY (Real.sq_sqrt hNpos.le).symm
    _ ≤ (30 : ℝ) ^ P.k * 3 ^ P.k * Real.sqrt C / Real.sqrt P.slotNumber := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

private theorem dominated_by_nonnegative {K : P.Space → P.Space → ℂ} {A : P.Space → P.Space → ℝ}
    {B : ℝ} (h : weightedBound P.weight (fun x y => (A x y : ℂ)) B)
    (hk : ∀ x y, ‖K x y‖ ≤ A x y) : weightedBound P.weight K B := by
  classical
  intro f g
  let F := fun x : P.Space => (‖f x‖ : ℂ)
  let G := fun y : P.Space => (‖g y‖ : ℂ)
  let R := ∑ x : P.Space, ∑ y : P.Space, P.weight x * (‖f x‖ * A x y * ‖g y‖)
  have hr : 0 ≤ R := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (P.weight_nonneg x) (mul_nonneg (mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (hk x y))) (norm_nonneg _))
  have hle : ‖pairing P.weight f (matVec K g)‖ ≤ R := by
    rw [pairing_double_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun y _ => ?_))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.weight_nonneg x), norm_star]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk x y) (norm_nonneg _)) (norm_nonneg _))
      (P.weight_nonneg x)
  have he : pairing P.weight F (matVec (fun x y => (A x y : ℂ)) G) = (R : ℂ) := by
    rw [pairing_double_sum]
    simp only [R, F, G, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply]
  have hbound := h F G
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hbound
  have hlen (z : P.Space → ℂ) : length₂ P.weight (fun t => (‖z t‖ : ℂ)) = length₂ P.weight z := by
    simp only [length₂, energy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hle.trans (by simpa only [F, G, hlen] using hbound)

/-- Retrieval is governed by the transpose of the positive storage envelope
after changing to the weighted pairing. -/
theorem retrieve_raw_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hY : 1 ≤ P.Y) (hJ : P.Jp.card = P.k) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (heven : ∀ t, P.ψ (-t) = P.ψ t) (hh : ∀ a, ‖P.hw a‖ ≤ 1)
    (hv : ∀ i ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H i) {C : ℝ} (hC : 0 ≤ C)
    (hgram : ∀ n : P.Memory, (P.support n).card ≤ m →
      ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ C * (P.Y : ℝ))
    (K : P.Space → P.Space → ℂ)
    (hoff : ∀ x y, ¬ P.liveStorePair m y x → K x y = 0)
    (hon : ∀ x y, P.liveStorePair m y x →
      ‖K x y‖ ≤ ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖) :
    weightedBound P.weight K ((90 : ℝ) ^ P.k * Real.sqrt C / Real.sqrt P.slotNumber) := by
  classical
  let M := P.kernelMatrix (rawH P.hw P.ψ P.Y) m
  let S := fun x y => if P.liveStorePair m x y then ‖M x y‖ else 0
  let T := fun x y => if P.liveStorePair m y x then ‖M x y‖ else 0
  have hs := P.store_raw_bound m hH hD hY hJ hη hψ heven hh hv hC hgram (fun x y => (S x y : ℂ))
    (fun x y h => by simp [S, h]) (fun x y h => by simp [S, h, M])
  refine P.dominated_by_nonnegative (A := T) (ChowlaRMC.bound_transpose hs ?_) ?_
  · intro x y
    by_cases h : P.liveStorePair m y x
    · simp only [S, T, h, if_true, Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply]
      exact_mod_cast P.kernel_balance (rawH_symm P.hw heven P.Y) m x y
    · simp [S, T, h]
  · intro x y
    by_cases h : P.liveStorePair m y x
    · simpa only [T, h, if_true] using hon x y h
    · simp [T, h, hoff x y h]

end

end KcThm26.CM.KcShiftSharp.SMP
