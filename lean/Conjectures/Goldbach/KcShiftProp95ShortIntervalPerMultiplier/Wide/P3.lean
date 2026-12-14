import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.P2

/-! Block B-Min-A, part 3: forked from ChowlaRelativeMomentContraction. -/

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem block_edge {m : ℕ} {x y : P.Space} {j : P.Block} (hH : 4 ≤ P.H)
    (hx : j ∈ P.slots m x) (hy : j ∈ P.slots m y)
    (hcop : Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1)) :
    P.allowed x.1.val y.1.val ∧ j = P.blockIndex (divisor x.1.val y.1.val) x := by
  have hx' := P.in_block_facts (m := m) (x := x) (j := j) hx hH
  have hy' := P.in_block_facts (m := m) (x := y) (j := j) hy hH
  have hd : divisor x.1.val y.1.val = j.1 := by
    unfold divisor
    calc x.1.val.2.gcd y.1.val.2 =
            (x.1.val.2 / j.1 * j.1).gcd (y.1.val.2 / j.1 * j.1) := by
              rw [Nat.div_mul_cancel hx'.1, Nat.div_mul_cancel hy'.1]
      _ = j.1 := by rw [Nat.gcd_mul_right, hcop.gcd_eq_one]; simp
  have hf := (P.mem_slot (m := m) (x := x) (j := j)).mp hx
  have hg := (P.mem_slot (m := m) (x := y) (j := j)).mp hy
  have hdet := (P.residueClass_eq (P.state_props x.1.property).2.2.1 (P.state_props y.1.property).2.2.1).mp
    (hf.2.2.2.1.trans hg.2.2.2.1.symm)
  refine ⟨?_, ?_⟩
  · change x.1.val.2 / divisor x.1.val y.1.val ∈ P.active ∧ _ / divisor x.1.val y.1.val ∈ P.active ∧ _
    have he := hd
    change x.1.val.2.gcd y.1.val.2 = j.1 at he
    simp only [hd, he]
    exact ⟨(Finset.mem_filter.mp hx'.2.2.1).1, (Finset.mem_filter.mp hy'.2.2.1).1,
      hx'.2.2.2.2.1, hx'.2.2.2.2.2.1, hdet⟩
  · rw [hd]
    exact Prod.ext rfl (Prod.ext hf.2.2.2.1.symm hf.2.2.2.2.symm)

set_option maxHeartbeats 1800000 in
theorem common_slot {m : ℕ} {x y : P.Space} (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) (ha : P.allowed x.1.val y.1.val) :
    let j := P.blockIndex (divisor x.1.val y.1.val) x
    j ∈ P.slots m x ∧ j ∈ P.slots m y := by
  let d := divisor x.1.val y.1.val
  have hc := P.admissible_divisor x.1.property ha
  have hc' := P.admissible_divisor y.1.property (P.allowed_symm ha)
  have hh := (P.residueClass_eq (P.state_props x.1.property).2.2.1
    (P.state_props y.1.property).2.2.1).mpr ha.2.2.2.2
  exact ⟨(P.mem_slot (m := m) (x := x) (j := P.blockIndex d x)).mpr ⟨hx, hx', hc.2, rfl, rfl⟩,
    (P.mem_slot (m := m) (x := y) (j := P.blockIndex d x)).mpr ⟨hxy ▸ hx, hy', by change d ∈ P.cofactors y.1.val.2; simpa [d, divisor, Nat.gcd_comm] using hc'.2, hh.symm, hxy.symm⟩⟩

set_option maxHeartbeats 1800000 in
theorem slot_entry {m : ℕ} {x y : P.Space} (hH : 4 ≤ P.H) (hV : 0 < VV P.lam P.H P.Jp)
    (ha : P.allowed x.1.val y.1.val) (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) :
    let d := divisor x.1.val y.1.val
    let j := P.blockIndex d x
    (((P.Jn + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.matrix m x y =
      (Real.sqrt (P.weight x) : ℂ) * (Real.sqrt (P.weight y) : ℂ) * P.blockKernel j x y := by
  let d := divisor x.1.val y.1.val
  dsimp only
  let a := incoming x.1.val y.1.val
  let b := departing x.1.val y.1.val
  let V := VV P.lam P.H P.Jp
  let S := P.κ * P.memoryMass x.2 * primeMass d
  have hm (z : P.Memory) : 0 ≤ P.memoryMass z := by
    exact Finset.prod_nonneg (fun q _ => by split <;> first | exact zero_le_one | exact atom_nonneg)
  have hS : 0 ≤ S := by
    unfold S
    apply mul_nonneg _ (primeMass_pos _).le
    exact mul_nonneg (by unfold κ; positivity) (hm _)
  have hcommon := P.common_slot hxy hx hx' hy' ha
  have hinx := P.in_block_facts (m := m) (x := x) (j := P.blockIndex d x) hcommon.1 hH
  have hiny := P.in_block_facts (m := m) (x := y) (j := P.blockIndex d x) hcommon.2 hH
  have hab := P.allowed_arithmetic hH x.1.property y.1.property ha
  have hbd : Nat.Coprime b d := (Finset.mem_filter.mp hinx.2.2.1).2
  have had : Nat.Coprime a d := (Finset.mem_filter.mp hiny.2.2.1).2
  have hba : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  have hwx : P.weight x = S * primeMass b := by
    rw [show P.weight x = P.κ * P.memoryMass x.2 * primeMass x.1.val.2 from P.coherent_weight _ _ hx',
      hab.2.2.2.2, primeMass_mul hbd]
    unfold S
    ring
  have hwy : P.weight y = S * primeMass a := by
    rw [show P.weight y = P.κ * P.memoryMass y.2 * primeMass y.1.val.2 from P.coherent_weight _ _ hy',
      ← hxy, hab.2.2.2.1, primeMass_mul had]
    unfold S
    ring
  have hh := symmetrize_mass hS (primeMass_pos a).le (primeMass_pos b).le hV.le
  rw [← hwx, ← hwy, ← mwt_eq_primeMass, ← mwt_eq_primeMass] at hh
  have hl : P.lineTransition x.1.val x.2 y.1.val y.2 = primeMass a := by
    rw [← hxy]
    exact P.diagonal_transition hH x.1.property y.1.property ha hx' (hxy ▸ hy')
  let N : ℝ := ((P.Jn : ℝ) + 1) ^ P.k
  have hN : N ≠ 0 := by unfold N; positivity
  have hN' : (((P.Jn + 1) ^ P.k : ℕ) : ℂ) = (N : ℂ) := by unfold N; push_cast; rfl
  have he : P.matrix m x y = P.edge x.1.val y.1.val * (primeMass a : ℂ) := by
    simp only [matrix, restricted, hx, hxy ▸ hx, and_self, ite_true, transfer, projectedEdge, ha, hl]
  have hc : Real.sqrt (P.weight x) * Real.sqrt (P.weight y) *
      Real.sqrt (mwt P.lam P.H P.Jp a * mwt P.lam P.H P.Jp b) = P.weight x * primeMass a / V := by
    simpa only [← hwx] using hh
  have hwd : P.ew.w (x.1.val.1, x.1.val.2 / d * d) (y.1.val.1, y.1.val.2 / d * d) =
      P.ew.w x.1.val y.1.val := by
    have h1 : d ∣ x.1.val.2 := hinx.1
    have h2 : d ∣ y.1.val.2 := hiny.1
    rw [Nat.div_mul_cancel h1, Nat.div_mul_cancel h2]
  let G : ℂ := (((P.D : ℝ) / d : ℝ) : ℂ) * (P.η (a / (P.Y : ℝ)) : ℂ) * (P.η (b / (P.Y : ℝ)) : ℂ) *
    (P.ew.w x.1.val y.1.val : ℂ) * Hrel P.ψ P.level P.Y ((-det x.1.val.1 y.1.val.1) / (d : ℤ)) a b
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hs := congrArg (fun t : ℝ => (t : ℂ)) hc
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at hs
  have hedge : P.edge x.1.val y.1.val = 1 / ((N : ℂ) * (V : ℂ)) * G := by
    dsimp only [edge, G, N, V, d, a, b, divisor, incoming, departing]
    push_cast
    ring
  have hblock : P.blockKernel (P.blockIndex d x) x y =
      (Real.sqrt (mwt P.lam P.H P.Jp a * mwt P.lam P.H P.Jp b) : ℂ) * G := by
    dsimp only [blockKernel, wUnlinkKernel, unlinkKernel, blockIndex, blockCoords]
    have hba' : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := hba
    rw [ite_eq_left hba', hwd]
    dsimp only [G, a, b, d, divisor, incoming, departing, level]
    push_cast
    ring
  rw [he, hN', hedge]
  change _ = _ * P.blockKernel (P.blockIndex d x) x y
  rw [hblock]
  calc _ = ((P.weight x : ℂ) * (primeMass a : ℂ) / (V : ℂ)) * G := by
         simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
         linear_combination (P.weight x : ℂ) * (primeMass a : ℂ) * (V : ℂ)⁻¹ * G * mul_inv_cancel₀ hNc
    _ = _ := by rw [← hs]; ring

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical


namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def diagMatrix (m : ℕ) (x y : P.Space) := if x.2 = y.2 then P.matrix m x y else 0

set_option maxHeartbeats 1800000 in
theorem cover_entry (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H) (hV : 0 < VV P.lam P.H P.Jp) :
    (((P.Jn + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.diagMatrix m x y =
      ∑ j ∈ allBlocks (P.slots m), coveredValue P.weight (P.slots m) P.blockKernel j x y := by
  unfold coveredValue
  let d := divisor x.1.val y.1.val
  let j₀ := P.blockIndex d x
  have hh : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  rw [Finset.sum_eq_single j₀]
  · by_cases hboth : j₀ ∈ P.slots m x ∧ j₀ ∈ P.slots m y
    · obtain ⟨hx, hy⟩ := hboth
      have hx' := (P.mem_slot (m := m) (x := x) (j := j₀)).mp hx
      have hy' := (P.mem_slot (m := m) (x := y) (j := j₀)).mp hy
      have hxy : x.2 = y.2 := hx'.2.2.2.2.trans hy'.2.2.2.2.symm
      have hA := (P.block_edge (m := m) (x := x) (y := y) (j := j₀) hH hx hy hh).1
      rw [ite_eq_left (And.intro hx hy), diagMatrix, ite_eq_left hxy]
      exact P.slot_entry hH hV hA hxy hx'.1 hx'.2.1 hy'.2.1
    · rw [ite_eq_right hboth]
      suffices P.diagMatrix m x y = 0 by rw [this, mul_zero]
      by_cases hxy : x.2 = y.2
      · rw [diagMatrix, ite_eq_left hxy]
        by_cases ha : P.allowed x.1.val y.1.val
        · by_cases hx : (P.support x.2).card ≤ m
          · have hinc : ¬P.coherent x.1.val x.2 ∨ ¬P.coherent y.1.val x.2 := by
              by_contra! hg
              exact hboth (P.common_slot hxy hx hg.1 (hxy ▸ hg.2) ha)
            have hz := P.diagonal_incoherent hinc
            have ht : P.lineTransition x.1.val x.2 y.1.val y.2 = 0 := by rwa [← hxy]
            simp [matrix, restricted, transfer, ht]
          · simp [matrix, restricted, hx]
        · simp [matrix, restricted, transfer, projectedEdge, ha]
      · simp [diagMatrix, hxy]
  · intro j _ hne
    by_cases hboth : j ∈ P.slots m x ∧ j ∈ P.slots m y
    · rw [ite_eq_left hboth]
      have hc : ¬Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1) :=
        fun h => hne (P.block_edge (m := m) (x := x) (y := y) (j := j) hH hboth.1 hboth.2 h).2
      simp [blockKernel, blockCoords, wUnlinkKernel, unlinkKernel, hc]
    · exact ite_eq_right hboth
  · intro hmiss
    exact ite_eq_right (fun h => hmiss (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h.1⟩))

set_option maxHeartbeats 1800000 in
theorem global_unlinked_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hJ : P.Jp.card = P.k)
    (hV : 0 < VV P.lam P.H P.Jp) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (KSC.wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (P.wUnlinkKernel d) B) :
    weightedBound P.weight (P.diagMatrix m) B := by
  exact cover_by_values (ι := P.Space) (β := P.Block) (N := (P.Jn + 1) ^ P.k)
    P.weight P.weight_nonneg (P.slots m) (P.diagMatrix m) P.blockKernel
    (pow_pos (Nat.succ_pos _) _) hB (fun x => P.block_degree m x hH hJ)
    (P.assembled_block_bound m hH hD hB h) (fun x y => P.cover_entry m x y hH hV)

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def slotNumber := (P.Jn + 1) ^ P.k

def scalarFactor := 1 / ((P.slotNumber : ℝ) * VV P.lam P.H P.Jp)

def physicalRow (K : ℤ → ℕ → ℕ → ℂ) (u : Vertex) (z : P.Memory) (v : Vertex) : ℝ :=
  ‖K (frequency u v) (incoming u v) (departing u v)‖ * P.rowMass u z v

theorem factor_nonneg (hV : 0 < VV P.lam P.H P.Jp) : 0 ≤ P.scalarFactor := by unfold scalarFactor; positivity

theorem prefactor_norm {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.lam P.H P.Jp) :
    ‖(P.prefactor u v : ℂ)‖ ≤ P.scalarFactor := by
  let d := u.2.gcd v.2
  have hn : 0 < (d : ℝ) := by exact_mod_cast hD.trans ha.2.2.1
  have hratio : (P.D : ℝ) / d ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast ha.2.2.1)
  have he : P.prefactor u v = P.scalarFactor * ((P.D / (d : ℝ)) *
      P.η (incoming u v / (P.Y : ℝ)) * P.η (departing u v / (P.Y : ℝ)) * P.ew.w u v) := by
    simp only [prefactor, scalarFactor, slotNumber, incoming, departing, divisor, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow]
    ring
  have h0 := P.factor_nonneg hV
  have hr0 : 0 ≤ (P.D : ℝ) / d := by positivity
  have e1 := hη (incoming u v / (P.Y : ℝ))
  have e2 := hη (departing u v / (P.Y : ℝ))
  have w0 := P.ew.nonneg u v
  have w1 := P.ew.le_one u v
  have hq0 : 0 ≤ (P.D / (d : ℝ)) * P.η (incoming u v / (P.Y : ℝ)) *
      P.η (departing u v / (P.Y : ℝ)) * P.ew.w u v :=
    mul_nonneg (mul_nonneg (mul_nonneg hr0 e1.1) e2.1) w0
  have hq1 : (P.D / (d : ℝ)) * P.η (incoming u v / (P.Y : ℝ)) *
      P.η (departing u v / (P.Y : ℝ)) * P.ew.w u v ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hratio e1.1 e1.2) e2.1 e2.2) w0 w1
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hq0)]
  calc _ ≤ P.scalarFactor * 1 := mul_le_mul_of_nonneg_left hq1 h0
    _ = _ := mul_one _

set_option maxHeartbeats 1800000 in
theorem row_compression (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (Q : Vertex → Prop)
    (hD : 1 ≤ P.D) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.lam P.H P.Jp) :
    (∑ y, if Q y.1.val then ‖P.kernelMatrix K m x y‖ else 0) ≤
      P.scalarFactor * ∑ v ∈ P.states.filter (fun v => P.allowed x.1.val v ∧ Q v),
        P.physicalRow K x.1.val x.2 v := by
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  rw [← Finset.sum_coe_sort P.states (fun v => if P.allowed x.1.val v ∧ Q v then P.physicalRow K x.1.val x.2 v else 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases ha : P.allowed x.1.val v.val <;> by_cases hq : Q v.val
  · rw [ite_eq_left ⟨ha, hq⟩, physicalRow, rowMass, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [ite_eq_left hq]
    by_cases hm : (P.support x.2).card ≤ m ∧ (P.support t).card ≤ m
    · have hp := P.prefactor_norm ha hD hη hV
      rw [Complex.norm_real, Real.norm_eq_abs] at hp
      simp only [kernelMatrix, hm.1, hm.2, ha, and_self, ite_true, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
        (norm_nonneg (K (frequency x.1.val v.val) (incoming x.1.val v.val) (departing x.1.val v.val))))
        (abs_nonneg (P.lineTransition x.1.val x.2 v.val t))
    · have hn : ¬((P.support x.2).card ≤ m ∧ (P.support t).card ≤ m ∧ P.allowed x.1.val v.val) :=
        fun h => hm ⟨h.1, h.2.1⟩
      rw [kernelMatrix, ite_eq_right hn, norm_zero]
      exact mul_nonneg (mul_nonneg (P.factor_nonneg hV) (norm_nonneg _)) (abs_nonneg _)
  · simp [hq]
  · simp [kernelMatrix, ha]
  · simp [hq]

theorem physical_partition (u : Vertex) (z : P.Memory) (q : Finset ℕ → Prop) (f : Vertex → ℝ)
    (hYH : 4 * P.Y ≤ P.H) :
    ∑ v ∈ P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v)), f v =
      ∑ I ∈ P.Jp.powerset.filter q, ∑ T ∈ P.productsOn (P.Jp \ I),
        ∑ v ∈ P.cohort u z I T, f v := by
  let S := P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v))
  have hm (v) (hv : v ∈ S) : P.returnIndices u z v ∈ P.Jp.powerset.filter q :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hv).2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  refine Finset.sum_congr rfl fun I hI => ?_
  let S' := S.filter (fun v => P.returnIndices u z v = I)
  have hm' (v) (hv : v ∈ S') : P.partProd u v (P.Jp \ I) ∈ P.productsOn (P.Jp \ I) :=
    P.part_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 hYH Finset.sdiff_subset
  rw [← Finset.sum_fiberwise_of_maps_to hm' f]
  refine Finset.sum_congr rfl fun T _ => ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [S', S, cohort, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hv, ha, _⟩, hi⟩, ht⟩
    exact ⟨hv, ha, hi, ht⟩
  · rintro ⟨hv, ha, hi, ht⟩
    exact ⟨⟨⟨hv, ha, hi ▸ (Finset.mem_filter.mp hI).2⟩, hi⟩, ht⟩

theorem physical_raw_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hD : 1 ≤ P.D) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (rawKernel P.ψ P.Y) u z v ≤
      ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v := by
  rw [rawTargets, Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have ha := (Finset.mem_filter.mp hv).2.1
  have he : frequency u v = (departing u v : ℤ) - incoming u v ↔ rawDet u v := P.raw_hit_iff ha hD
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  change ‖rawKernel P.ψ P.Y _ _ _‖ * _ ≤ _
  by_cases h : rawDet u v
  · rw [ite_eq_left h, rawKernel, ite_eq_left (he.mpr h), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ _).1]
    exact (mul_le_mul_of_nonneg_right (hψ _).2 hmass).trans_eq (one_mul _)
  · rw [ite_eq_right h, rawKernel, ite_eq_right (he.not.mpr h), norm_zero, zero_mul]

theorem psi_far {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hψ0 : ∀ t, 5 ≤ |t| → P.ψ t = 0) (hn : ¬ P.near u v) :
    P.ψ (((frequency u v : ℤ) : ℝ) / (P.Y : ℝ)) = 0 := by
  apply hψ0
  have hd1 : P.D ≤ u.2.gcd v.2 := ha.2.2.1
  have hd2 : u.2.gcd v.2 < 2 * P.D := ha.2.2.2.1
  have hdv : ((u.2.gcd v.2 : ℕ) : ℤ) ∣ det u.1 v.1 := ha.2.2.2.2
  have hfr : frequency u v * ((u.2.gcd v.2 : ℕ) : ℤ) = -det u.1 v.1 :=
    Int.ediv_mul_cancel (dvd_neg.mpr hdv)
  unfold near at hn
  push_neg at hn
  have hdpos : (0 : ℤ) < ((u.2.gcd v.2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < u.2.gcd v.2)
  have habs : |frequency u v| * ((u.2.gcd v.2 : ℕ) : ℤ) = |det u.1 v.1| := by
    rw [← abs_neg (det u.1 v.1), ← hfr, abs_mul, abs_of_pos hdpos]
  have hd2' : ((u.2.gcd v.2 : ℕ) : ℤ) + 1 ≤ 2 * (P.D : ℤ) := by exact_mod_cast hd2
  have hY' : (1 : ℤ) ≤ (P.Y : ℤ) := by exact_mod_cast hY
  have h1 : 5 * (P.Y : ℤ) * ((u.2.gcd v.2 : ℕ) : ℤ) < |frequency u v| * ((u.2.gcd v.2 : ℕ) : ℤ) := by
    rw [habs]; nlinarith
  have h2 : 5 * (P.Y : ℤ) < |frequency u v| := lt_of_mul_lt_mul_right h1 hdpos.le
  have hYr : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast (by omega : 0 < P.Y)
  rw [abs_div, abs_of_pos hYr, le_div_iff₀ hYr]
  have h3 : ((5 * (P.Y : ℤ) : ℤ) : ℝ) ≤ ((|frequency u v| : ℤ) : ℝ) := by exact_mod_cast h2.le
  push_cast at h3
  linarith

theorem physical_major_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hY : 1 ≤ P.Y) (hP : 1 ≤ P.level)
    (hψ0 : ∀ t, 5 ≤ |t| → P.ψ t = 0) (hD : 1 ≤ P.D) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (majorKernel P.ψ P.level P.Y) u z v ≤
      (16 * P.level ^ 3 / P.Y) * ∑ v ∈ (P.cohort u z I T).filter (P.near u), P.rowMass u z v := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  split_ifs with hn
  · exact mul_le_mul_of_nonneg_right
      (major_kernel_bound hψ hP hY _ _ _) hmass
  · have ha := (Finset.mem_filter.mp hv).2.1
    rw [mul_zero]
    have hz : majorKernel P.ψ P.level P.Y (frequency u v) (incoming u v) (departing u v) = 0 := by
      unfold majorKernel
      rw [P.psi_far ha hD hY hψ0 hn]
      simp
    unfold physicalRow
    rw [hz, norm_zero, zero_mul]

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def firstScale : ℝ := if h : P.Jp.Nonempty then P.Jp.inf' h P.logScale else 0

theorem firstScale_le {i : ℕ} (hi : i ∈ P.Jp) : P.firstScale ≤ P.logScale i := by
  have h : P.Jp.Nonempty := ⟨i, hi⟩
  rw [firstScale, dif_pos h]
  exact Finset.inf'_le _ hi

theorem subinterval_mass (I : Finset ℕ) (hI : I ⊆ P.Jp) (hJ : P.Jp.card = P.k)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    0 < VV P.lam P.H (P.Jp \ I) ∧ VV P.lam P.H (P.Jp \ I) ≤ 30 ^ P.k * VV P.lam P.H P.Jp := by
  have hp (j) (hj : j ∈ P.Jp) : 0 < Vj P.lam P.H j := lt_of_lt_of_le (by norm_num) (hv j hj)
  have ho : 0 < VV P.lam P.H (P.Jp \ I) := Finset.prod_pos (fun j hj => hp j (Finset.mem_sdiff.mp hj).1)
  have hb : (1 : ℝ) ≤ 30 ^ P.k * VV P.lam P.H I := by
    have hcard := (Finset.card_le_card hI).trans_eq hJ
    calc (1 : ℝ) = ∏ _j ∈ I, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ I, (30 * Vj P.lam P.H j) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun j hj => by linarith [hv j (hI hj)])
      _ = 30 ^ I.card * VV P.lam P.H I := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
            (Finset.prod_nonneg (fun j hj => (hp j (hI hj)).le))
  have he : VV P.lam P.H (P.Jp \ I) * VV P.lam P.H I = VV P.lam P.H P.Jp := Finset.prod_sdiff hI
  refine ⟨ho, ?_⟩
  calc VV P.lam P.H (P.Jp \ I) = VV P.lam P.H (P.Jp \ I) * 1 := (mul_one _).symm
    _ ≤ VV P.lam P.H (P.Jp \ I) * (30 ^ P.k * VV P.lam P.H I) := mul_le_mul_of_nonneg_left hb ho.le
    _ = _ := by rw [← he]; ring

theorem bad_reciprocal {u : Vertex} (hu : u ∈ P.states) {I : Finset ℕ} (hI : I ⊆ P.Jp)
    (hI' : I.Nonempty) (ho : 0 < VV P.lam P.H (P.Jp \ I)) :
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional u.2 (rrel P.r u.1) I (I.max' hI')),
      (1 : ℝ) / T ≤ VV P.lam P.H (P.Jp \ I) * Real.exp (-(P.logScale (I.max' hI')) / 4) := by
  have h := (P.state_props hu).2.2.2.2.2 I (Finset.mem_powerset.mpr hI) hI'
  simp only [div_mul_eq_div_div, ← Finset.sum_div] at h
  exact ((div_le_iff₀ ho).mp h).trans_eq (mul_comm _ _)

theorem max_support_factor (u : Vertex) (z : P.Memory) (I : Finset ℕ) (m : ℕ)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) (hI : I ⊆ P.Jp)
    (hm : (P.support z).card ≤ m) :
    P.candidateBound u z I ≤ (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k := by
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  have hx : ((P.support z).card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ _)
  exact mul_le_mul hc ((pow_le_pow_left₀ (Nat.cast_nonneg _) hx _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m : ℝ) + 1) ((Finset.card_le_card hI).trans_eq hJ)))
    (by positivity) (Nat.cast_nonneg _)

theorem sum_scaled_le (T : Finset ℕ) (f : ℕ → ℝ) (W C : ℝ) (hC : 0 ≤ C)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (h : ∀ t ∈ T, f t ≤ C * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ C * W := by
  exact (Finset.sum_le_sum h).trans ((Finset.mul_sum T _ C).symm.le.trans (mul_le_mul_of_nonneg_left hw hC))

theorem sum_with_exception (T : Finset ℕ) (bad : ℕ → Prop) (f : ℕ → ℝ) {W e G B : ℝ}
    (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (he : ∑ t ∈ T.filter bad, (1 : ℝ) / t ≤ W * e)
    (hg : ∀ t ∈ T, ¬bad t → f t ≤ G * (1 / (t : ℝ))) (hb : ∀ t ∈ T, bad t → f t ≤ B * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ (G + B * e) * W := by
  have hsplit := Finset.sum_filter_add_sum_filter_not T bad f
  rw [← hsplit]
  have hnog := sum_scaled_le (T.filter (fun t => ¬bad t)) f W G hG
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hw)
    (fun t ht => hg t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  have hbad := sum_scaled_le (T.filter bad) f (W * e) B hB he
    (fun t ht => hb t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  exact (add_le_add hbad hnog).trans_eq (by ring)

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def rawSaving (m : ℕ) : ℝ := (m : ℝ) / P.slotNumber + 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4)

def majorSaving : ℝ := 2 * Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)

theorem active_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) (hi : I.Nonempty) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hYH : 4 * P.Y ≤ P.H) (hs : 0 < P.s) (m : ℕ) (hm : (P.support z).card ≤ m)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      (3 : ℝ) ^ P.k * (P.slotNumber : ℝ) * P.rawSaving m * VV P.lam P.H (P.Jp \ I) := by
  let i := I.max' hi
  let S := P.productsOn (P.Jp \ I)
  let W := VV P.lam P.H (P.Jp \ I)
  let e := Real.exp (-P.logScale i / 4)
  let e' := Real.exp (-P.logScale i)
  let K := (3 : ℝ) ^ P.k
  let B := P.candidateBound u z I
  let bad := P.exceptional u.2 (rrel P.r u.1) I i
  let f := fun T => ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v
  have ho := (P.subinterval_mass I hI hJ hv).1
  have he := P.bad_reciprocal hu hI hi ho
  have hl := P.firstScale_le (hI (I.max'_mem hi))
  have hp : 16 ≤ Real.exp (P.logScale i) := by linarith [Real.add_one_le_exp (P.logScale i)]
  have hBn : 0 ≤ B := by unfold B candidateBound; positivity
  have hgood (T : ℕ) (_ : T ∈ S) (h : ¬bad T) :
      f T ≤ (((P.support z).card : ℝ) + 33 * B * e') * K * (1 / T) := by
    exact (P.raw_cohort_good z (I.max'_mem hi) hI T hH hJ hYH hu hs hp h).trans_eq (by unfold B e' K; ring)
  have hbad (T : ℕ) (_ : T ∈ S) (_ : bad T) : f T ≤ 33 * B * K * (1 / T) := by
    exact (P.raw_cohort_crude z I T hH hJ hu hs).trans_eq (by unfold B K; ring)
  have h := sum_with_exception S bad f (by positivity) (by positivity) (P.product_mass _) he hgood hbad
  have he' : e' ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  have hei : e ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  let N : ℝ := P.slotNumber
  let U := ((m : ℝ) + 1) ^ P.k
  have hN : 0 < N := by unfold N slotNumber; positivity
  have hB : B ≤ N * U := P.max_support_factor u z I m hH hJ hu hI hm
  have hm' : ((P.support z).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ho.le)
  have h₁ := mul_le_mul hB he' (Real.exp_pos _).le (by unfold U; positivity)
  have h₂ := mul_le_mul hB hei (Real.exp_pos _).le (by unfold U; positivity)
  have hn := mul_nonneg (show 0 ≤ N * U by unfold U; positivity) (Real.exp_pos (-P.firstScale / 4)).le
  have hinner : (P.support z).card + 33 * B * e' + 33 * B * e ≤
      (m : ℝ) + 100 * (N * U * Real.exp (-P.firstScale / 4)) := by linarith only [h₁, h₂, hm', hn]
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ K)
  change _ ≤ K * N * _
  rw [rawSaving]
  change _ ≤ K * N * ((m : ℝ) / N + 100 * U * Real.exp (-P.firstScale / 4))
  have ht : N * ((m : ℝ) / N) = m := by field_simp
  change ((P.support z).card + 33 * B * e') * K + 33 * B * K * e ≤ _
  linear_combination hmul - K * ht

theorem empty_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hs : 0 < P.s) :
    ∑ T ∈ P.productsOn (P.Jp \ ∅), ∑ v ∈ P.rawTargets u z ∅ T, P.rowMass u z v ≤
      33 * (P.slotNumber : ℝ) * 3 ^ P.k * VV P.lam P.H (P.Jp \ ∅) := by
  apply sum_scaled_le _ _ _ _ (by positivity) (P.product_mass _)
  intro T _
  have h := P.raw_cohort_crude z ∅ T hH hJ hu hs
  simp only [candidateBound, Finset.card_empty, pow_zero, mul_one] at h
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  calc _ ≤ 33 * ((P.cofactors u.2).card : ℝ) * (3 ^ P.k / (T : ℝ)) := h
    _ ≤ 33 * P.slotNumber * (3 ^ P.k / (T : ℝ)) := by gcongr
    _ = _ := by ring

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def rowFlag (q : Finset ℕ → Prop) (x y : P.Space) := q (P.returnIndices x.1.val x.2 y.1.val)

theorem row_from_intervals (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (q : Finset ℕ → Prop)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hD : 1 ≤ P.D) (hYH : 4 * P.Y ≤ P.H)
    (hJ : P.Jp.card = P.k) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (G : ℝ) (hG : 0 ≤ G)
    (h : (P.support x.2).card ≤ m → ∀ I ⊆ P.Jp, q I →
      ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T, P.physicalRow K x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * G * VV P.lam P.H (P.Jp \ I)) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ (60 : ℝ) ^ P.k * G := by
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  by_cases hm : (P.support x.2).card ≤ m
  · have hr := P.row_compression K m x (fun v => q (P.returnIndices x.1.val x.2 v)) hD hη hV
    rw [P.physical_partition x.1.val x.2 q _ hYH] at hr
    refine hr.trans ?_
    let Z := P.Jp.powerset.filter q
    let N : ℝ := P.slotNumber
    let V := VV P.lam P.H P.Jp
    have hN : 0 < N := by unfold N slotNumber; positivity
    have hsum : (∑ I ∈ Z, ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
          P.physicalRow K x.1.val x.2 v) ≤ (2 : ℝ) ^ P.k * (N * G * (30 ^ P.k * V)) := by
      apply sum_const_card_bound Z _ (by positivity)
      · have hc := (Finset.card_le_card (Finset.filter_subset q P.Jp.powerset)).trans_eq
          (Finset.card_powerset P.Jp)
        rw [hJ] at hc
        exact_mod_cast hc
      · intro I hI
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        exact (h hm I hsub (Finset.mem_filter.mp hI).2).trans
          (mul_le_mul_of_nonneg_left (P.subinterval_mass I hsub hJ hv).2 (mul_nonneg hN.le hG))
    calc _ ≤ P.scalarFactor * (2 ^ P.k * (N * G * (30 ^ P.k * V))) :=
             mul_le_mul_of_nonneg_left hsum (P.factor_nonneg hV)
      _ = _ := by
        change 1 / (N * V) * _ = _
        rw [show (60 : ℝ) = 2 * 30 by norm_num, mul_pow]
        field_simp [hN.ne', hV.ne', show V ≠ 0 from hV.ne']
  · have hz (y : P.Space) : P.kernelMatrix K m x y = 0 := by simp [kernelMatrix, hm]
    simp only [hz, norm_zero, ite_self, Finset.sum_const_zero]
    positivity

theorem raw_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (he : q ∅ → 33 ≤ B) (hn : P.rawSaving m ≤ B) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤
      180 ^ P.k * B := by
  have hJ := sc.card
  have hS := P.row_from_intervals (rawKernel P.ψ P.Y) m x q hη sc.dOne hYH hJ hv (3 ^ P.k * B) (by positivity)
  rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow, mul_assoc]
  apply hS
  intro hm I hI hq
  let W := VV P.lam P.H (P.Jp \ I)
  have ho := (P.subinterval_mass I hI hJ hv).1
  refine (Finset.sum_le_sum (fun T _ => P.physical_raw_le x.2 I T hψ sc.dOne)).trans ?_
  obtain rfl | hI' := I.eq_empty_or_nonempty
  · refine (P.empty_sum_raw x.1.property x.2 hH hJ (by linarith [sc.sRange.1])).trans ?_
    have hh := mul_le_mul_of_nonneg_right (he hq) (by positivity : 0 ≤ (P.slotNumber : ℝ) * 3 ^ P.k * W)
    linarith only [hh, show 33 * (P.slotNumber : ℝ) * 3 ^ P.k * W = 33 * (P.slotNumber * 3 ^ P.k * W) by ring,
      show (P.slotNumber : ℝ) * (3 ^ P.k * B) * W = B * (P.slotNumber * 3 ^ P.k * W) by ring]
  · refine (P.active_sum_raw x.1.property x.2 hI hI' hH hJ hYH (by linarith [sc.sRange.1]) m hm h40 hv).trans ?_
    calc _ ≤ 3 ^ P.k * (P.slotNumber : ℝ) * B * W := by gcongr
      _ = _ := by ring

theorem major_scale_identity (hY : 1 ≤ P.Y) (i : ℕ) (_hH : 4 ≤ P.H) (hi : i ∈ P.Jp) :
    (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) ≤ (P.Y : ℝ) * P.majorSaving := by
  have hpos : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  have h₁ : Real.exp (-P.logScale i) ≤ Real.exp (-P.firstScale) := Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le hi))
  have h₂ : (P.Y : ℝ) ^ ((4 : ℝ) / 5) = P.Y * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h := Real.rpow_add hpos 1 (-(1 : ℝ) / 5)
    norm_num at h
    simpa only [neg_div] using h
  rw [h₂, majorSaving, mul_add]
  have hh := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
  linarith only [hh, show (P.Y : ℝ) * (2 * Real.exp (-P.firstScale)) = (2 * P.Y) * Real.exp (-P.firstScale) by ring]

theorem major_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (hP : 1 ≤ P.level)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hchoice : 1 ≤ B ∨ ((∀ I, q I → I.Nonempty) ∧ P.majorSaving ≤ B))
    (hψ0 : ∀ t, 5 ≤ |t| → P.ψ t = 0) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (majorKernel P.ψ P.level P.Y) m x y‖ else 0) ≤
      16 * 10 ^ 14 * 180 ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k * B := by
  let U := ((m : ℝ) + 1) ^ P.k
  let Q := 16 * 10 ^ 14 * 3 ^ P.k * P.level ^ 3 * U * B
  have hJ := sc.card
  have hl : 0 ≤ P.level := zero_le_one.trans hP
  have hY : 0 < (P.Y : ℝ) := by exact_mod_cast sc.yOne
  have hQ : 0 ≤ Q := by unfold Q U; positivity
  refine (P.row_from_intervals _ m x q hη sc.dOne hYH hJ hv Q hQ ?_).trans_eq ?_
  · intro hm I hI hq
    have hc := P.max_support_factor x.1.val x.2 I m hH hJ x.1.property hI hm
    have ho := (P.subinterval_mass I hI hJ hv).1
    apply sum_scaled_le _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) hQ) (P.product_mass _)
    intro T _
    have hgeom : ∑ v ∈ (P.cohort x.1.val x.2 I T).filter (P.near x.1.val), P.rowMass x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * U * (10 ^ 14 * (P.Y : ℝ) * B * (3 ^ P.k / T)) := by
      obtain hb | ⟨hn, hb⟩ := hchoice
      · refine (P.major_cohort_crude x.2 I T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      · let i := I.max' (hn I hq)
        refine (P.major_cohort_return x.2 (I.max'_mem (hn I hq)) hI T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc 10 ^ 14 * _ ≤ 10 ^ 14 * ((P.Y : ℝ) * P.majorSaving) :=
               mul_le_mul_of_nonneg_left (P.major_scale_identity sc.yOne i hH (hI (I.max'_mem (hn I hq)))) (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; gcongr
    refine (P.physical_major_le x.2 I T hψ sc.yOne hP hψ0 sc.dOne).trans
      ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_)
    unfold Q
    field_simp [hY.ne']
  · unfold Q U
    rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow]
    ring

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def offMatrix (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space) :=
  if x.2 = y.2 then 0 else P.kernelMatrix K m x y

theorem offdiag_coverage {K : ℤ → ℕ → ℕ → ℂ} (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H)
    (hz : x.2 ≠ y.2) (hk : P.kernelMatrix K m x y ≠ 0) :
    P.rowFlag Finset.Nonempty x y ∨ P.rowFlag Finset.Nonempty y x := by
  have ha : P.allowed x.1.val y.1.val := by
    by_contra h
    exact hk (by simp [kernelMatrix, h])
  have he : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
    intro h
    exact hk (by simp [kernelMatrix, h])
  obtain h | h := P.positive_return_of_change hz he
  · exact Or.inl (P.return_index_exists hH x.1.property y.1.property ha x.2 h)
  · exact Or.inr (P.return_index_exists hH y.1.property x.1.property (P.allowed_symm ha) y.2 h)

set_option maxHeartbeats 1800000 in
theorem off_schur {K : ℤ → ℕ → ℕ → ℂ} (hK : ∀ u a b, K (-u) b a = star (K u a b))
    (m : ℕ) (hH : 4 ≤ P.H) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ x, ∑ y, (if P.rowFlag Finset.Nonempty x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ R)
    (hc : ∀ x, ∑ y, ‖P.kernelMatrix K m x y‖ ≤ C) :
    weightedBound P.weight (P.offMatrix K m) (2 * (Real.sqrt R * Real.sqrt C)) := by
  refine offdiag_from_rows (ι := P.Space) (β := P.Memory) P.weight P.weight_nonneg
    (P.kernelMatrix K m) (P.offMatrix K m) Prod.snd (P.rowFlag Finset.Nonempty) hR hC
    (P.kernel_balance hK m) (fun x y => P.offdiag_coverage m x y hH) ?_ hc ?_ ?_
  · intro x
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_))) (hr x)
    by_cases hh : P.rowFlag Finset.Nonempty x y <;> simp only [hh, ite_true, ite_false]
  · intro x y hh
    simp only [offMatrix, ite_eq_left hh]
  · intro x y hh
    simp only [offMatrix, ite_eq_right hh]

theorem full_from_three (m : ℕ) {B B' B'' : ℝ}
    (hd : weightedBound P.weight (P.diagMatrix m) B)
    (hr : weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) m) B')
    (hm : weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) m) B'') :
    weightedBound P.weight (P.matrix m) (B + B' + B'') := by
  have he (x y : P.Space) : P.matrix m x y = P.diagMatrix m x y +
      P.offMatrix (rawKernel P.ψ P.Y) m x y + -(P.offMatrix (majorKernel P.ψ P.level P.Y) m x y) := by
    by_cases h : x.2 = y.2
    · simp [diagMatrix, offMatrix, h]
    · simpa only [diagMatrix, offMatrix, ite_eq_right h, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
  have hmat : P.matrix m = fun x y => P.diagMatrix m x y + P.offMatrix (rawKernel P.ψ P.Y) m x y +
    -P.offMatrix (majorKernel P.ψ P.level P.Y) m x y := funext (fun x => funext (he x))
  rw [hmat]
  exact bound_sum (bound_sum hd hr) (bound_neg hm)

theorem weighted_bound_mono (m : P.Space → P.Space → ℂ) {B B' : ℝ}
    (h : weightedBound P.weight m B) (he : B ≤ B') : weightedBound P.weight m B' :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end MomentParams

end

end KcThm26.CM.K95W


namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem numeric_raw (E : ℝ) (hE : 0 < E) (hH : 4 ≤ P.H) (hL : 34 ≤ LL P.H)
    (hC : (180 : ℝ) ^ P.k ≤ LL P.H) (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (hslot : (m : ℝ) / (((P.Jn : ℝ) + 1) ^ P.k) ≤ LL P.H ^ (-2 * E - 9))
    (he : 100 * LL P.H ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) ≤ LL P.H ^ (-(2 * E + 9))) :
    P.rawSaving m ≤ 1 ∧
    180 ^ P.k * P.rawSaving m ≤ LL P.H ^ (-2 * E - 2 - 4) ∧
    180 ^ P.k * (33 + P.rawSaving m) ≤ LL P.H ^ (2 : ℝ) := by
  let L := LL P.H
  have hl : 34 ≤ L := hL
  have h₁ : 1 ≤ L := by linarith
  have h₂ : 2 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hx : P.rawSaving m ≤ L ^ (-2 * E - 8) := by
    apply rpow_single_sum h₂
    · simp only [slotNumber, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact hslot.trans_eq (congrArg (fun t : ℝ => L ^ t) (by ring))
    · calc 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤
             100 * L ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) := by
                 exact mul_le_mul_of_nonneg_right
                   (mul_le_mul_of_nonneg_left (natural_power_bound h₂ hm) (by norm_num)) (Real.exp_pos _).le
        _ ≤ _ := by dsimp only [L]; convert he using 2; ring
  have hs : P.rawSaving m ≤ 1 := hx.trans (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by linarith))
  refine ⟨hs, ?_, ?_⟩
  · calc 180 ^ P.k * P.rawSaving m ≤ L * L ^ (-2 * E - 8) :=
          mul_le_mul hC hx (by unfold rawSaving; positivity) hpos.le
      _ = L ^ (1 + (-2 * E - 8)) := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  · rw [Real.rpow_two]
    exact (mul_le_mul hC (by linarith : 33 + P.rawSaving m ≤ L)
      (by unfold rawSaving; positivity) hpos.le).trans_eq (sq _).symm

theorem numeric_major (E c : ℝ) (hH : 4 ≤ P.H) (hL : 2 ≤ LL P.H)
    (hc : c = 1 + 3 * P.A + 2 * P.k) (hC : 16 * 10 ^ 14 * (180 : ℝ) ^ P.k ≤ LL P.H)
    (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (he : 2 * Real.exp (-P.firstScale) ≤ LL P.H ^ (-2 * E - 2 * c - 5))
    (hy : LL P.H ^ (5 * (2 * E + 2 * c + 5)) ≤ (P.Y : ℝ)) :
    let Q := 16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
    Q * P.majorSaving ≤ LL P.H ^ (-2 * E - c - 4) ∧ Q ≤ LL P.H ^ c := by
  let L := LL P.H
  have hp : 0 < L := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have ha : P.level ^ 3 = L ^ (3 * P.A) := by
    change (L ^ P.A) ^ 3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    push_cast
    rw [mul_comm]
  let Q := 16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hq : Q ≤ L ^ c := by
    change _ * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k ≤ _
    rw [ha]
    calc _ ≤ L * L ^ (3 * P.A) * L ^ (2 * (P.k : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hp _).le)
              (natural_power_bound hL hm) (by positivity) (mul_nonneg hp.le (Real.rpow_pos_of_pos hp _).le)
      _ = _ := by
        rw [hc, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
  have hs : P.majorSaving ≤ L ^ (-2 * E - 2 * c - 4) := by
    apply rpow_single_sum hL
    · exact he.trans_eq (congrArg (fun t : ℝ => L ^ t) (by ring))
    · convert small_y_power hp hy using 2; ring
  refine ⟨?_, hq⟩
  calc Q * P.majorSaving ≤ L ^ c * L ^ (-2 * E - 2 * c - 4) :=
         mul_le_mul hq hs (by unfold majorSaving; positivity) (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

end MomentParams

end

end KcThm26.CM.K95W

