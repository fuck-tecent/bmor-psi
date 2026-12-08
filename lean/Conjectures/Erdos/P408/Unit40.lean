import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section GhostStage
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d Y d₀ u v r B}
def ghostMem (S: Particle x d → ℕ) (g: GhostChoice x d): Particle x d → ℕ :=
  fun xp => S xp - g.1 xp + g.2 xp
def ghostProd (N t: ℕ) (z: ℤ × ℤ) (S: Particle x d → ℕ) (g: GhostChoice x d): ℝ :=
  ∏ xp, ghostFactor (fun xp : Particle x d => primeWeight q x d N xp.1.1)
    (-dampDefect q N t / pendingWeight q) ((1 - dampDefect q N t) / pendingWeight q ^ 2)
    (fun xp : Particle x d => -dampDefect q N t * primeMass x d xp.1.1 / pendingWeight q) xp
    (hitPart (HitsAt x d z) S xp) (g.1 xp) (g.2 xp)
open scoped Classical in
def visitWeight (N t: ℕ) (s: ChainState x d Y d₀ u v r B) (g: GhostChoice x d): ℝ :=
  if GhostValid (HitsAt x d s.1.1) B s.2.2.1 g then
    pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 * ghostProd q N t s.1.1 s.2.2.1 g *
      pendingWeight q ^ pendingHits x d s.1.1 (ghostMem s.2.2.1 g)
  else 0
theorem visitWeight_eq (N t: ℕ) (s: ChainState x d Y d₀ u v r B) (g: GhostChoice x d) :
    ((visitWeight q N t s g : ℝ) : ℂ) =
      (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
        chainGhostCoef q x d Y d₀ u v r B N t s g *
        (pendingWeight q : ℂ) ^
          pendingHits x d s.1.1 (chainGhostOut x d Y d₀ u v r B s g).2.2.1 := by
  classical
  by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g
  · rw [visitWeight, ite_eq_left hv, chainGhostCoef, ghostCoef, ite_eq_left hv, chainGhostOut,
      ghostOut, dite_eq_left hv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_pow]
    rfl
  · rw [visitWeight, ite_eq_right hv, chainGhostCoef, ghostCoef, ite_eq_right hv]
    simp
theorem chainGhostOut_mem {s: ChainState x d Y d₀ u v r B} {g: GhostChoice x d}
    (hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g) :
    (chainGhostOut x d Y d₀ u v r B s g).2.2.1 = ghostMem s.2.2.1 g := by
  simp only [chainGhostOut, ghostOut, dite_eq_left hv]
  rfl
def GhostOK (z: ℤ × ℤ) (S: Particle x d → ℕ) (Bn: Multiset ℕ) (xp: Particle x d)
    (dd nn : ℕ) : Prop :=
  dd ≤ hitPart (HitsAt x d z) S xp ∧ nn ≤ if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0
open scoped Classical in
theorem count_batchBirths (n: Particle x d → ℕ) (p: ℕ) :
    Multiset.count p (batchBirths n) = ∑ xp : Particle x d, if xp.1.1 = p then n xp else 0 := by
  rw [batchBirths, Multiset.count_sum']
  refine sum_congr rfl fun xp _ => ?_
  rw [Multiset.count_replicate]
theorem mem_batchBirths {n: Particle x d → ℕ} {p: ℕ} :
    p ∈ batchBirths n ↔ ∃ xp : Particle x d, xp.1.1 = p ∧ n xp ≠ 0 := by
  simp only [batchBirths, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_replicate]
  exact ⟨fun ⟨xp, h₁, h₂⟩ => ⟨xp, h₂.symm, h₁⟩, fun ⟨xp, h₁, h₂⟩ => ⟨xp, h₂, h₁.symm⟩⟩
theorem eq_of_hitsAt {z: ℤ × ℤ} {xp xp' : Particle x d} (h: HitsAt x d z xp)
    (h' : HitsAt x d z xp') (hp : xp.1.1 = xp'.1.1) : xp = xp' := by
  refine Subtype.ext (Prod.ext hp ?_)
  rw [← h, ← h', hp]
theorem ghostOK_of_valid {z: ℤ × ℤ} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
    {g : GhostChoice x d} (hv : GhostValid (HitsAt x d z) B S g)
    (hnd : (Bn + batchBirths g.2).Nodup)
    (xp : Particle x d) : GhostOK z S Bn xp (g.1 xp) (g.2 xp) := by
  classical
  refine ⟨hv.1 xp, ?_⟩
  by_cases hh : HitsAt x d z xp
  ·
    have hc := (Multiset.nodup_iff_count_le_one.1 hnd) xp.1.1
    have hb : g.2 xp ≤ Multiset.count xp.1.1 (batchBirths g.2) := by
      rw [count_batchBirths]
      exact le_of_eq_of_le (by simp) (single_le_sum (f := fun y : Particle x d =>
        if y.1.1 = xp.1.1 then g.2 y else 0) (fun _ _ => Nat.zero_le _) (mem_univ xp))
    rw [Multiset.count_add] at hc
    by_cases hB : xp.1.1 ∈ Bn
    · rw [ite_eq_right fun h => h.2 hB]
      have := Multiset.one_le_count_iff_mem.2 hB
      omega
    · rw [ite_eq_left ⟨hh, hB⟩]
      omega
  · rw [hv.2.1 xp hh]
    exact Nat.zero_le _
variable {J: ℕ} {act: Lists K J}
theorem consistent_ghostMem {z: ℤ × ℤ} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
    (hS : Consistent act S Bn) {g : GhostChoice x d}
    (hok : ∀ xp, GhostOK z S Bn xp (g.1 xp) (g.2 xp)) :
    Consistent act (ghostMem S g) (Bn + batchBirths g.2) := by
  classical
  have hcre : ∀ xp, g.2 xp ≠ 0 → HitsAt x d z xp ∧ xp.1.1 ∉ Bn ∧ g.2 xp = 1 := by
    intro xp hn
    have h := (hok xp).2
    by_cases hc : HitsAt x d z xp ∧ xp.1.1 ∉ Bn
    · rw [ite_eq_left hc] at h
      exact ⟨hc.1, hc.2, by omega⟩
    · rw [ite_eq_right hc] at h
      omega
  have hnew : ∀ xp, ghostMem S g xp ≠ 0 → S xp ≠ 0 ∨ g.2 xp ≠ 0 := by
    intro xp h
    by_contra hc
    push Not at hc
    exact h (by simp [ghostMem, hc.1, hc.2])
  have hnd : (Bn + batchBirths g.2).Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun p => ?_
    have hterm : ∀ xp : Particle x d, (if xp.1.1 = p then g.2 xp else 0) ≤
        if xp.1.1 = p ∧ HitsAt x d z xp ∧ p ∉ Bn then 1 else 0 := by
      intro xp
      by_cases hp : xp.1.1 = p
      · subst hp
        have h := (hok xp).2
        simp only [true_and, ite_true]
        exact h
      · simp [hp]
    have hcard : (univ.filter fun xp : Particle x d =>
        xp.1.1 = p ∧ HitsAt x d z xp ∧ p ∉ Bn).card ≤ if p ∈ Bn then 0 else 1 := by
      split_ifs with hp
      · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun xp _ h => h.2.2 hp)).le
      · exact card_le_one.2 fun xp hxp xp' hxp' => by
          obtain ⟨-, h₁, h₂, -⟩ := mem_filter.1 hxp
          obtain ⟨-, h₁', h₂', -⟩ := mem_filter.1 hxp'
          exact eq_of_hitsAt h₂ h₂' (h₁.trans h₁'.symm)
    have hb : Multiset.count p (batchBirths g.2) ≤ if p ∈ Bn then 0 else 1 := by
      rw [count_batchBirths]
      refine le_trans (sum_le_sum fun xp _ => hterm xp) (le_of_eq_of_le ?_ hcard)
      rw [card_eq_sum_ones, sum_filter]
    have h₁ := Multiset.nodup_iff_count_le_one.1 hS.nodup p
    rw [Multiset.count_add]
    split_ifs at hb with hp
    · omega
    · rw [Multiset.count_eq_zero.2 hp]
      omega
  refine ⟨hnd, fun i h => Multiset.mem_add.2 (Or.inl (hS.act_mem i h)), fun xp => ?_,
    fun xp h => ?_, fun xp h => ?_, fun xp xp' h h' hp => ?_⟩
  ·
    by_cases hn : g.2 xp = 0
    · have := hS.le_one xp
      simp only [ghostMem, hn, add_zero]
      omega
    · obtain ⟨-, hB, h1⟩ := hcre xp hn
      have hS0 : S xp = 0 := by
        by_contra h0
        exact hB (hS.pend_mem xp h0)
      simp [ghostMem, hS0, h1]
  · rcases hnew xp h with h₀ | h₀
    · exact Multiset.mem_add.2 (Or.inl (hS.pend_mem xp h₀))
    · exact Multiset.mem_add.2 (Or.inr (mem_batchBirths.2 ⟨xp, rfl, h₀⟩))
  · rcases hnew xp h with h₀ | h₀
    · exact hS.pend_inactive xp h₀
    · rintro ⟨i, k, hk⟩
      exact (hcre xp h₀).2.1 (hk ▸ hS.act_mem i k)
  · rcases hnew xp h with h₀ | h₀ <;> rcases hnew xp' h' with h₀' | h₀'
    · exact hS.pend_unique xp xp' h₀ h₀' hp
    · exact absurd (hp ▸ hS.pend_mem xp h₀) (hcre xp' h₀').2.1
    · exact absurd (hp.symm ▸ hS.pend_mem xp' h₀') (hcre xp h₀).2.1
    · exact eq_of_hitsAt (hcre xp h₀).1 (hcre xp' h₀').1 hp
theorem valid_of_ghostOK {z: ℤ × ℤ} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
    (hS : Consistent act S Bn) (hB : (bandPrimes x d).card ≤ B) {g : GhostChoice x d}
    (hok : ∀ xp, GhostOK z S Bn xp (g.1 xp) (g.2 xp)) :
    GhostValid (HitsAt x d z) B S g ∧ (Bn + batchBirths g.2).Nodup := by
  have hc := consistent_ghostMem hS hok
  refine ⟨⟨fun xp => (hok xp).1, fun xp hh => ?_, (memSize_le_card hc).trans hB⟩, hc.nodup⟩
  have := (hok xp).2
  rw [ite_eq_right fun h => hh h.1] at this
  omega
def desLine (z: ℤ × ℤ) (act: Lists K J) (S: Particle x d → ℕ) (Bn: Multiset ℕ) (p: ℕ): ℕ :=
  match statusOf act S Bn p with
  | .pending ℓ => ℓ
  | _ => lineOf p z
def localStatus (st: Status) (dd nn ℓh: ℕ): Status :=
  match st with
  | .pending ℓ => if dd = 0 then .pending ℓ else .dead
  | .unborn => if nn = 0 then .unborn else .pending ℓh
  | .active => .active
  | .dead => .dead
def extendParticle (f: Particle x d → ℕ) (y: ℕ × ℕ): ℕ :=
  if h : y ∈ particles x d then f ⟨y, h⟩ else 0
theorem extendParticle_val (f: Particle x d → ℕ) (xp: Particle x d) :
    extendParticle f xp.1 = f xp := by
  rw [extendParticle, dite_eq_left xp.2]
theorem desLine_le (z: ℤ × ℤ) (S: Particle x d → ℕ) (Bn: Multiset ℕ) {p: ℕ}
    (hp : p ∈ bandPrimes x d) : desLine z act S Bn p ≤ p := by
  unfold desLine
  split
  · next ℓ h =>
    obtain ⟨xp, hxp, -⟩ := exists_of_statusOf_eq_pending h
    have := (mem_particles.1 (show (xp.1.1, xp.1.2) ∈ particles x d from xp.2)).2
    rw [hxp] at this
    exact this
  · exact lineOf_le (prime_of_mem_bandPrimes hp).pos z
theorem desLine_of_pend {S: Particle x d → ℕ} {Bn: Multiset ℕ} (hS: Consistent act S Bn)
    (z : ℤ × ℤ) {xp : Particle x d} (h : S xp ≠ 0) : desLine z act S Bn xp.1.1 = xp.1.2 := by
  rw [desLine, statusOf_of_pend hS h]
theorem statusOf_ghostMem {z: ℤ × ℤ} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
    (hS : Consistent act S Bn) {g : GhostChoice x d}
    (hok : ∀ xp, GhostOK z S Bn xp (g.1 xp) (g.2 xp)) {p : ℕ} (hp : p ∈ bandPrimes x d) :
    statusOf act (ghostMem S g) (Bn + batchBirths g.2) p =
      localStatus (statusOf act S Bn p) (extendParticle g.1 (p, desLine z act S Bn p))
        (extendParticle g.2 (p, desLine z act S Bn p)) (lineOf p z) := by
  classical
  have hc := consistent_ghostMem hS hok
  have hn₀ : ∀ xp : Particle x d, xp.1.1 ∈ Bn → g.2 xp = 0 := fun xp hB => by
    have := (hok xp).2
    rw [ite_eq_right fun h => h.2 hB] at this
    omega
  have hd₀ : ∀ xp : Particle x d, S xp = 0 → g.1 xp = 0 := fun xp h0 => by
    have := (hok xp).1
    simp only [hitPart, h0, ite_self] at this
    omega
  cases hst : statusOf act S Bn p with
  | active =>
    rw [localStatus]
    exact (statusOf_eq_active_iff p).2 ((statusOf_eq_active_iff p).1 hst)
  | pending ℓ =>
    obtain ⟨xp, hxp, hS₀⟩ := exists_of_statusOf_eq_pending hst
    have hp' : xp.1.1 = p := congrArg Prod.fst hxp
    have hℓ : desLine z act S Bn p = ℓ := by rw [desLine, hst]
    have hext : ∀ f : Particle x d → ℕ, extendParticle f (p, desLine z act S Bn p) = f xp :=
      fun f => by
      rw [hℓ, ← hxp, extendParticle_val]
    simp only [localStatus, hext]
    have hB : p ∈ Bn := hp' ▸ hS.pend_mem xp hS₀
    by_cases hd : g.1 xp = 0
    · rw [ite_eq_left hd]
      have h1 : ghostMem S g xp ≠ 0 := by simp [ghostMem, hd, hS₀]
      rw [← hp', statusOf_of_pend hc h1, show xp.1.2 = ℓ from congrArg Prod.snd hxp]
    · rw [ite_eq_right hd]
      rw [statusOf_of_none (fun ha => hS.pend_inactive xp hS₀ (hp' ▸ ha)) fun y hy => ?_,
        ite_eq_left (Multiset.mem_add.2 (Or.inl hB))]
      by_cases hyx : y = xp
      · subst hyx
        have := hS.le_one y
        have := (hok y).1
        simp only [hitPart] at this
        simp only [ghostMem, hn₀ y (hy ▸ hB)]
        split_ifs at this <;> omega
      · have hy0 : S y = 0 := by
          by_contra h
          exact hyx (hS.pend_unique y xp h hS₀ (hy.trans hp'.symm))
        simp [ghostMem, hy0, hd₀ y hy0, hn₀ y (hy ▸ hB)]
  | dead | unborn =>
    have hna : ¬∃ i h, act i h = p := fun ha => by
      rw [(statusOf_eq_active_iff p).2 ha] at hst
      cases hst
    have hnp : ∀ y : Particle x d, y.1.1 = p → S y = 0 := fun y hy =>
      ((statusOf_ne_pending_iff.1 (fun ℓ h => by rw [hst] at h; cases h)) y hy).resolve_right hna
    have hsn := statusOf_of_none (Bn := Bn) hna hnp
    rw [hst] at hsn
    first
    |
      have hB : p ∈ Bn := by
        by_contra hB
        rw [ite_eq_right hB] at hsn
        cases hsn
      rw [localStatus, statusOf_of_none hna fun y hy => ?_,
        ite_eq_left (Multiset.mem_add.2 (Or.inl hB))]
      simp [ghostMem, hnp y hy, hd₀ y (hnp y hy), hn₀ y (hy ▸ hB)]
    |
      have hB : p ∉ Bn := by
        intro hB
        rw [ite_eq_left hB] at hsn
        cases hsn
      have hℓ : desLine z act S Bn p = lineOf p z := by rw [desLine, hst]
      have hmem : (p, lineOf p z) ∈ particles x d :=
        mem_particles.2 ⟨hp, lineOf_le (prime_of_mem_bandPrimes hp).pos z⟩
      set y₀ : Particle x d := ⟨(p, lineOf p z), hmem⟩
      have hext : ∀ f : Particle x d → ℕ, extendParticle f (p, desLine z act S Bn p) = f y₀ :=
        fun f => by
        rw [hℓ, extendParticle, dite_eq_left hmem]
      have hy : ∀ y : Particle x d, y.1.1 = p → y ≠ y₀ → g.2 y = 0 := fun y hy hne => by
        have := (hok y).2
        rw [ite_eq_right fun h => hne (eq_of_hitsAt h.1 (show HitsAt x d z y₀ from rfl) hy)] at this
        omega
      simp only [localStatus, hext]
      by_cases hn : g.2 y₀ = 0
      · rw [ite_eq_left hn, statusOf_of_none hna fun y hy' => ?_, ite_eq_right ?_]
        · rw [Multiset.mem_add, not_or, mem_batchBirths]
          refine ⟨hB, fun ⟨y, hy', hny⟩ => hny ?_⟩
          by_cases hyy : y = y₀
          · exact hyy ▸ hn
          · exact hy y hy' hyy
        · by_cases hyy : y = y₀
          · subst hyy
            simp [ghostMem, hnp _ hy', hn]
          · simp [ghostMem, hnp y hy', hy y hy' hyy]
      · rw [ite_eq_right hn]
        have h1 : ghostMem S g y₀ ≠ 0 := by simp [ghostMem, hn]
        exact statusOf_of_pend hc h1
def ghostWeight (N t: ℕ) (z: ℤ × ℤ) (S: Particle x d → ℕ) (xp: Particle x d) (dd nn: ℕ) :
    ℝ :=
  pendingWeight q ^ hitPart (HitsAt x d z) S xp *
    ghostFactor (fun xp : Particle x d => primeWeight q x d N xp.1.1)
      (-dampDefect q N t / pendingWeight q) ((1 - dampDefect q N t) / pendingWeight q ^ 2)
      (fun xp : Particle x d => -dampDefect q N t * primeMass x d xp.1.1 / pendingWeight q) xp
      (hitPart (HitsAt x d z) S xp) dd nn *
    pendingWeight q ^ (hitPart (HitsAt x d z) S xp - dd + nn)
open scoped Classical in
def ghostTerm (N: ℕ) (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (t: ℕ) (z: ℤ × ℤ)
    (act : Lists K J) (S : Particle x d → ℕ) (Bn : Multiset ℕ) (xp : Particle x d) (dd nn : ℕ) :
    ℝ :=
  if GhostOK z S Bn xp dd nn then
    ghostWeight q N t z S xp dd nn *
      if xp.1.2 = desLine z act S Bn xp.1.1 then
        primePost q N π xp.1.1 t (localStatus (statusOf act S Bn xp.1.1) dd nn (lineOf xp.1.1 z))
      else 1
  else 0
theorem hitPart_ghostMem {z: ℤ × ℤ} {S: Particle x d → ℕ} {Bn: Multiset ℕ}
    {g : GhostChoice x d} {xp : Particle x d} (hok : GhostOK z S Bn xp (g.1 xp) (g.2 xp)) :
    hitPart (HitsAt x d z) (ghostMem S g) xp = hitPart (HitsAt x d z) S xp - g.1 xp + g.2 xp := by
  classical
  have h₂ := hok.2
  by_cases hh : HitsAt x d z xp
  · simp only [hitPart, hh, ite_true, ghostMem]
  · have h₁ := hok.1
    simp only [hitPart, hh, ite_false] at h₁ ⊢
    rw [ite_eq_right fun h => hh h.1] at h₂
    omega
open scoped Classical in
theorem ghost_summand_eq_prod (hB: (bandPrimes x d).card ≤ B) (N t: ℕ)
    (π : Fin (N + 1) → FreeState x d Y d₀ u v r) (s : ChainState x d Y d₀ u v r B)
    {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn) (g : GhostChoice x d) :
    visitWeight q N t s g * (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
        postProd q N π t s.2.1.1 (ghostMem s.2.2.1 g) (Bn + batchBirths g.2) =
      ∏ xp, ghostTerm q N π t s.1.1 s.2.1.1 s.2.2.1 Bn xp (g.1 xp) (g.2 xp) := by
  by_cases hok : ∀ xp, GhostOK s.1.1 s.2.2.1 Bn xp (g.1 xp) (g.2 xp)
  · obtain ⟨hv, hnd⟩ := valid_of_ghostOK hS hB hok
    rw [visitWeight, ite_eq_left hv, ite_eq_left hnd, mul_one]
    simp only [ghostTerm, ite_eq_left (hok _)]
    rw [prod_mul_distrib]
    congr 1
    ·
      have h₁ : pendingHits x d s.1.1 s.2.2.1 = ∑ xp, hitPart (HitsAt x d s.1.1) s.2.2.1 xp := rfl
      have h₂ : pendingHits x d s.1.1 (ghostMem s.2.2.1 g) =
          ∑ xp, (hitPart (HitsAt x d s.1.1) s.2.2.1 xp - g.1 xp + g.2 xp) := by
        change ∑ xp, hitPart (HitsAt x d s.1.1) (ghostMem s.2.2.1 g) xp = _
        exact sum_congr rfl fun xp _ => hitPart_ghostMem (hok xp)
      rw [h₁, h₂, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ghostProd, ← prod_mul_distrib,
        ← prod_mul_distrib]
      rfl
    ·
      set F : ℕ → ℝ := fun p => primePost q N π p t (localStatus (statusOf s.2.1.1 s.2.2.1 Bn p)
        (extendParticle g.1 (p, desLine s.1.1 s.2.1.1 s.2.2.1 Bn p))
        (extendParticle g.2 (p, desLine s.1.1 s.2.1.1 s.2.2.1 Bn p)) (lineOf p s.1.1))
      have hR : ∀ xp : Particle x d, (if xp.1.2 = desLine s.1.1 s.2.1.1 s.2.2.1 Bn xp.1.1 then
          primePost q N π xp.1.1 t (localStatus (statusOf s.2.1.1 s.2.2.1 Bn xp.1.1) (g.1 xp)
            (g.2 xp) (lineOf xp.1.1 s.1.1)) else 1) =
          if xp.1.2 = desLine s.1.1 s.2.1.1 s.2.2.1 Bn xp.1.1 then F xp.1.1 else 1 := by
        intro xp
        by_cases h : xp.1.2 = desLine s.1.1 s.2.1.1 s.2.2.1 Bn xp.1.1
        · have hx : (xp.1.1, desLine s.1.1 s.2.1.1 s.2.2.1 Bn xp.1.1) = xp.1 := Prod.ext rfl h.symm
          simp only [ite_eq_left h, F, hx, extendParticle_val]
        · simp only [ite_eq_right h]
      rw [prod_congr rfl fun xp _ => hR xp, postProd, prod_particles_ite _
        (fun p hp => desLine_le s.1.1 s.2.2.1 Bn hp)]
      exact prod_congr rfl fun p hp => by rw [statusOf_ghostMem hS hok hp]
  · push Not at hok
    obtain ⟨xp, hxp⟩ := hok
    rw [prod_eq_zero (mem_univ xp) (by rw [ghostTerm, ite_eq_right hxp])]
    by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g
    · by_cases hnd : (Bn + batchBirths g.2).Nodup
      · exact absurd (ghostOK_of_valid hv hnd xp) hxp
      · rw [ite_eq_right hnd, mul_zero, zero_mul]
    · rw [visitWeight, ite_eq_right hv, zero_mul, zero_mul]
section Weights
variable {N t: ℕ} {z: ℤ × ℤ} {S: Particle x d → ℕ} {xp: Particle x d}
theorem ghostWeight_idle (h: hitPart (HitsAt x d z) S xp = 0) :
    ghostWeight q N t z S xp 0 0 = 1 := by
  simp [ghostWeight, ghostFactor, h]
theorem ghostWeight_survive (hq: 0 < q) (h: hitPart (HitsAt x d z) S xp = 1) :
    ghostWeight q N t z S xp 0 0 = 1 - dampDefect q N t := by
  have hρ : pendingWeight q ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  simp only [ghostWeight, ghostFactor, h]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
    Nat.factorial_zero, div_one, add_zero]
  field_simp
theorem ghostWeight_delete (hq: 0 < q) (h: hitPart (HitsAt x d z) S xp = 1) :
    ghostWeight q N t z S xp 1 0 = -dampDefect q N t := by
  have hρ : pendingWeight q ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  simp only [ghostWeight, ghostFactor, h]
  field_simp
  simp
theorem ghostWeight_create (hq: 0 < q) (hV: primeMass x d xp.1.1 ≠ 0)
    (h : hitPart (HitsAt x d z) S xp = 0) :
    ghostWeight q N t z S xp 0 1 = -dampDefect q N t * birthConst q N xp.1.1 := by
  have hρ : pendingWeight q ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  simp only [ghostWeight, ghostFactor, h, primeWeight, birthConst, one_div, mul_inv]
  field_simp
  simp
end Weights
open scoped Classical in
theorem ghostTerm_eq {N: ℕ} {π: Fin (N + 1) → FreeState x d Y d₀ u v r} {t: ℕ} {z: ℤ × ℤ}
    {S : Particle x d → ℕ} {Bn : Multiset ℕ} {xp : Particle x d} {hh mm : ℕ}
    (hh_eq : hitPart (HitsAt x d z) S xp = hh)
    (hm_eq : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = mm) (dd nn : ℕ) :
    ghostTerm q N π t z act S Bn xp dd nn =
      if dd ≤ hh ∧ nn ≤ mm then
        ghostWeight q N t z S xp dd nn *
          if xp.1.2 = desLine z act S Bn xp.1.1 then
            primePost q N π xp.1.1 t
              (localStatus (statusOf act S Bn xp.1.1) dd nn (lineOf xp.1.1 z))
          else 1
      else 0 := by
  simp only [ghostTerm, GhostOK, hh_eq, hm_eq]
open scoped Classical in
theorem sum_ghostTerm (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (hB : (bandPrimes x d).card ≤ B) {N t : ℕ}
    (ht : t ≤ N) (π : Fin (N + 1) → FreeState x d Y d₀ u v r) {z : ℤ × ℤ}
    {S : Particle x d → ℕ} {Bn : Multiset ℕ} (hS : Consistent act S Bn)
    (hline : ∀ p, pathLines p π t = lineOf p z)
    (hact : ∀ p, t ∈ activeSet p π ↔ ∃ i h, act i h = p) (xp : Particle x d) :
    ∑ dd ∈ range (B + 1), ∑ nn ∈ range (B + 1), ghostTerm q N π t z act S Bn xp dd nn =
      if xp.1.2 = desLine z act S Bn xp.1.1 then
        primeLife q N π xp.1.1 t (statusOf act S Bn xp.1.1)
      else 1 := by
  have hp : xp.1.1 ∈ bandPrimes x d :=
    (mem_particles.1 (show (xp.1.1, xp.1.2) ∈ particles x d from xp.2)).1
  have hp₀ : 0 < xp.1.1 := (prime_of_mem_bandPrimes hp).pos
  have hB₁ : 1 ≤ B := (card_pos.2 ⟨xp.1.1, hp⟩).trans_le hB
  have hhle : hitPart (HitsAt x d z) S xp ≤ 1 := by
    unfold hitPart
    split_ifs
    · exact hS.le_one xp
    · exact Nat.zero_le _
  have hmle : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hsub : range 2 ⊆ range (B + 1) := range_subset_range.2 (by omega)
  have hzero : ∀ dd nn, (2 ≤ dd ∨ 2 ≤ nn) → ghostTerm q N π t z act S Bn xp dd nn = 0 := by
    intro dd nn h
    refine ite_eq_right fun hok => ?_
    have := hok.1
    have := hok.2
    omega
  have hsum : ∑ dd ∈ range (B + 1), ∑ nn ∈ range (B + 1), ghostTerm q N π t z act S Bn xp dd nn =
      ∑ dd ∈ range 2, ∑ nn ∈ range 2, ghostTerm q N π t z act S Bn xp dd nn := by
    rw [← sum_subset hsub fun dd _ hdd => sum_eq_zero fun nn _ => hzero dd nn
      (Or.inl (by simp at hdd; omega))]
    refine sum_congr rfl fun dd _ => (sum_subset hsub fun nn _ hnn => hzero dd nn
      (Or.inr (by simp at hnn; omega))).symm
  rw [hsum]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have hVp : primeMass x d xp.1.1 ≠ 0 := by
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    rw [primeMass_eq hdisj hpi]
    exact (hV i).ne'
  have hLp : ∀ j ≤ N, pathLines xp.1.1 π j ≤ xp.1.1 := fun j _ => pathLines_le π hp₀ j
  have hA := activeSet_subset xp.1.1 π
  by_cases hdes : xp.1.2 = desLine z act S Bn xp.1.1
  · rw [ite_eq_left hdes]
    cases hst : statusOf act S Bn xp.1.1 with
    | active =>
      have ha := (statusOf_eq_active_iff xp.1.1).1 hst
      have hS₀ : S xp = 0 := by
        by_contra h
        exact hS.pend_inactive xp h ha
      obtain ⟨i, k, hk⟩ := ha
      have hBp : xp.1.1 ∈ Bn := hk ▸ hS.act_mem i k
      have hh₀ : hitPart (HitsAt x d z) S xp = 0 := by simp [hitPart, hS₀]
      have hm₀ : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = 0 :=
        ite_eq_right fun h => h.2 hBp
      simp only [ghostTerm_eq q hh₀ hm₀, ite_eq_left hdes, hst, localStatus, ghostWeight_idle q hh₀]
      norm_num
      exact (lifeValue_active ((hact xp.1.1).2 ⟨i, k, hk⟩) ht).symm
    | dead =>
      have hS₀ : S xp = 0 := eq_zero_of_statusOf hS (fun ℓ h => by rw [hst] at h; cases h) rfl
      have hBp := mem_of_statusOf_eq_dead hst
      have hna : t ∉ activeSet xp.1.1 π := fun h => by
        rw [(statusOf_eq_active_iff xp.1.1).2 ((hact xp.1.1).1 h)] at hst
        cases hst
      have hh₀ : hitPart (HitsAt x d z) S xp = 0 := by simp [hitPart, hS₀]
      have hm₀ : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = 0 :=
        ite_eq_right fun h => h.2 hBp
      simp only [ghostTerm_eq q hh₀ hm₀, ite_eq_left hdes, hst, localStatus, ghostWeight_idle q hh₀]
      norm_num
      exact (lifeValue_dead hna).symm
    | pending ℓ =>
      obtain ⟨xp', hxp', hS'⟩ := exists_of_statusOf_eq_pending hst
      have hℓ : desLine z act S Bn xp.1.1 = ℓ := by rw [desLine, hst]
      have hxx : xp' = xp := Subtype.ext (hxp'.trans (Prod.ext rfl (hdes.trans hℓ).symm))
      rw [hxx] at hS' hxp'
      have hS₁ : S xp = 1 := le_antisymm (hS.le_one xp) (Nat.one_le_iff_ne_zero.2 hS')
      have hBp : xp.1.1 ∈ Bn := hS.pend_mem xp hS'
      have hna : t ∉ activeSet xp.1.1 π := fun h => by
        rw [(statusOf_eq_active_iff xp.1.1).2 ((hact xp.1.1).1 h)] at hst
        cases hst
      have hm₀ : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = 0 :=
        ite_eq_right fun h => h.2 hBp
      have hℓ' : xp.1.2 = ℓ := congrArg Prod.snd hxp'
      by_cases hhit : HitsAt x d z xp
      · have hh₁ : hitPart (HitsAt x d z) S xp = 1 := by simp [hitPart, hhit, hS₁]
        have hLt : pathLines xp.1.1 π t = ℓ := by rw [hline, ← hℓ']; exact hhit
        simp only [ghostTerm_eq q hh₁ hm₀, ite_eq_left hdes, hst, localStatus,
          ghostWeight_survive q hq hh₁, ghostWeight_delete q hq hh₁]
        norm_num
        rw [primeLife, primePost, primePost, ← hLt, lifeValue_pending_hit hna ht]
        ring
      · have hh₀ : hitPart (HitsAt x d z) S xp = 0 := by simp [hitPart, hhit]
        have hLt : ℓ ≠ pathLines xp.1.1 π t := by
          rw [hline, ← hℓ']
          exact fun h => hhit h.symm
        simp only [ghostTerm_eq q hh₀ hm₀, ite_eq_left hdes, hst, localStatus,
          ghostWeight_idle q hh₀]
        norm_num
        exact (lifeValue_pending_miss hna ht hLt).symm
    | unborn =>
      have hS₀ : S xp = 0 := eq_zero_of_statusOf hS (fun ℓ h => by rw [hst] at h; cases h) rfl
      have hBp := notMem_of_statusOf_eq_unborn hst
      have hna : t ∉ activeSet xp.1.1 π := fun h => by
        rw [(statusOf_eq_active_iff xp.1.1).2 ((hact xp.1.1).1 h)] at hst
        cases hst
      have hℓ : desLine z act S Bn xp.1.1 = lineOf xp.1.1 z := by rw [desLine, hst]
      have hhit : HitsAt x d z xp := (hdes.trans hℓ).symm
      have hh₀ : hitPart (HitsAt x d z) S xp = 0 := by simp [hitPart, hS₀]
      have hm₁ : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = 1 := ite_eq_left ⟨hhit, hBp⟩
      simp only [ghostTerm_eq q hh₀ hm₁, ite_eq_left hdes, hst, localStatus,
        ghostWeight_idle q hh₀, ghostWeight_create q hq hVp hh₀]
      norm_num
      rw [primeLife, primePost, primePost, lifeValue_unborn hLp hA hna ht, hline]
      ring
  · rw [ite_eq_right hdes]
    have hS₀ : S xp = 0 := by
      by_contra h
      exact hdes (desLine_of_pend hS z h).symm
    have hh₀ : hitPart (HitsAt x d z) S xp = 0 := by simp [hitPart, hS₀]
    have hm₀ : (if HitsAt x d z xp ∧ xp.1.1 ∉ Bn then 1 else 0) = 0 := by
      refine ite_eq_right fun h => hdes ?_
      have hna : ¬∃ i k, act i k = xp.1.1 := fun ⟨i, k, hk⟩ => h.2 (hk ▸ hS.act_mem i k)
      have hnp : ∀ y : Particle x d, y.1.1 = xp.1.1 → S y = 0 := fun y hy => by
        by_contra h0
        exact h.2 (hy ▸ hS.pend_mem y h0)
      rw [desLine, statusOf_of_none hna hnp, ite_eq_right h.2]
      exact h.1.symm
    simp only [ghostTerm_eq q hh₀ hm₀, ite_eq_right hdes, ghostWeight_idle q hh₀]
    norm_num
open scoped Classical in
theorem ghost_stage (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (hB : (bandPrimes x d).card ≤ B) {N t : ℕ}
    (ht : t ≤ N) (π : Fin (N + 1) → FreeState x d Y d₀ u v r) (s : ChainState x d Y d₀ u v r B)
    {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn)
    (hline : ∀ p, pathLines p π t = lineOf p s.1.1)
    (hact : ∀ p, t ∈ activeSet p π ↔ ∃ i h, s.2.1.1 i h = p) :
    ∑ g ∈ multBox B ×ˢ multBox B, visitWeight q N t s g *
        (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
        postProd q N π t s.2.1.1 (ghostMem s.2.2.1 g) (Bn + batchBirths g.2) =
      lifeProd q N π t s.2.1.1 s.2.2.1 Bn := by
  rw [sum_congr rfl fun g _ => ghost_summand_eq_prod q hB N t π s hS g, sum_multBox_prod,
    prod_congr rfl fun xp _ => sum_ghostTerm q hq hdisj hV hB ht π hS hline hact xp]
  convert prod_particles_ite _ (fun p hp => desLine_le (act := s.2.1.1) s.1.1 s.2.2.1 Bn hp)
    (fun p => primeLife q N π p t (statusOf s.2.1.1 s.2.2.1 Bn p)) using 1
  rw [lifeProd]
end GhostStage
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section EdgeStage
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d Y d₀ u v r B}
theorem sum_finset_prod_decide (H: Fin K → Bool → ℝ) :
    ∑ St : Finset (Fin K), ∏ i, H i (decide (i ∈ St)) = ∏ i, (H i true + H i false) := by
  classical
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun St _ => ?_
  rw [← prod_filter_mul_prod_filter_not univ fun i => i ∈ St]
  congr 1
  · rw [filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun i hi => by simp [hi]
  · rw [show univ.filter (fun i => i ∉ St) = univ \ St by ext; simp]
    exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]
section Choice
variable {s: ChainState x d Y d₀ u v r B} {c₀: FreeChoice x d Y d₀ u v r}
abbrev leavePrime (s: ChainState x d Y d₀ u v r B) (c₀: FreeChoice x d Y d₀ u v r)
    (i : Fin K) : ℕ :=
  edgeSrc s (toEdge₀ c₀) i (Fin.last _)
theorem leavePrime_mem_band (i: Fin K): leavePrime s c₀ i ∈ band x (d.a i) :=
  mem_band_of_mem_lists s.2.1.2 i _
theorem enterPrime_mem_band (hc₀: c₀ ∈ freeChoices x d Y d₀ u v r) (i: Fin K) :
    c₀.2.2.1 i ∈ band x (d.a i) := by
  simp only [freeChoices, mem_product, Fintype.mem_piFinset] at hc₀
  exact hc₀.2.2.1 i
theorem mem_bandPrimes_of_band {i: Fin K} {p: ℕ} (hp: p ∈ band x (d.a i)) :
    p ∈ bandPrimes x d :=
  mem_biUnion.2 ⟨i, mem_univ _, hp⟩
theorem eq_of_mem_band (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {i j : Fin K} {p : ℕ} (hi : p ∈ band x (d.a i)) (hj : p ∈ band x (d.a j)) : i = j := by
  by_contra h
  exact disjoint_left.1 (hdisj i j h) hi hj
def promPart (hc₀: c₀ ∈ freeChoices x d Y d₀ u v r) (i: Fin K): Particle x d :=
  ⟨(c₀.2.2.1 i, lineOf (c₀.2.2.1 i) c₀.2.1.1), mem_particles.2
    ⟨mem_bandPrimes_of_band (enterPrime_mem_band hc₀ i),
      lineOf_le (prime_of_mem_bandPrimes (mem_bandPrimes_of_band
        (enterPrime_mem_band hc₀ i))).pos _⟩⟩
def storePart (s: ChainState x d Y d₀ u v r B) (c₀: FreeChoice x d Y d₀ u v r) (i: Fin K) :
    Particle x d :=
  ⟨(leavePrime s c₀ i, lineOf (leavePrime s c₀ i) s.1.1), mem_particles.2
    ⟨mem_bandPrimes_of_band (leavePrime_mem_band i),
      lineOf_le (prime_of_mem_bandPrimes (mem_bandPrimes_of_band
        (leavePrime_mem_band i))).pos _⟩⟩
theorem memLabelWeight_toEdge (hc₀: c₀ ∈ freeChoices x d Y d₀ u v r) (N: ℕ)
    (St : Finset (Fin K)) (fl : Fin K → Bool) (i : Fin K) :
    memLabelWeight q x d N s.2.2.1 (toEdge c₀ St fl) i =
      if fl i then (s.2.2.1 (promPart hc₀ i) : ℝ) else birthConst q N (c₀.2.2.1 i) := by
  classical
  by_cases hf : fl i = true
  · rw [memLabelWeight, ite_eq_left (show ((toEdge c₀ St fl).2.2.2.1 i).2 = true from hf),
      ite_eq_left hf, Fintype.sum_eq_single (promPart hc₀ i)]
    · exact ite_eq_left rfl
    · exact fun xp hxp => ite_eq_right fun h => hxp (Subtype.ext h)
  · simp only [memLabelWeight, toEdge, hf, ite_false, Bool.false_eq_true]
    rfl
theorem edgeMem_toEdge (St: Finset (Fin K)) (fl: Fin K → Bool) (xp: Particle x d) :
    edgeMem s (toEdge c₀ St fl) xp = s.2.2.1 xp -
      (univ.filter fun i => fl i = true ∧
        (c₀.2.2.1 i, lineOf (c₀.2.2.1 i) c₀.2.1.1) = xp.1).card +
      (St.filter fun i => (leavePrime s c₀ i, lineOf (leavePrime s c₀ i) s.1.1) = xp.1).card :=
  rfl
theorem freshBirths_toEdge (St: Finset (Fin K)) (fl: Fin K → Bool) :
    freshBirths (toEdge c₀ St fl) = ∑ i, if fl i then 0 else {c₀.2.2.1 i} :=
  rfl
section Admissible
variable (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
  (hc₀ : c₀ ∈ freeChoices x d Y d₀ u v r) (hv : FreeValid x d Y d₀ u v r B s (toEdge₀ c₀))
include hdisj in
theorem leavePrime_injective: Function.Injective (leavePrime s c₀) := fun i j h =>
  eq_of_mem_band hdisj (leavePrime_mem_band i) (h ▸ leavePrime_mem_band j)
include hdisj hc₀ in
theorem enterPrime_injective: Function.Injective fun i => c₀.2.2.1 i := fun i j h =>
  eq_of_mem_band hdisj (enterPrime_mem_band hc₀ i) ((show c₀.2.2.1 i = c₀.2.2.1 j from h) ▸
    enterPrime_mem_band hc₀ j)
include hv in
theorem enterPrime_ne_leavePrime (i j: Fin K): c₀.2.2.1 i ≠ leavePrime s c₀ j :=
  hv.2.1 i j _
include hv in
theorem enterPrime_not_act (i: Fin K): ¬∃ i' h, s.2.1.1 i' h = c₀.2.2.1 i :=
  ((enter_iff hv _).2 ⟨i, rfl⟩).1
include hv in
theorem enterPrime_tgt (i: Fin K): ∃ i' h, edgeTgt s (toEdge₀ c₀) i' h = c₀.2.2.1 i :=
  ((enter_iff hv _).2 ⟨i, rfl⟩).2
include hdisj hv in
theorem leavePrime_not_tgt (i: Fin K) :
    ¬∃ i' h, edgeTgt s (toEdge₀ c₀) i' h = leavePrime s c₀ i :=
  ((leave_iff hv hdisj _).2 ⟨i, rfl⟩).2
end Admissible
end Choice
section Memory
variable {s: ChainState x d Y d₀ u v r B} {c₀: FreeChoice x d Y d₀ u v r}
  (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
  (hc₀ : c₀ ∈ freeChoices x d Y d₀ u v r) (hv : FreeValid x d Y d₀ u v r B s (toEdge₀ c₀))
  {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn)
def EdgeGood (hc₀: c₀ ∈ freeChoices x d Y d₀ u v r) (Bn: Multiset ℕ) (fl: Fin K → Bool) :
    Prop :=
  ∀ i, (fl i = true → s.2.2.1 (promPart hc₀ i) ≠ 0) ∧ (fl i = false → c₀.2.2.1 i ∉ Bn)
open scoped Classical in
include hdisj hv hS in
theorem edgeMem_eq (St: Finset (Fin K)) (fl: Fin K → Bool) (xp: Particle x d) :
    edgeMem s (toEdge c₀ St fl) xp =
      if ∃ i ∈ St, storePart s c₀ i = xp then 1
      else if ∃ i, fl i = true ∧ promPart hc₀ i = xp then 0 else s.2.2.1 xp := by
  rw [edgeMem_toEdge]
  set P := (univ.filter fun i => fl i = true ∧
    (c₀.2.2.1 i, lineOf (c₀.2.2.1 i) c₀.2.1.1) = xp.1).card
  set Q := (St.filter fun i => (leavePrime s c₀ i, lineOf (leavePrime s c₀ i) s.1.1) = xp.1).card
  have hP₁ : P ≤ 1 := card_le_one.2 fun i hi j hj => enterPrime_injective hdisj hc₀
    (congrArg Prod.fst (((mem_filter.1 hi).2.2).trans (mem_filter.1 hj).2.2.symm))
  have hQ₁ : Q ≤ 1 := card_le_one.2 fun i hi j hj => leavePrime_injective hdisj
    (congrArg Prod.fst (((mem_filter.1 hi).2).trans (mem_filter.1 hj).2.symm))
  have hS₁ := hS.le_one xp
  by_cases hst : ∃ i ∈ St, storePart s c₀ i = xp
  · obtain ⟨i, hi, rfl⟩ := hst
    rw [ite_eq_left ⟨i, hi, rfl⟩]
    have hS₀ : s.2.2.1 (storePart s c₀ i) = 0 := by
      by_contra h
      exact hS.pend_inactive _ h ⟨i, _, rfl⟩
    have hP₀ : P = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h =>
      enterPrime_ne_leavePrime hv j i (congrArg Prod.fst h.2))
    have hQ₀ : Q ≠ 0 := card_ne_zero.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩
    rw [hS₀, hP₀]
    omega
  · rw [ite_eq_right hst]
    have hQ₀ : Q = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi h =>
      hst ⟨i, hi, Subtype.ext h⟩)
    rw [hQ₀, add_zero]
    by_cases hpr : ∃ i, fl i = true ∧ promPart hc₀ i = xp
    · obtain ⟨i, hfi, rfl⟩ := hpr
      rw [ite_eq_left ⟨i, hfi, rfl⟩]
      have hP₀ : P ≠ 0 := card_ne_zero.2 ⟨i, mem_filter.2 ⟨mem_univ _, hfi, rfl⟩⟩
      omega
    · rw [ite_eq_right hpr]
      have hP₀ : P = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h =>
        hpr ⟨i, h.1, Subtype.ext h.2⟩)
      rw [hP₀, Nat.sub_zero]
open scoped Classical in
theorem count_freshBirths (St: Finset (Fin K)) (fl: Fin K → Bool) (p: ℕ) :
    Multiset.count p (freshBirths (toEdge c₀ St fl)) =
      (univ.filter fun i => fl i = false ∧ c₀.2.2.1 i = p).card := by
  rw [freshBirths_toEdge, Multiset.count_sum', card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hf : fl i = true
  · simp [hf]
  · simp [hf, Multiset.count_singleton, eq_comm]
open scoped Classical in
include hdisj hc₀ hv hS in
theorem consistent_edgeMem (St: Finset (Fin K)) {fl: Fin K → Bool}
    (hg : EdgeGood (s := s) hc₀ Bn fl) :
    Consistent (edgeTgt s (toEdge c₀ St fl)) (edgeMem s (toEdge c₀ St fl))
      (Bn + freshBirths (toEdge c₀ St fl)) := by
  have hmem := edgeMem_eq hdisj hc₀ hv hS St fl
  have htgt : edgeTgt s (toEdge c₀ St fl) = edgeTgt s (toEdge₀ c₀) := rfl
  have hprom : ∀ i, fl i = true → c₀.2.2.1 i ∈ Bn := fun i hfi =>
    hS.pend_mem (promPart hc₀ i) ((hg i).1 hfi)
  have hfresh : ∀ i, fl i = false → c₀.2.2.1 i ∈ freshBirths (toEdge c₀ St fl) := fun i hfi => by
    rw [← Multiset.count_pos, count_freshBirths]
    exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hfi, rfl⟩⟩
  have hnz : ∀ xp, edgeMem s (toEdge c₀ St fl) xp ≠ 0 →
      (∃ i ∈ St, storePart s c₀ i = xp) ∨
        ((¬∃ i, fl i = true ∧ promPart hc₀ i = xp) ∧ s.2.2.1 xp ≠ 0) := by
    intro xp h
    rw [hmem] at h
    by_cases hst : ∃ i ∈ St, storePart s c₀ i = xp
    · exact Or.inl hst
    · rw [ite_eq_right hst] at h
      by_cases hpr : ∃ i, fl i = true ∧ promPart hc₀ i = xp
      · rw [ite_eq_left hpr] at h
        exact absurd rfl h
      · rw [ite_eq_right hpr] at h
        exact Or.inr ⟨hpr, h⟩
  refine ⟨?_, ?_, fun xp => ?_, fun xp h => ?_, fun xp h => ?_, fun xp xp' h h' hp => ?_⟩
  ·
    refine Multiset.nodup_iff_count_le_one.2 fun p => ?_
    rw [Multiset.count_add, count_freshBirths]
    have h₁ := Multiset.nodup_iff_count_le_one.1 hS.nodup p
    have h₂ : (univ.filter fun i => fl i = false ∧ c₀.2.2.1 i = p).card ≤ 1 :=
      card_le_one.2 fun i hi j hj => enterPrime_injective hdisj hc₀
        ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm)
    by_cases h₃ : (univ.filter fun i => fl i = false ∧ c₀.2.2.1 i = p).card = 0
    · omega
    · obtain ⟨i, hi⟩ := card_ne_zero.1 h₃
      obtain ⟨-, hfi, rfl⟩ := mem_filter.1 hi
      rw [Multiset.count_eq_zero.2 ((hg i).2 hfi)]
      omega
  ·
    intro i h
    rcases (mem_edgeTgt_iff s _ _).1 ⟨i, h, rfl⟩ with ⟨i', k, hk⟩ | ⟨i', hi'⟩
    · rw [← hk]
      exact Multiset.mem_add.2 (Or.inl (hS.act_mem _ _))
    · rw [← hi']
      cases hfi : fl i'
      · exact Multiset.mem_add.2 (Or.inr (hfresh i' hfi))
      · exact Multiset.mem_add.2 (Or.inl (hprom i' hfi))
  · rw [hmem]
    have := hS.le_one xp
    split_ifs <;> omega
  · rcases hnz xp h with ⟨i, -, rfl⟩ | ⟨-, h₀⟩
    · exact Multiset.mem_add.2 (Or.inl (hS.act_mem i _))
    · exact Multiset.mem_add.2 (Or.inl (hS.pend_mem xp h₀))
  · rcases hnz xp h with ⟨i, -, rfl⟩ | ⟨hpr, h₀⟩
    · rw [htgt]
      exact leavePrime_not_tgt hdisj hv i
    ·
      intro hin
      rw [htgt] at hin
      obtain ⟨j, hj⟩ := (enter_iff hv _).1 ⟨hS.pend_inactive xp h₀, hin⟩
      cases hfj : fl j
      · exact (hg j).2 hfj (by rw [show c₀.2.2.1 j = xp.1.1 from hj]; exact hS.pend_mem xp h₀)
      · exact hpr ⟨j, hfj, hS.pend_unique _ _ ((hg j).1 hfj) h₀ hj⟩
  · rcases hnz xp h with ⟨i, -, rfl⟩ | ⟨-, h₀⟩ <;> rcases hnz xp' h' with ⟨j, -, rfl⟩ | ⟨-, h₀'⟩
    · rw [leavePrime_injective hdisj hp]
    · exact absurd ⟨i, _, hp⟩ (hS.pend_inactive _ h₀')
    · exact absurd ⟨j, _, hp.symm⟩ (hS.pend_inactive _ h₀)
    · exact hS.pend_unique xp xp' h₀ h₀' hp
open scoped Classical in
include hdisj hc₀ hv hS in
theorem statusOf_edge (St: Finset (Fin K)) {fl: Fin K → Bool} (hg: EdgeGood (s := s) hc₀ Bn fl)
    (p : ℕ) :
    statusOf (edgeTgt s (toEdge c₀ St fl)) (edgeMem s (toEdge c₀ St fl))
        (Bn + freshBirths (toEdge c₀ St fl)) p =
      if ∃ i, c₀.2.2.1 i = p then .active
      else if h : ∃ i, leavePrime s c₀ i = p then
        (if h.choose ∈ St then .pending (lineOf p s.1.1) else .dead)
      else statusOf s.2.1.1 s.2.2.1 Bn p := by
  have hc := consistent_edgeMem hdisj hc₀ hv hS St hg
  have hmem := edgeMem_eq hdisj hc₀ hv hS St fl
  have htgt : edgeTgt s (toEdge c₀ St fl) = edgeTgt s (toEdge₀ c₀) := rfl
  by_cases ha : ∃ i, c₀.2.2.1 i = p
  · rw [ite_eq_left ha, statusOf_eq_active_iff, htgt]
    obtain ⟨i, rfl⟩ := ha
    exact enterPrime_tgt hv i
  rw [ite_eq_right ha]
  by_cases hb : ∃ i, leavePrime s c₀ i = p
  · rw [dite_eq_left hb]
    obtain hi := hb.choose_spec
    set i := hb.choose
    have hna : ¬∃ i' h, edgeTgt s (toEdge c₀ St fl) i' h = p := by
      rw [htgt, ← hi]
      exact leavePrime_not_tgt hdisj hv i
    by_cases hiSt : i ∈ St
    · rw [ite_eq_left hiSt]
      have h1 : edgeMem s (toEdge c₀ St fl) (storePart s c₀ i) ≠ 0 := by
        rw [hmem, ite_eq_left ⟨i, hiSt, rfl⟩]
        exact one_ne_zero
      rw [← hi]
      exact statusOf_of_pend hc h1
    · rw [ite_eq_right hiSt, statusOf_of_none hna fun xp hxp => ?_, ite_eq_left ?_]
      · rw [← hi]
        exact Multiset.mem_add.2 (Or.inl (hS.act_mem i _))
      · rw [hmem]
        have hst : ¬∃ j ∈ St, storePart s c₀ j = xp := fun ⟨j, hj, hjx⟩ => hiSt (by
          have : leavePrime s c₀ j = leavePrime s c₀ i := (congrArg (·.1.1) hjx).trans
            (hxp.trans hi.symm)
          rwa [← leavePrime_injective hdisj this])
        rw [ite_eq_right hst]
        split_ifs
        · rfl
        · by_contra h0
          exact hS.pend_inactive xp h0 ⟨i, _, hi.trans hxp.symm⟩
  · rw [dite_eq_right hb]
    refine (statusOf_congr hS hc ?_ (fun xp hxp => ?_) ?_).symm
    · rw [htgt]
      constructor
      · intro h
        by_contra h'
        exact hb ((leave_iff hv hdisj p).1 ⟨h, h'⟩)
      · intro h
        by_contra h'
        exact ha ((enter_iff hv p).1 ⟨h', h⟩)
    · rw [hmem, ite_eq_right fun ⟨j, _, hj⟩ => hb ⟨j, (congrArg (·.1.1) hj).trans hxp⟩,
        ite_eq_right fun ⟨j, _, hj⟩ => ha ⟨j, (congrArg (·.1.1) hj).trans hxp⟩]
    · rw [Multiset.mem_add]
      refine ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
      rw [← Multiset.count_pos, count_freshBirths] at h'
      obtain ⟨i, hi⟩ := card_pos.1 h'
      exact ha ⟨i, (mem_filter.1 hi).2.2⟩
def restPrimes (s: ChainState x d Y d₀ u v r B) (c₀: FreeChoice x d Y d₀ u v r): Finset ℕ :=
  bandPrimes x d \ (univ.image (leavePrime s c₀) ∪ univ.image fun i => c₀.2.2.1 i)
include hdisj hc₀ hv in
theorem prod_bandPrimes_split (f: ℕ → ℝ) :
    ∏ p ∈ bandPrimes x d, f p =
      (∏ p ∈ restPrimes s c₀, f p) * (∏ i, f (leavePrime s c₀ i)) * ∏ i, f (c₀.2.2.1 i) := by
  classical
  have hsub : univ.image (leavePrime s c₀) ∪ (univ.image fun i => c₀.2.2.1 i) ⊆ bandPrimes x d := by
    intro p hp
    rcases mem_union.1 hp with h | h <;> obtain ⟨i, -, rfl⟩ := mem_image.1 h
    · exact mem_bandPrimes_of_band (leavePrime_mem_band i)
    · exact mem_bandPrimes_of_band (enterPrime_mem_band hc₀ i)
  have hdis : Disjoint (univ.image (leavePrime s c₀)) (univ.image fun i => c₀.2.2.1 i) := by
    refine disjoint_left.2 fun p h h' => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 h
    obtain ⟨j, -, hj⟩ := mem_image.1 h'
    exact enterPrime_ne_leavePrime hv j i hj
  rw [← prod_sdiff hsub, prod_union hdis, prod_image fun i _ j _ h => leavePrime_injective hdisj h,
    prod_image fun i _ j _ h => enterPrime_injective hdisj hc₀ h, restPrimes]
  ring
open scoped Classical in
include hdisj hc₀ hv hS in
theorem edge_summand_eq_prod (hB: (bandPrimes x d).card ≤ B) (N t: ℕ)
    (π : Fin (N + 1) → FreeState x d Y d₀ u v r) (St : Finset (Fin K)) (fl : Fin K → Bool) :
    (if MemValid x d Y d₀ u v r B s (toEdge c₀ St fl) then
        ∏ i, memLabelWeight q x d N s.2.2.1 (toEdge c₀ St fl) i else 0) *
      (if (Bn + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
      lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl)) (edgeMem s (toEdge c₀ St fl))
        (Bn + freshBirths (toEdge c₀ St fl)) =
    (∏ p ∈ restPrimes s c₀, primeLife q N π p (t + 1) (statusOf s.2.1.1 s.2.2.1 Bn p)) *
      ∏ i, (primeLife q N π (leavePrime s c₀ i) (t + 1)
          (if i ∈ St then .pending (lineOf (leavePrime s c₀ i) s.1.1) else .dead) *
        ((if fl i then (s.2.2.1 (promPart hc₀ i) : ℝ)
          else if c₀.2.2.1 i ∈ Bn then 0 else birthConst q N (c₀.2.2.1 i)) *
          primeLife q N π (c₀.2.2.1 i) (t + 1) .active)) := by
  by_cases hg : EdgeGood (s := s) hc₀ Bn fl
  · have hc := consistent_edgeMem hdisj hc₀ hv hS St hg
    have hm : MemValid x d Y d₀ u v r B s (toEdge c₀ St fl) := by
      refine ⟨fun i hfi => ⟨promPart hc₀ i, rfl, Nat.one_le_iff_ne_zero.2 ((hg i).1 hfi)⟩,
        fun i _ => (storePart s c₀ i).2, mem_memStates.2 ((memSize_le_card hc).trans hB)⟩
    rw [ite_eq_left hm, ite_eq_left hc.nodup, mul_one, lifeProd,
      prod_bandPrimes_split hdisj hc₀ hv]
    have hrest : ∀ p ∈ restPrimes s c₀, statusOf (edgeTgt s (toEdge c₀ St fl))
        (edgeMem s (toEdge c₀ St fl)) (Bn + freshBirths (toEdge c₀ St fl)) p =
          statusOf s.2.1.1 s.2.2.1 Bn p := by
      intro p hp
      have hp' := (mem_sdiff.1 hp).2
      rw [statusOf_edge hdisj hc₀ hv hS St hg, ite_eq_right fun ⟨i, hi⟩ => hp' (mem_union.2
        (Or.inr (mem_image.2 ⟨i, mem_univ _, hi⟩))), dite_eq_right fun ⟨i, hi⟩ => hp'
        (mem_union.2 (Or.inl (mem_image.2 ⟨i, mem_univ _, hi⟩)))]
    have hleave : ∀ i, statusOf (edgeTgt s (toEdge c₀ St fl))
        (edgeMem s (toEdge c₀ St fl)) (Bn + freshBirths (toEdge c₀ St fl)) (leavePrime s c₀ i) =
          if i ∈ St then .pending (lineOf (leavePrime s c₀ i) s.1.1) else .dead := by
      intro i
      have hb : ∃ j, leavePrime s c₀ j = leavePrime s c₀ i := ⟨i, rfl⟩
      rw [statusOf_edge hdisj hc₀ hv hS St hg, ite_eq_right fun ⟨j, hj⟩ =>
        enterPrime_ne_leavePrime hv j i hj, dite_eq_left hb,
        leavePrime_injective hdisj hb.choose_spec]
    have henter : ∀ i, statusOf (edgeTgt s (toEdge c₀ St fl))
        (edgeMem s (toEdge c₀ St fl)) (Bn + freshBirths (toEdge c₀ St fl)) (c₀.2.2.1 i) =
          .active := fun i => by
      rw [statusOf_edge hdisj hc₀ hv hS St hg, ite_eq_left ⟨i, rfl⟩]
    rw [prod_congr (s₁ := restPrimes s c₀) rfl fun p hp =>
      congrArg (primeLife q N π p (t + 1)) (hrest p hp)]
    simp only [hleave, henter]
    have hw : ∀ i, memLabelWeight q x d N s.2.2.1 (toEdge c₀ St fl) i =
        if fl i then (s.2.2.1 (promPart hc₀ i) : ℝ)
        else if c₀.2.2.1 i ∈ Bn then 0 else birthConst q N (c₀.2.2.1 i) := fun i => by
      rw [memLabelWeight_toEdge q hc₀]
      cases hfi : fl i
      · simp [(hg i).2 hfi]
      · rfl
    simp only [hw, prod_mul_distrib]
    ring
  ·
    simp only [EdgeGood, not_forall] at hg
    obtain ⟨i, hi⟩ := hg
    have hR : (if fl i then (s.2.2.1 (promPart hc₀ i) : ℝ)
        else if c₀.2.2.1 i ∈ Bn then 0 else birthConst q N (c₀.2.2.1 i)) = 0 := by
      cases hfi : fl i
      · have : c₀.2.2.1 i ∈ Bn := by
          by_contra h
          exact hi ⟨fun h' => by simp [hfi] at h', fun _ => h⟩
        simp [this]
      · have : s.2.2.1 (promPart hc₀ i) = 0 := by
          by_contra h
          exact hi ⟨fun _ => h, fun h' => by simp [hfi] at h'⟩
        simp [this]
    refine Eq.trans ?_ (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)).symm
    swap
    · rw [hR, zero_mul, mul_zero]
    by_cases hfi : fl i
    ·
      have hm : ¬MemValid x d Y d₀ u v r B s (toEdge c₀ St fl) := by
        rintro ⟨hm, -, -⟩
        obtain ⟨xp, hxp, h1⟩ := hm i hfi
        have : xp = promPart hc₀ i := Subtype.ext hxp
        subst this
        exact hi ⟨fun _ => (Nat.one_le_iff_ne_zero.1 h1), fun h => by simp [hfi] at h⟩
      rw [ite_eq_right hm, zero_mul, zero_mul]
    ·
      have hB' : c₀.2.2.1 i ∈ Bn := by
        by_contra h
        exact hi ⟨fun h' => absurd h' hfi, fun _ => h⟩
      have hnd : ¬(Bn + freshBirths (toEdge c₀ St fl)).Nodup := by
        intro hnd
        have h₁ := Multiset.nodup_iff_count_le_one.1 hnd (c₀.2.2.1 i)
        rw [Multiset.count_add, count_freshBirths] at h₁
        have h₂ := Multiset.count_pos.2 hB'
        have h₃ : 0 < (univ.filter fun j => fl j = false ∧ c₀.2.2.1 j = c₀.2.2.1 i).card :=
          card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, by simpa using hfi, rfl⟩⟩
        omega
      rw [ite_eq_right hnd, mul_zero, zero_mul]
open scoped Classical in
include hdisj hc₀ hv hS in
theorem edge_stage (hB: (bandPrimes x d).card ≤ B) {N t: ℕ} (htN: t < N)
    (π : Fin (N + 1) → FreeState x d Y d₀ u v r)
    (hline : ∀ p, pathLines p π t = lineOf p s.1.1)
    (hline' : ∀ p, pathLines p π (t + 1) = lineOf p c₀.2.1.1)
    (hact' : ∀ p, t + 1 ∈ activeSet p π ↔ ∃ i h, edgeTgt s (toEdge₀ c₀) i h = p) :
    ∑ St : Finset (Fin K), ∑ fl : Fin K → Bool,
      (if MemValid x d Y d₀ u v r B s (toEdge c₀ St fl) then
          ∏ i, memLabelWeight q x d N s.2.2.1 (toEdge c₀ St fl) i else 0) *
        (if (Bn + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
        lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl)) (edgeMem s (toEdge c₀ St fl))
          (Bn + freshBirths (toEdge c₀ St fl)) =
      postProd q N π t s.2.1.1 s.2.2.1 Bn := by
  set H : Fin K → Bool → ℝ := fun i b => primeLife q N π (leavePrime s c₀ i) (t + 1)
    (if b then .pending (lineOf (leavePrime s c₀ i) s.1.1) else .dead) with hH
  set Λ : Fin K → Bool → ℝ := fun i f => (if f then (s.2.2.1 (promPart hc₀ i) : ℝ)
    else if c₀.2.2.1 i ∈ Bn then 0 else birthConst q N (c₀.2.2.1 i)) *
      primeLife q N π (c₀.2.2.1 i) (t + 1) .active with hΛ
  set R := ∏ p ∈ restPrimes s c₀, primeLife q N π p (t + 1) (statusOf s.2.1.1 s.2.2.1 Bn p)
  have hsum : ∀ St : Finset (Fin K), ∀ fl : Fin K → Bool,
      (if MemValid x d Y d₀ u v r B s (toEdge c₀ St fl) then
          ∏ i, memLabelWeight q x d N s.2.2.1 (toEdge c₀ St fl) i else 0) *
        (if (Bn + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
        lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl)) (edgeMem s (toEdge c₀ St fl))
          (Bn + freshBirths (toEdge c₀ St fl)) =
      R * ((∏ i, H i (decide (i ∈ St))) * ∏ i, Λ i (fl i)) := by
    intro St fl
    rw [edge_summand_eq_prod q hdisj hc₀ hv hS hB N t π St fl, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [hH, hΛ, decide_eq_true_eq]
  simp only [hsum, ← mul_sum, ← sum_mul]
  rw [sum_finset_prod_decide, ← Fintype.prod_sum]
  simp only [Fintype.sum_bool]
  rw [postProd, prod_bandPrimes_split hdisj hc₀ hv, mul_assoc]
  have hN : t + 1 ≤ N := htN
  have hA := fun p => activeSet_subset p π
  congr 1
  ·
    refine prod_congr rfl fun p hp => ?_
    have hp' := (mem_sdiff.1 hp).2
    have hnb : ¬∃ i, leavePrime s c₀ i = p := fun ⟨i, hi⟩ =>
      hp' (mem_union.2 (Or.inl (mem_image.2 ⟨i, mem_univ _, hi⟩)))
    have hna : ¬∃ i, c₀.2.2.1 i = p := fun ⟨i, hi⟩ =>
      hp' (mem_union.2 (Or.inr (mem_image.2 ⟨i, mem_univ _, hi⟩)))
    by_cases hact₀ : ∃ i h, s.2.1.1 i h = p
    · have hstay : ∃ i h, edgeTgt s (toEdge₀ c₀) i h = p := by
        by_contra h
        exact hnb ((leave_iff hv hdisj p).1 ⟨hact₀, h⟩)
      rw [(statusOf_eq_active_iff p).2 hact₀, primePost, primeLife, postValue_stay]
      rw [hline', hline]
      exact (lineOf_eq_of_stay hv (prime_of_mem_bandPrimes (mem_sdiff.1 hp).1) hact₀ hstay).symm
    · have hidle : t + 1 ∉ activeSet p π := fun h =>
        hna ((enter_iff hv p).1 ⟨hact₀, (hact' p).1 h⟩)
      rw [primePost, primeLife, postValue_idle hidle]
      exact fun h => hact₀ ((statusOf_eq_active_iff p).1 h)
  congr 1
  ·
    refine prod_congr rfl fun i _ => ?_
    have hst : statusOf s.2.1.1 s.2.2.1 Bn (leavePrime s c₀ i) = .active :=
      (statusOf_eq_active_iff _).2 ⟨i, _, rfl⟩
    rw [hst, primePost, postValue_leave, hline]
    rfl
  ·
    refine prod_congr rfl fun i _ => ?_
    have hin : t + 1 ∈ activeSet (c₀.2.2.1 i) π := (hact' _).2 (enterPrime_tgt hv i)
    simp only [hΛ, ite_true, Bool.false_eq_true, ite_false, ← add_mul]
    cases hst : statusOf s.2.1.1 s.2.2.1 Bn (c₀.2.2.1 i) with
    | active => exact absurd ((statusOf_eq_active_iff _).1 hst) (enterPrime_not_act hv i)
    | pending ℓ =>
      obtain ⟨xp, hxp, hS₀⟩ := exists_of_statusOf_eq_pending hst
      have hB' : c₀.2.2.1 i ∈ Bn := by
        have := hS.pend_mem xp hS₀
        rwa [show xp.1.1 = c₀.2.2.1 i from congrArg Prod.fst hxp] at this
      rw [primePost, postValue_enter_pending hin hN, ite_eq_left hB', add_zero, hline']
      congr 1
      by_cases hℓ : ℓ = lineOf (c₀.2.2.1 i) c₀.2.1.1
      · have : promPart hc₀ i = xp := Subtype.ext (by rw [hxp, hℓ]; rfl)
        rw [ite_eq_left hℓ, this, le_antisymm (hS.le_one xp) (Nat.one_le_iff_ne_zero.2 hS₀)]
        simp
      · rw [ite_eq_right hℓ]
        have : s.2.2.1 (promPart hc₀ i) = 0 := by
          by_contra h
          have := hS.pend_unique _ _ h hS₀ (by rw [hxp]; rfl)
          exact hℓ ((congrArg Prod.snd hxp).symm.trans
            (congrArg (fun y : Particle x d => y.1.2) this).symm)
        simp [this]
    | dead =>
      have h0 : s.2.2.1 (promPart hc₀ i) = 0 :=
        eq_zero_of_statusOf (p := c₀.2.2.1 i) hS (fun ℓ h => by rw [hst] at h; cases h) rfl
      rw [primePost, postValue_enter_dead hin, h0, ite_eq_left (mem_of_statusOf_eq_dead hst)]
      simp
    | unborn =>
      have h0 : s.2.2.1 (promPart hc₀ i) = 0 :=
        eq_zero_of_statusOf (p := c₀.2.2.1 i) hS (fun ℓ h => by rw [hst] at h; cases h) rfl
      rw [primePost, postValue_enter_unborn hin, h0,
        ite_eq_right (notMem_of_statusOf_eq_unborn hst)]
      simp only [Nat.cast_zero, zero_add]
      rfl
end Memory
end EdgeStage
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section Induction
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d Y d₀ u v r B}
open scoped Classical in
def pathsFrom {N: ℕ} (π₀: Fin (N + 1) → FreeState x d Y d₀ u v r) (t: ℕ)
    (a : FreeState x d Y d₀ u v r) : Finset (Fin (N + 1) → FreeState x d Y d₀ u v r) :=
  univ.filter fun π => (∀ j : Fin (N + 1), (j : ℕ) < t → π j = π₀ j) ∧
    ∀ j : Fin (N + 1), (j : ℕ) = t → π j = a
theorem mem_pathsFrom {N: ℕ} {π₀ π: Fin (N + 1) → FreeState x d Y d₀ u v r} {t: ℕ}
    {a : FreeState x d Y d₀ u v r} :
    π ∈ pathsFrom π₀ t a ↔ (∀ j : Fin (N + 1), (j : ℕ) < t → π j = π₀ j) ∧
      ∀ j : Fin (N + 1), (j : ℕ) = t → π j = a := by
  simp [pathsFrom]
def weightFrom {N: ℕ} (π: Fin (N + 1) → FreeState x d Y d₀ u v r) (t: ℕ): ℂ :=
  ∏ j ∈ univ.filter (fun j : Fin N => t ≤ (j : ℕ)),
    (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ (π j.castSucc) (π j.succ)
def endInd {N: ℕ} (π: Fin (N + 1) → FreeState x d Y d₀ u v r): ℂ :=
  if (π (Fin.last N)).1.1.1 = (1, 0) then 1 else 0
theorem apply_of_mem_pathsFrom {N: ℕ} {π₀ π: Fin (N + 1) → FreeState x d Y d₀ u v r} {t: ℕ}
    {a : FreeState x d Y d₀ u v r} (hπ : π ∈ pathsFrom π₀ t a) (ht : t ≤ N) :
    π ⟨t, Nat.lt_succ_of_le ht⟩ = a :=
  (mem_pathsFrom.1 hπ).2 _ rfl
theorem pathLines_of_mem_pathsFrom {N: ℕ} {π₀ π: Fin (N + 1) → FreeState x d Y d₀ u v r}
    {t : ℕ} {a : FreeState x d Y d₀ u v r} (hπ : π ∈ pathsFrom π₀ t a) (ht : t ≤ N) (p : ℕ) :
    pathLines p π t = lineOf p a.1.1.1 := by
  have := pathLines_val p π ⟨t, Nat.lt_succ_of_le ht⟩
  rw [apply_of_mem_pathsFrom hπ ht] at this
  exact this
theorem mem_activeSet_of_mem_pathsFrom {N: ℕ} {π₀ π: Fin (N + 1) → FreeState x d Y d₀ u v r}
    {t : ℕ} {a : FreeState x d Y d₀ u v r} (hπ : π ∈ pathsFrom π₀ t a) (ht : t ≤ N) (p : ℕ) :
    t ∈ activeSet p π ↔ ∃ i h, a.1.2 i h = p := by
  have := mem_activeSet p π ⟨t, Nat.lt_succ_of_le ht⟩
  rw [apply_of_mem_pathsFrom hπ ht] at this
  exact this
theorem sum_pathsFrom_last {N: ℕ} (π₀: Fin (N + 1) → FreeState x d Y d₀ u v r)
    (a : FreeState x d Y d₀ u v r) (F : (Fin (N + 1) → FreeState x d Y d₀ u v r) → ℂ) :
    ∑ π ∈ pathsFrom π₀ N a, F π = F fun j => if (j : ℕ) = N then a else π₀ j := by
  classical
  refine sum_eq_single_of_mem _ ?_ fun π hπ hne => absurd ?_ hne
  · refine mem_pathsFrom.2 ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simp [hj.ne]
    · simp [hj]
  · funext j
    by_cases hj : (j : ℕ) = N
    · simp [hj, (mem_pathsFrom.1 hπ).2 j hj]
    · simp [hj, (mem_pathsFrom.1 hπ).1 j (lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hj)]
theorem weightFrom_last {N: ℕ} (π: Fin (N + 1) → FreeState x d Y d₀ u v r) :
    weightFrom A₀ π N = 1 := by
  rw [weightFrom, filter_false_of_mem fun j _ => not_le.2 j.2, prod_empty]
theorem sum_pathsFrom_succ {N: ℕ} (π₀: Fin (N + 1) → FreeState x d Y d₀ u v r) {t: ℕ}
    (ht : t < N) (a : FreeState x d Y d₀ u v r)
    (F : (Fin (N + 1) → FreeState x d Y d₀ u v r) → ℂ) :
    ∑ π ∈ pathsFrom π₀ t a, weightFrom A₀ π t * F π =
      ∑ b, (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ a b *
        ∑ π ∈ pathsFrom (fun j => if (j : ℕ) = t then a else π₀ j) (t + 1) b,
          weightFrom A₀ π (t + 1) * F π := by
  classical
  set t₁ : Fin (N + 1) := ⟨t + 1, Nat.succ_lt_succ ht⟩
  rw [← sum_fiberwise (pathsFrom π₀ t a) (fun π => π t₁)]
  refine sum_congr rfl fun b _ => ?_
  have hset : (pathsFrom π₀ t a).filter (fun π => π t₁ = b) =
      pathsFrom (fun j => if (j : ℕ) = t then a else π₀ j) (t + 1) b := by
    ext π
    rw [mem_filter, mem_pathsFrom, mem_pathsFrom]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hjt : (j : ℕ) = t
        · simp [hjt, h₂ j hjt]
        · simp [hjt, h₁ j (by omega)]
      · rw [show j = t₁ from Fin.ext hj, h₃]
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, h₂ t₁ rfl⟩
      · have := h₁ j (by omega)
        simpa [hj.ne] using this
      · have := h₁ j (by omega)
        simpa [hj] using this
  rw [hset, mul_sum]
  refine sum_congr rfl fun π hπ => ?_
  have hfilter : univ.filter (fun j : Fin N => t ≤ (j : ℕ)) =
      insert ⟨t, ht⟩ (univ.filter fun j : Fin N => t + 1 ≤ (j : ℕ)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hπt : π (Fin.castSucc ⟨t, ht⟩) = a := by
    have := (mem_pathsFrom.1 hπ).1 ⟨t, by omega⟩ (by simp)
    simpa using this
  have hπt₁ : π (Fin.succ ⟨t, ht⟩) = b := (mem_pathsFrom.1 hπ).2 _ rfl
  rw [weightFrom, hfilter, prod_insert (by simp), hπt, hπt₁, ← weightFrom]
  ring
variable {q} in
theorem dampDefect_le_one (hq: 0 < q) (N j: ℕ): dampDefect q N j ≤ 1 := by
  unfold dampDefect
  split_ifs <;> linarith [Real.sqrt_nonneg q]
variable {q} in
theorem baseline_mul_pos (hq: 0 < q) {N p: ℕ} (hp: N < p) :
    0 < ((p : ℝ) + 1) * baseline q N p := by
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 := by
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => dampDefect_le_one hq N j
      _ = (N : ℝ) + 1 := by simp
  have hp' : (N : ℝ) + 1 < (p : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hp
  have h : ((p : ℝ) + 1) * baseline q N p =
      (p : ℝ) + 1 - ∑ j ∈ range (N + 1), dampDefect q N j := by
    rw [baseline, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h]
  linarith
variable {q} in
theorem birthConst_mul (hq: 0 < q) {N p: ℕ} (hp: N < p) :
    birthConst q N p * ((p : ℝ) + 1 - ∑ j ∈ range (N + 1), dampDefect q N j) = 1 := by
  have h : ((p : ℝ) + 1) * baseline q N p =
      (p : ℝ) + 1 - ∑ j ∈ range (N + 1), dampDefect q N j := by
    rw [baseline, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [birthConst, ← h, inv_mul_cancel₀ (baseline_mul_pos hq hp).ne']
open scoped Classical in
variable {q} in
theorem postProd_last (hq: 0 < q) {N: ℕ} (hbig: ∀ p ∈ bandPrimes x d, N < p)
    (π : Fin (N + 1) → FreeState x d Y d₀ u v r) {J : ℕ} {act : Lists K J}
    {S : Particle x d → ℕ} {Bn : Multiset ℕ} (hS : Consistent act S Bn) :
    postProd q N π N act S Bn = if memSize S = 0 then 1 else 0 := by
  have hval : ∀ p ∈ bandPrimes x d, primePost q N π p N (statusOf act S Bn p) =
      if ∃ ℓ, statusOf act S Bn p = .pending ℓ then 0 else 1 := by
    intro p hp
    rw [primePost, postValue_last (activeSet_subset p π) (birthConst_mul hq (hbig p hp))]
    cases statusOf act S Bn p <;> simp
  rw [postProd, prod_congr rfl hval]
  by_cases hm : memSize S = 0
  · rw [ite_eq_left hm]
    refine prod_eq_one fun p _ => ite_eq_right fun ⟨ℓ, h⟩ => ?_
    obtain ⟨xp, -, hxp⟩ := exists_of_statusOf_eq_pending h
    exact hxp (Nat.eq_zero_of_le_zero (hm ▸ le_memSize S xp))
  · rw [ite_eq_right hm]
    obtain ⟨xp, hxp⟩ : ∃ xp, S xp ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (sum_eq_zero fun xp _ => h xp)
    have hp : xp.1.1 ∈ bandPrimes x d :=
      (mem_particles.1 (show (xp.1.1, xp.1.2) ∈ particles x d from xp.2)).1
    exact prod_eq_zero hp (ite_eq_left ⟨_, statusOf_of_pend hS hxp⟩)
theorem pendingHits_of_memSize_eq_zero {z: ℤ × ℤ} {S: Particle x d → ℕ} (h: memSize S = 0) :
    pendingHits x d z S = 0 :=
  sum_eq_zero fun xp _ => by
    have := Nat.eq_zero_of_le_zero (h ▸ le_memSize S xp)
    simp [this]
theorem chainFree_pos (s: ChainState x d Y d₀ u v r B): (chainFree s).1.1.1 = s.1.1 := rfl
open scoped Classical in
theorem distinctFold_zero_eq (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (hB : (bandPrimes x d).card ≤ B) {N : ℕ}
    (hbig : ∀ p ∈ bandPrimes x d, N < p) (π₀ : Fin (N + 1) → FreeState x d Y d₀ u v r)
    (s : ChainState x d Y d₀ u v r B) {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn) :
    (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
        distinctFold q A₀ Y d₀ u v r B N 0 N s Bn =
      ∑ π ∈ pathsFrom π₀ N (chainFree s),
        weightFrom A₀ π N * endInd π * (lifeProd q N π N s.2.1.1 s.2.2.1 Bn : ℂ) := by
  rw [sum_pathsFrom_last, weightFrom_last, one_mul]
  set πs : Fin (N + 1) → FreeState x d Y d₀ u v r := fun j => if (j : ℕ) = N then chainFree s
    else π₀ j
  have hmem := (mem_pathsFrom (π₀ := π₀) (π := πs) (t := N) (a := chainFree s)).2
    ⟨fun j hj => by simp [πs, hj.ne], fun j hj => by simp [πs, hj]⟩
  rw [← ghost_stage q hq hdisj hV hB le_rfl πs s hS
    (fun p => pathLines_of_mem_pathsFrom hmem le_rfl p)
    (fun p => mem_activeSet_of_mem_pathsFrom hmem le_rfl p)]
  have hend : endInd πs = if s.1.1 = (1, 0) then 1 else 0 := by
    simp [endInd, πs, chainFree_pos]
  rw [hend, distinctFold, mul_sum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g
  · by_cases hnd : (Bn + batchBirths g.2).Nodup
    · have hc := consistent_ghostMem hS (ghostOK_of_valid hv hnd)
      rw [postProd_last hq hbig πs hc, ← chainGhostOut_mem hv, visitWeight_eq q,
        ite_eq_left hnd, chainInit]
      by_cases hm : memSize (chainGhostOut x d Y d₀ u v r B s g).2.2.1 = 0
      · rw [ite_eq_left hm, pendingHits_of_memSize_eq_zero hm]
        have : (chainGhostOut x d Y d₀ u v r B s g).1.1 = s.1.1 := rfl
        simp only [this, hm, and_true]
        split_ifs <;> push_cast <;> ring
      · simp [hm]
    · simp [hnd]
  · have h0 : chainGhostCoef q x d Y d₀ u v r B N N s g = 0 := by
      rw [chainGhostCoef, ghostCoef, ite_eq_right hv]
    rw [visitWeight, ite_eq_right hv, h0]
    simp
theorem sum_edgeChoices (F: EdgeChoice x d Y d₀ u v r → ℂ) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, F c =
      ∑ c₀ ∈ freeChoices x d Y d₀ u v r, ∑ St : Finset (Fin K), ∑ fl : Fin K → Bool,
        F (toEdge c₀ St fl) := by
  simp only [← sum_product']
  refine sum_nbij' (fun c => ((c.1, c.2.2.1, fun i => (c.2.2.2.1 i).1, c.2.2.2.2), c.2.1,
    fun i => (c.2.2.2.1 i).2)) (fun e => toEdge e.1 e.2.1 e.2.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp_all [edgeChoices, freeChoices]
  · intro e he
    simp_all [edgeChoices, freeChoices, toEdge]
  · intro c _
    rfl
  · intro e _
    rfl
  · intro c _
    rfl
theorem edgeGood_of_valid {s: ChainState x d Y d₀ u v r B} {c₀: FreeChoice x d Y d₀ u v r}
    (hc₀ : c₀ ∈ freeChoices x d Y d₀ u v r) {Bn : Multiset ℕ} {St : Finset (Fin K)}
    {fl : Fin K → Bool} (hm : MemValid x d Y d₀ u v r B s (toEdge c₀ St fl))
    (hnd : (Bn + freshBirths (toEdge c₀ St fl)).Nodup) : EdgeGood (s := s) hc₀ Bn fl := by
  classical
  intro i
  refine ⟨fun hfi => ?_, fun hfi hB' => ?_⟩
  · obtain ⟨xp, hxp, h1⟩ := hm.1 i hfi
    have : promPart hc₀ i = xp := (Subtype.ext hxp).symm
    rw [this]
    exact Nat.one_le_iff_ne_zero.1 h1
  · have h₁ := Multiset.nodup_iff_count_le_one.1 hnd (c₀.2.2.1 i)
    rw [Multiset.count_add, count_freshBirths] at h₁
    have h₂ := Multiset.count_pos.2 hB'
    have h₃ : 0 < (univ.filter fun j => fl j = false ∧ c₀.2.2.1 j = c₀.2.2.1 i).card :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hfi, rfl⟩⟩
    omega
theorem freeOut_val {s: ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (hv : FreeValid x d Y d₀ u v r B s c) : (freeOut s c).1 = (c.2.2.1, edgeTgt s c) := by
  rw [freeOut, dite_eq_left hv]
  rfl
theorem sum_comm_four {α β γ δ: Type*} (sa: Finset α) (sb: Finset β) (sc: Finset γ)
    (sd : Finset δ) (F : α → β → γ → δ → ℂ) :
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ e ∈ sd, F a b c e =
      ∑ e ∈ sd, ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, F a b c e := by
  calc ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ e ∈ sd, F a b c e =
      ∑ a ∈ sa, ∑ e ∈ sd, ∑ b ∈ sb, ∑ c ∈ sc, F a b c e := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm (s := sd)]
        exact sum_congr rfl fun b _ => sum_comm
    _ = _ := sum_comm
open scoped Classical in
theorem distinctFold_term_eq
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {N n t : ℕ}
    (π₁ : Fin (N + 1) → FreeState x d Y d₀ u v r)
    (ih : ∀ (s : ChainState x d Y d₀ u v r B) (Bn : Multiset ℕ),
      Consistent s.2.1.1 s.2.2.1 Bn →
        (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
            distinctFold q A₀ Y d₀ u v r B N n (t + 1) s Bn =
          ∑ π ∈ pathsFrom π₁ (t + 1) (chainFree s),
            weightFrom A₀ π (t + 1) * endInd π * (lifeProd q N π (t + 1) s.2.1.1 s.2.2.1 Bn : ℂ))
    (s : ChainState x d Y d₀ u v r B) {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn)
    (g : GhostChoice x d) {c₀ : FreeChoice x d Y d₀ u v r}
    (hc₀ : c₀ ∈ freeChoices x d Y d₀ u v r) (St : Finset (Fin K)) (fl : Fin K → Bool) :
    (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
        (chainGhostCoef q x d Y d₀ u v r B N t s g *
          chainEdgeCoef q A₀ x d Y d₀ u v r B N (chainGhostOut x d Y d₀ u v r B s g)
            (toEdge c₀ St fl) *
          (if (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
          distinctFold q A₀ Y d₀ u v r B N n (t + 1)
            (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g) (toEdge c₀ St fl))
            (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl))) =
      freeCoef A₀ s (toEdge₀ c₀) *
        ∑ π ∈ pathsFrom π₁ (t + 1) (freeOut s (toEdge₀ c₀)),
          weightFrom A₀ π (t + 1) * endInd π *
            ((visitWeight q N t s g * (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
              ((if MemValid x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g) (toEdge c₀ St fl)
                  then ∏ i, memLabelWeight q x d N (chainGhostOut x d Y d₀ u v r B s g).2.2.1
                    (toEdge c₀ St fl) i else 0) *
                (if (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
                lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl))
                  (edgeMem (chainGhostOut x d Y d₀ u v r B s g) (toEdge c₀ St fl))
                  (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl))) : ℝ) : ℂ) := by
  set sg := chainGhostOut x d Y d₀ u v r B s g
  have hcoef := chainEdgeCoef_eq_mul q A₀ hdisj N sg c₀ hc₀ St fl
  have hfree : freeCoef A₀ sg (toEdge₀ c₀) = freeCoef A₀ s (toEdge₀ c₀) :=
    freeCoef_congr A₀ rfl rfl _
  rw [hcoef, hfree]
  by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g
  swap
  · have h0 : chainGhostCoef q x d Y d₀ u v r B N t s g = 0 := by
      rw [chainGhostCoef, ghostCoef, ite_eq_right hv]
    rw [h0, visitWeight, ite_eq_right hv]
    simp only [zero_mul, mul_zero, Complex.ofReal_zero, sum_const_zero]
  by_cases hnd : (Bn + batchBirths g.2).Nodup
  swap
  · have hnd' : ¬(Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup := fun h =>
      hnd (Multiset.nodup_add.1 h).1
    rw [ite_eq_right hnd', ite_eq_right hnd]
    simp only [zero_mul, mul_zero, Complex.ofReal_zero, sum_const_zero]
  by_cases hf : FreeValid x d Y d₀ u v r B s (toEdge₀ c₀)
  swap
  · rw [freeCoef, ite_eq_right hf]
    simp only [zero_mul, mul_zero]
  by_cases hm : MemValid x d Y d₀ u v r B sg (toEdge c₀ St fl)
  swap
  · rw [memEdgeCoef, ite_eq_right hm, ite_eq_right hm]
    simp only [zero_mul, mul_zero, Complex.ofReal_zero, sum_const_zero]
  by_cases hnd' : (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup
  swap
  · rw [ite_eq_right hnd', ite_eq_right hnd']
    simp only [zero_mul, mul_zero, Complex.ofReal_zero, sum_const_zero]
  have hS' : Consistent sg.2.1.1 sg.2.2.1 (Bn + batchBirths g.2) := by
    rw [show sg.2.2.1 = ghostMem s.2.2.1 g from chainGhostOut_mem hv]
    exact consistent_ghostMem hS (ghostOK_of_valid hv hnd)
  have hg : EdgeGood (s := sg) hc₀ (Bn + batchBirths g.2) fl := edgeGood_of_valid hc₀ hm hnd'
  have hf' : FreeValid x d Y d₀ u v r B sg (toEdge₀ c₀) := (freeValid_congr rfl rfl _).2 hf
  have hev : EdgeValid x d Y d₀ u v r B sg (toEdge c₀ St fl) :=
    (edgeValid_iff sg (toEdge c₀ St fl)).2 ⟨(freeValid_toEdge sg c₀ St fl).2 hf', hm⟩
  have hc' := consistent_edgeMem hdisj hc₀ hf' hS' St hg
  set out := chainEdgeOut x d Y d₀ u v r B sg (toEdge c₀ St fl) with hout
  have hout₁ : out.1.1 = c₀.2.1.1 := by
    simp only [hout, chainEdgeOut, dite_eq_left hev]; rfl
  have hout₂ : out.2.1.1 = edgeTgt s (toEdge c₀ St fl) := by
    simp only [hout, chainEdgeOut, dite_eq_left hev]; rfl
  have hout₃ : out.2.2.1 = edgeMem sg (toEdge c₀ St fl) := by
    simp only [hout, chainEdgeOut, dite_eq_left hev]
  have hfo : chainFree out = freeOut s (toEdge₀ c₀) :=
    (chainFree_chainEdgeOut sg c₀ St fl hev).trans (freeOut_congr rfl rfl _)
  have hih := ih out (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)) (by
    rw [hout₂, hout₃]
    exact hc')
  rw [hfo, hout₁, hout₂, hout₃] at hih
  rw [memEdgeCoef, ite_eq_left hm, ite_eq_left hm, ite_eq_left hnd', ite_eq_left hnd',
    ite_eq_left hnd]
  have hvw := visitWeight_eq q N t s g
  have hρ : (pendingWeight q : ℂ) ^ pendingHits x d c₀.2.1.1 (edgeMem sg (toEdge c₀ St fl)) *
      distinctFold q A₀ Y d₀ u v r B N n (t + 1) out
        (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)) =
      ∑ π ∈ pathsFrom π₁ (t + 1) (freeOut s (toEdge₀ c₀)),
        weightFrom A₀ π (t + 1) * endInd π *
          (lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl)) (edgeMem sg (toEdge c₀ St fl))
            (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)) : ℂ) := hih
  calc (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
        (chainGhostCoef q x d Y d₀ u v r B N t s g *
          (freeCoef A₀ s (toEdge₀ c₀) *
            ((pendingWeight q ^ pendingHits x d sg.1.1 sg.2.2.1 *
              pendingWeight q ^ pendingHits x d c₀.2.1.1 (edgeMem sg (toEdge c₀ St fl)) *
              ∏ i, memLabelWeight q x d N sg.2.2.1 (toEdge c₀ St fl) i : ℝ) : ℂ)) * 1 *
          distinctFold q A₀ Y d₀ u v r B N n (t + 1) out
            (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)))
      = freeCoef A₀ s (toEdge₀ c₀) * ((visitWeight q N t s g : ℂ) *
          ((∏ i, memLabelWeight q x d N sg.2.2.1 (toEdge c₀ St fl) i : ℝ) : ℂ)) *
          ((pendingWeight q : ℂ) ^ pendingHits x d c₀.2.1.1 (edgeMem sg (toEdge c₀ St fl)) *
            distinctFold q A₀ Y d₀ u v r B N n (t + 1) out
              (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl))) := by
        rw [hvw, show sg.1.1 = s.1.1 from rfl]
        push_cast
        ring
    _ = _ := by
        rw [hρ, mul_assoc, mul_sum]
        refine congrArg (freeCoef A₀ s (toEdge₀ c₀) * ·) (sum_congr rfl fun π _ => ?_)
        push_cast
        ring
open scoped Classical in
theorem distinctFold_succ_eq (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (hB : (bandPrimes x d).card ≤ B) {N n t : ℕ}
    (htn : t + 1 + n = N)
    (ih : ∀ (π₁ : Fin (N + 1) → FreeState x d Y d₀ u v r) (s : ChainState x d Y d₀ u v r B)
      (Bn : Multiset ℕ), Consistent s.2.1.1 s.2.2.1 Bn →
        (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
            distinctFold q A₀ Y d₀ u v r B N n (t + 1) s Bn =
          ∑ π ∈ pathsFrom π₁ (t + 1) (chainFree s),
            weightFrom A₀ π (t + 1) * endInd π * (lifeProd q N π (t + 1) s.2.1.1 s.2.2.1 Bn : ℂ))
    (π₀ : Fin (N + 1) → FreeState x d Y d₀ u v r) (s : ChainState x d Y d₀ u v r B)
    {Bn : Multiset ℕ} (hS : Consistent s.2.1.1 s.2.2.1 Bn) :
    (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
        distinctFold q A₀ Y d₀ u v r B N (n + 1) t s Bn =
      ∑ π ∈ pathsFrom π₀ t (chainFree s),
        weightFrom A₀ π t * endInd π * (lifeProd q N π t s.2.1.1 s.2.2.1 Bn : ℂ) := by
  have htN : t < N := by omega
  set π₁ : Fin (N + 1) → FreeState x d Y d₀ u v r :=
    fun j => if (j : ℕ) = t then chainFree s else π₀ j with hπ₁
  rw [distinctFold, mul_sum]
  simp only [mul_sum, sum_edgeChoices]
  rw [sum_congr rfl fun g _ => sum_congr rfl fun c₀ hc₀ => sum_congr rfl fun St _ =>
    sum_congr rfl fun fl _ => distinctFold_term_eq q A₀ hdisj π₁ (ih π₁) s hS g hc₀ St fl]
  rw [sum_comm]
  have hstep : ∀ c₀ ∈ freeChoices x d Y d₀ u v r,
      ∑ g ∈ multBox B ×ˢ multBox B, ∑ St : Finset (Fin K), ∑ fl : Fin K → Bool,
        freeCoef A₀ s (toEdge₀ c₀) *
          ∑ π ∈ pathsFrom π₁ (t + 1) (freeOut s (toEdge₀ c₀)),
            weightFrom A₀ π (t + 1) * endInd π *
              ((visitWeight q N t s g * (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
                ((if MemValid x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g)
                    (toEdge c₀ St fl) then ∏ i, memLabelWeight q x d N
                      (chainGhostOut x d Y d₀ u v r B s g).2.2.1 (toEdge c₀ St fl) i else 0) *
                  (if (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
                  lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl))
                    (edgeMem (chainGhostOut x d Y d₀ u v r B s g) (toEdge c₀ St fl))
                    (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl))) : ℝ) : ℂ) =
        freeCoef A₀ s (toEdge₀ c₀) *
          ∑ π ∈ pathsFrom π₁ (t + 1) (freeOut s (toEdge₀ c₀)),
            weightFrom A₀ π (t + 1) * endInd π * (lifeProd q N π t s.2.1.1 s.2.2.1 Bn : ℂ) := by
    intro c₀ hc₀
    by_cases hf : FreeValid x d Y d₀ u v r B s (toEdge₀ c₀)
    swap
    · simp only [freeCoef, ite_eq_right hf, zero_mul, sum_const_zero]
    simp only [← mul_sum]
    congr 1
    rw [sum_comm_four]
    refine sum_congr rfl fun π hπ => ?_
    have hπt : π ⟨t, by omega⟩ = chainFree s := by
      have := (mem_pathsFrom.1 hπ).1 ⟨t, by omega⟩ (by simp)
      rw [this]
      simp [π₁]
    have hπt₁ : π ⟨t + 1, by omega⟩ = freeOut s (toEdge₀ c₀) := (mem_pathsFrom.1 hπ).2 _ rfl
    have hline : ∀ p, pathLines p π t = lineOf p s.1.1 := fun p => by
      rw [pathLines_val p π ⟨t, by omega⟩, hπt]
      rfl
    have hact : ∀ p, t ∈ activeSet p π ↔ ∃ i h, s.2.1.1 i h = p := fun p => by
      rw [mem_activeSet p π ⟨t, by omega⟩, hπt]
      rfl
    have hline' : ∀ p, pathLines p π (t + 1) = lineOf p c₀.2.1.1 := fun p => by
      rw [pathLines_val p π ⟨t + 1, by omega⟩, hπt₁, freeOut_val hf]
      rfl
    have hact' : ∀ p, t + 1 ∈ activeSet p π ↔ ∃ i h, edgeTgt s (toEdge₀ c₀) i h = p := fun p => by
      rw [mem_activeSet p π ⟨t + 1, by omega⟩, hπt₁, freeOut_val hf]
    simp only [← mul_sum]
    congr 1
    rw [← ghost_stage q hq hdisj hV hB htN.le π s hS hline hact]
    push_cast
    refine sum_congr rfl fun g _ => ?_
    simp only [← mul_sum]
    by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 g
    swap
    · simp [visitWeight, hv]
    by_cases hnd : (Bn + batchBirths g.2).Nodup
    swap
    · simp [hnd]
    set sg := chainGhostOut x d Y d₀ u v r B s g
    have hmem : sg.2.2.1 = ghostMem s.2.2.1 g := chainGhostOut_mem hv
    have hS' : Consistent sg.2.1.1 sg.2.2.1 (Bn + batchBirths g.2) := by
      rw [hmem]
      exact consistent_ghostMem hS (ghostOK_of_valid hv hnd)
    have hf' : FreeValid x d Y d₀ u v r B sg (toEdge₀ c₀) := (freeValid_congr rfl rfl _).2 hf
    have he := edge_stage q hdisj hc₀ hf' hS' hB htN π hline hline' hact'
    have htgt : ∀ St fl, edgeTgt sg (toEdge c₀ St fl) = edgeTgt s (toEdge c₀ St fl) :=
      fun _ _ => rfl
    simp only [htgt] at he
    rw [show sg.2.1.1 = s.2.1.1 from rfl] at he
    rw [← hmem]
    have hsum : ∑ St : Finset (Fin K), ∑ fl : Fin K → Bool,
        (((if MemValid x d Y d₀ u v r B sg (toEdge c₀ St fl) then
            ∏ i, memLabelWeight q x d N sg.2.2.1 (toEdge c₀ St fl) i else 0) *
          (if (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)).Nodup then 1 else 0) *
          lifeProd q N π (t + 1) (edgeTgt s (toEdge c₀ St fl)) (edgeMem sg (toEdge c₀ St fl))
            (Bn + batchBirths g.2 + freshBirths (toEdge c₀ St fl)) : ℝ) : ℂ) =
        (postProd q N π t s.2.1.1 sg.2.2.1 (Bn + batchBirths g.2) : ℂ) := by
      rw [← he]
      push_cast
      rfl
    rw [← hsum]
    push_cast
    rfl
  rw [sum_congr rfl hstep]
  rw [← sum_edgeOp_mul_eq A₀ s fun b => ∑ π ∈ pathsFrom π₁ (t + 1) b,
    weightFrom A₀ π (t + 1) * endInd π * (lifeProd q N π t s.2.1.1 s.2.2.1 Bn : ℂ)]
  have hsplit := sum_pathsFrom_succ A₀ π₀ htN (chainFree s)
    fun π => endInd π * (lifeProd q N π t s.2.1.1 s.2.2.1 Bn : ℂ)
  simp only [← mul_assoc] at hsplit
  rw [hsplit]
theorem distinctFold_eq_path (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (hB : (bandPrimes x d).card ≤ B) {N : ℕ}
    (hbig : ∀ p ∈ bandPrimes x d, N < p) :
    ∀ n t : ℕ, t + n = N → ∀ (π₀ : Fin (N + 1) → FreeState x d Y d₀ u v r)
      (s : ChainState x d Y d₀ u v r B) (Bn : Multiset ℕ), Consistent s.2.1.1 s.2.2.1 Bn →
        (pendingWeight q : ℂ) ^ pendingHits x d s.1.1 s.2.2.1 *
            distinctFold q A₀ Y d₀ u v r B N n t s Bn =
          ∑ π ∈ pathsFrom π₀ t (chainFree s),
            weightFrom A₀ π t * endInd π * (lifeProd q N π t s.2.1.1 s.2.2.1 Bn : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro t htn π₀ s Bn hS
    obtain rfl : t = N := by omega
    exact distinctFold_zero_eq q A₀ hq hdisj hV hB hbig π₀ s hS
  | succ n ih =>
    intro t htn π₀ s Bn hS
    exact distinctFold_succ_eq q A₀ hq hdisj hV hB (by omega)
      (fun π₁ s' Bn' hS' => ih (t + 1) (by omega) π₁ s' Bn' hS') π₀ s hS
end Induction
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section Identity
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d Y d₀ u v r B}
def chainOfFree (a: FreeState x d Y d₀ u v r): ChainState x d Y d₀ u v r B :=
  (a.1.1, ⟨a.1.2, (freeRootModel d Y d₀ u v r).mem_lists a⟩,
    ⟨0, mem_memStates.2 (by simp [memSize])⟩)
theorem chainFree_chainOfFree (a: FreeState x d Y d₀ u v r) :
    chainFree (chainOfFree (B := B) a) = a :=
  rfl
theorem mem_initBirths {J: ℕ} {act: Lists K J} {p: ℕ} :
    p ∈ initBirths act ↔ ∃ i h, act i h = p := by
  simp only [initBirths, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_singleton]
  exact ⟨fun ⟨i, h, hp⟩ => ⟨i, h, hp.symm⟩, fun ⟨i, h, hp⟩ => ⟨i, h, hp.symm⟩⟩
open scoped Classical in
theorem initBirths_nodup (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {J : ℕ} {act : Lists K J} (hact : act ∈ lists x d J) : (initBirths act).Nodup := by
  refine Multiset.nodup_iff_count_le_one.2 fun p => ?_
  have hcount : Multiset.count p (initBirths act) =
      ∑ i, (univ.filter fun h => act i h = p).card := by
    simp only [initBirths, Multiset.count_sum', Multiset.count_singleton, card_eq_sum_ones,
      sum_filter]
    exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => by simp [eq_comm]
  rw [hcount]
  by_cases hp : ∃ i h, act i h = p
  · obtain ⟨i, h, rfl⟩ := hp
    rw [sum_eq_single i]
    · exact card_le_one.2 fun k hk k' hk' => injective_of_mem_lists hact i
        ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)
    · intro j _ hji
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ hk => ?_)
      exact disjoint_left.1 (hdisj j i hji) (mem_band_of_mem_lists hact j k)
        (hk ▸ mem_band_of_mem_lists hact i h)
    · exact fun h' => absurd (mem_univ i) h'
  · push Not at hp
    simp [hp]
theorem consistent_init (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {J : ℕ} {act : Lists K J} (hact : act ∈ lists x d J) :
    Consistent act (0 : Particle x d → ℕ) (initBirths act) :=
  ⟨initBirths_nodup hdisj hact, fun i h => mem_initBirths.2 ⟨i, h, rfl⟩, fun _ => Nat.zero_le _,
    fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩
theorem lifeTail_zero_eq_lineFactor {N: ℕ} (π: Fin (N + 1) → FreeState x d Y d₀ u v r)
    (p ℓ : ℕ) :
    lifeTail N (pathLines p π) (dampDefect q N) (activeSet p π) 0 ℓ = lineFactor q p π ℓ := by
  rw [lineFactor_eq_prod, lifeTail, ← range_eq_Ico]
  rfl
variable {q} in
theorem primeWeight_eq (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {N : ℕ} {i : Fin K} {p : ℕ} (hp : p ∈ band x (d.a i)) :
    primeWeight q x d N p = (harmonicMass (band x (d.a i)))⁻¹ * birthConst q N p := by
  rw [primeWeight, primeMass_eq hdisj hp, birthConst, one_div, mul_assoc, mul_inv]
open scoped Classical in
theorem prod_slots_eq (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {J : ℕ} {act : Lists K J} (hact : act ∈ lists x d J) (f : ℕ → ℝ) :
    ∏ i, ∏ h, f (act i h) =
      ∏ p ∈ bandPrimes x d, if ∃ i h, act i h = p then f p else 1 := by
  rw [prod_ite, prod_const_one, mul_one, ← Fintype.prod_prod_type' (f := fun i h => f (act i h))]
  have hinj : Set.InjOn (fun ih : Fin K × Fin (J + 1) => act ih.1 ih.2)
      ((univ : Finset (Fin K × Fin (J + 1))) : Set (Fin K × Fin (J + 1))) := by
    rintro ⟨i, h⟩ - ⟨i', h'⟩ - he
    simp only at he
    have hii : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hdisj i i' hne) (mem_band_of_mem_lists hact i h)
        (he ▸ mem_band_of_mem_lists hact i' h')
    subst hii
    exact Prod.ext rfl (injective_of_mem_lists hact i he)
  have himage : univ.image (fun ih : Fin K × Fin (J + 1) => act ih.1 ih.2) =
      (bandPrimes x d).filter fun p => ∃ i h, act i h = p := by
    ext p
    simp only [mem_image, mem_univ, true_and, mem_filter, Prod.exists]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_lists hact i h⟩, i, h, rfl⟩
    · rintro ⟨-, i, h, rfl⟩
      exact ⟨i, h, rfl⟩
  rw [← himage, prod_image hinj]
open scoped Classical in
theorem initial_weight_eq (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {N : ℕ}
    (hbig : ∀ p ∈ bandPrimes x d, N < p) (π : Fin (N + 1) → FreeState x d Y d₀ u v r)
    (a : FreeState x d Y d₀ u v r) (hπ : π 0 = a) :
    (∏ p ∈ bandPrimes x d, baseline q N p) *
        chainMeasure q x d Y d₀ u v r B N (chainOfFree a) *
        lifeProd q N π 0 a.1.2 (0 : Particle x d → ℕ) (initBirths a.1.2) =
      stateMass x d *
        ∏ p ∈ bandPrimes x d, primeFactor p N (pathLines p π) (dampDefect q N) (activeSet p π) := by
  have hact := (freeRootModel d Y d₀ u v r).mem_lists a
  have hmw : memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (0 : Particle x d → ℕ)
      = 1 := by
    simp [memWeight]
  have hμ : chainMeasure q x d Y d₀ u v r B N (chainOfFree a) =
      stateMass x d * ∏ p ∈ bandPrimes x d, if ∃ i h, a.1.2 i h = p then birthConst q N p
        else 1 := by
    have h₁ : ∏ i, ∏ h, primeWeight q x d N (a.1.2 i h) =
        (∏ i, ∏ _h : Fin (padCount x + 1), (harmonicMass (band x (d.a i)))⁻¹) *
          ∏ i, ∏ h, birthConst q N (a.1.2 i h) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun h _ => primeWeight_eq hdisj (mem_band_of_mem_lists hact i h)
    have h₂ : ∏ i, ∏ _h : Fin (padCount x + 1), (harmonicMass (band x (d.a i)))⁻¹ =
        stateMass x d := by
      simp only [prod_const, card_univ, Fintype.card_fin, stateMass, Data.bandMass,
        prod_pow, prod_inv_distrib]
    rw [chainMeasure, chainOfFree, hmw, mul_one]
    change ∏ i, ∏ h, primeWeight q x d N (a.1.2 i h) = _
    rw [h₁, h₂, prod_slots_eq hdisj hact]
  have hlife : ∀ p ∈ bandPrimes x d,
      primeLife q N π p 0 (statusOf a.1.2 (0 : Particle x d → ℕ) (initBirths a.1.2) p) =
      (if ∃ i h, a.1.2 i h = p then 1 else birthConst q N p) *
        ∑ ℓ ∈ range (p + 1), lineFactor q p π ℓ := by
    intro p hp
    have hp₀ : 0 < p := (prime_of_mem_bandPrimes hp).pos
    simp only [← lifeTail_zero_eq_lineFactor q π p]
    by_cases hl : ∃ i h, a.1.2 i h = p
    · have h0 : (0 : ℕ) ∈ activeSet p π := by
        have := mem_activeSet p π 0
        rw [hπ] at this
        exact this.2 hl
      rw [(statusOf_eq_active_iff p).2 hl, ite_eq_left hl, one_mul, primeLife,
        lifeValue_zero_active (fun j _ => pathLines_le π hp₀ j) h0]
    · rw [statusOf_of_none (S := (0 : Particle x d → ℕ)) hl fun _ _ => rfl,
        ite_eq_right (mt mem_initBirths.1 hl),
        ite_eq_right hl, primeLife, lifeValue_zero_unborn]
  rw [hμ, lifeProd, prod_congr rfl hlife,
    show ∀ a b c e : ℝ, a * (b * c) * e = b * (a * c * e) from fun _ _ _ _ => by ring,
    ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hb := (baseline_mul_pos hq (hbig p hp)).ne'
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hb' : baseline q N p ≠ 0 := fun h => hb (by rw [h, mul_zero])
  rw [primeFactor_eq_sum_lineFactor, birthConst]
  split_ifs
  · field_simp
  · field_simp
theorem chainOfFree_chainFree {s: ChainState x d Y d₀ u v r B} (hs: memSize s.2.2.1 = 0) :
    chainOfFree (chainFree s) = s := by
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun xp => ?_)))
  exact (Nat.eq_zero_of_le_zero (hs ▸ le_memSize s.2.2.1 xp)).symm
open scoped Classical in
theorem sum_chainInit (F G: ChainState x d Y d₀ u v r B → ℂ) :
    ∑ s, F s * chainInit x d Y d₀ u v r B s * G s =
      ∑ a : FreeState x d Y d₀ u v r,
        if a.1.1.1 = (1, 0) then F (chainOfFree a) * G (chainOfFree a) else 0 := by
  symm
  refine sum_bij_ne_zero (fun a _ _ => chainOfFree a) (fun _ _ _ => mem_univ _)
    (fun a _ _ a' _ _ h => by rw [← chainFree_chainOfFree (B := B) a, h, chainFree_chainOfFree])
    (fun s _ hs => ?_) (fun a _ ha => ?_)
  · have hi : s.1.1 = (1, 0) ∧ memSize s.2.2.1 = 0 := by
      by_contra h
      exact hs (by rw [chainInit, ite_eq_right h, mul_zero, zero_mul])
    refine ⟨chainFree s, mem_univ _, ?_, chainOfFree_chainFree hi.2⟩
    rw [ite_eq_left (show (chainFree s).1.1.1 = (1, 0) from hi.1), chainOfFree_chainFree hi.2]
    rw [chainInit, ite_eq_left hi, mul_one] at hs
    exact hs
  · by_cases h : a.1.1.1 = (1, 0)
    · rw [ite_eq_left h, chainInit, ite_eq_left ⟨h, by simp [chainOfFree, memSize]⟩, mul_one]
    · exact absurd (ite_eq_right h) ha
variable (x d Y d₀ u v r) in
theorem lineAverage_rootMoment_eq_chain (hq: 0 < q) (hR: 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hbig : ∀ p ∈ bandPrimes x d, 2 * momentPower x < p)
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) :
    lineAverage x d (rootMoment q A₀ x d Y d₀ u v r) =
      (∏ p ∈ bandPrimes x d, (baseline q (2 * momentPower x) p : ℂ)) *
        distinctSum q A₀ x d Y d₀ u v r (memCap x d) (2 * momentPower x) := by
  classical
  rw [lineAverage_rootMoment_eq hq hR hdisj, distinctSum_eq_sum_distinctFold, sum_chainInit,
    mul_sum]
  set N := 2 * momentPower x with hN
  rw [mul_sum, ← sum_fiberwise univ fun π : Fin (N + 1) → FreeState x d Y d₀ u v r => π 0]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a.1.1.1 = (1, 0)
  swap
  · rw [ite_eq_right ha, mul_zero]
    refine sum_eq_zero fun π hπ => ?_
    rw [(mem_filter.1 hπ).2, ite_eq_right fun h => ha h.1, zero_mul, zero_mul, mul_zero]
  rw [ite_eq_left ha]
  have hS := consistent_init (x := x) hdisj ((freeRootModel d Y d₀ u v r).mem_lists a)
  have hpath := distinctFold_eq_path q A₀ hq hdisj hV (B := memCap x d) le_rfl hbig N 0
    (zero_add N) (fun _ => a) (chainOfFree a) (initBirths a.1.2) hS
  have hρ : pendingHits x d (chainOfFree (B := memCap x d) a).1.1
      (chainOfFree (B := memCap x d) a).2.2.1 = 0 := sum_eq_zero fun xp _ => by
    simp only [chainOfFree]
    exact ite_self _
  rw [hρ, pow_zero, one_mul] at hpath
  rw [show initBirths (chainOfFree (B := memCap x d) a).2.1.1 = initBirths a.1.2 from rfl, hpath,
    mul_sum, mul_sum]
  have hset : pathsFrom (fun _ => a) 0 (chainFree (chainOfFree (B := memCap x d) a)) =
      univ.filter fun π : Fin (N + 1) → FreeState x d Y d₀ u v r => π 0 = a := by
    ext π
    rw [mem_pathsFrom, mem_filter, chainFree_chainOfFree]
    simp only [not_lt_zero, false_imp_iff, implies_true, true_and, mem_univ]
    exact ⟨fun h => h 0 rfl, fun h j hj => by rw [show j = 0 from Fin.ext hj, h]⟩
  rw [hset]
  refine sum_congr rfl fun π hπ => ?_
  have hπ0 : π 0 = a := (mem_filter.1 hπ).2
  have hw : weightFrom A₀ π 0 = pathWeight A₀ x d Y d₀ u v r π := by
    rw [weightFrom, filter_true_of_mem fun j _ => Nat.zero_le _, pathWeight]
  have hinit := initial_weight_eq q (B := memCap x d) hq hdisj hbig π a hπ0
  have hend : endInd π = if (π (Fin.last N)).1.1.1 = (1, 0) then (1 : ℂ) else 0 := rfl
  have hinit' := congrArg (fun r : ℝ => (r : ℂ)) hinit
  push_cast at hinit'
  have hl : lifeProd q N π 0 (chainOfFree (B := memCap x d) a).2.1.1
      (chainOfFree (B := memCap x d) a).2.2.1 (initBirths a.1.2) =
      lifeProd q N π 0 a.1.2 (0 : Particle x d → ℕ) (initBirths a.1.2) := rfl
  rw [hw, hend, hπ0, hl]
  by_cases hlast : (π (Fin.last N)).1.1.1 = (1, 0)
  · rw [ite_eq_left ⟨ha, hlast⟩, ite_eq_left hlast]
    linear_combination (pathWeight A₀ x d Y d₀ u v r π) * hinit'.symm
  · rw [ite_eq_right fun h => hlast h.2, ite_eq_right hlast]
    ring
end Identity
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Measure
variable {q x: ℝ} {d: Data K}
private theorem baseline_nonneg (hq: 0 < q) {N p: ℕ} (hp: N < p): 0 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (p : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => by
            unfold dampDefect
            split_ifs <;> linarith [Real.sqrt_nonneg q]
      _ = (N : ℝ) + 1 := by simp
      _ ≤ (p : ℝ) + 1 := by gcongr
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 := by
    rw [inv_mul_le_iff₀ hp1, mul_one]
    exact hsum
  unfold baseline
  linarith
private theorem primeWeight_nonneg {N: ℕ} (hb: ∀ p ∈ bandPrimes x d, 0 ≤ baseline q N p)
    (p : ℕ) : 0 ≤ primeWeight q x d N p := by
  have hV : 0 ≤ primeMass x d p :=
    sum_nonneg fun i _ => by
      split_ifs
      · exact sum_nonneg fun p _ => by positivity
      · exact le_rfl
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · exact one_div_nonneg.2 (mul_nonneg (mul_nonneg hV (by positivity)) (hb p hp))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    rw [h0]
    simp
private theorem eventually_two_mul_momentPower_lt {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * momentPower x < p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs2 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs2' : 2 ≤ s := hs2
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right hs2' (by linarith)
  have : ((2 * momentPower x : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this
theorem eventually_chainMeasure_nonneg {C CX alo ahi g: ℝ} (hq: 0 < q)
    (halo : 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ (Y d₀ u v r : ℝ) (B : ℕ) (s : ChainState x d Y d₀ u v r B),
        0 ≤ chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s := by
  filter_upwards [eventually_two_mul_momentPower_lt halo] with x hbig d hd Y d₀ u v r B s
  have hν := primeWeight_nonneg fun p hp => baseline_nonneg hq (hbig d hd p hp)
  exact mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
    (memWeight_nonneg (fun xp => hν _) _)
end Measure
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Finset
variable {α β γ δ ι: Type*}
def KerLe (S: Finset α) (S' : Finset β) (k: α → β → ℂ) (c: ℝ): Prop :=
  ∀ f : β → ℂ, ∑ x ∈ S, ‖∑ y ∈ S', k x y * f y‖ ^ 2 ≤ c ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2
def WKerLe (S: Finset α) (S' : Finset β) (μ: α → ℝ) (ν: β → ℝ) (k: α → β → ℂ)
    (c : ℝ) : Prop :=
  ∀ f : β → ℂ, ∑ x ∈ S, μ x * ‖∑ y ∈ S', k x y * f y‖ ^ 2 ≤ c ^ 2 * ∑ y ∈ S', ν y * ‖f y‖ ^ 2
theorem norm_sum_star_mul_le (S: Finset α) (a b: α → ℂ) :
    ‖∑ x ∈ S, star (a x) * b x‖ ≤
      Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) * Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ S, ‖star (a x) * b x‖ = ∑ x ∈ S, ‖a x‖ * ‖b x‖ := by
        refine sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
private theorem sqrt_le_of_sq_le {A F c: ℝ} (hc: 0 ≤ c) (h: A ≤ c ^ 2 * F) :
    Real.sqrt A ≤ c * Real.sqrt F := by
  calc Real.sqrt A ≤ Real.sqrt (c ^ 2 * F) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt F := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem KerLe.bilinear {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c: ℝ} (hk: KerLe S S' k c)
    (hc : 0 ≤ c) (f : β → ℂ) (g : α → ℂ) :
    ‖∑ x ∈ S, star (g x) * ∑ y ∈ S', k x y * f y‖ ≤
      c * Real.sqrt (∑ x ∈ S, ‖g x‖ ^ 2) * Real.sqrt (∑ y ∈ S', ‖f y‖ ^ 2) := by
  have h := norm_sum_star_mul_le S g fun x => ∑ y ∈ S', k x y * f y
  have h' := sqrt_le_of_sq_le hc (hk f)
  calc _ ≤ _ := h
    _ ≤ Real.sqrt (∑ x ∈ S, ‖g x‖ ^ 2) * (c * Real.sqrt (∑ y ∈ S', ‖f y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)
    _ = _ := by ring
theorem kerLe_of_bilinear {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c: ℝ} (hc: 0 ≤ c)
    (h : ∀ (f : β → ℂ) (g : α → ℂ), ‖∑ x ∈ S, star (g x) * ∑ y ∈ S', k x y * f y‖ ≤
      c * Real.sqrt (∑ x ∈ S, ‖g x‖ ^ 2) * Real.sqrt (∑ y ∈ S', ‖f y‖ ^ 2)) :
    KerLe S S' k c := by
  intro f
  set g : α → ℂ := fun x => ∑ y ∈ S', k x y * f y with hg
  set A := ∑ x ∈ S, ‖g x‖ ^ 2 with hA
  set F := ∑ y ∈ S', ‖f y‖ ^ 2
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => sq_nonneg _
  have hF0 : 0 ≤ F := sum_nonneg fun y _ => sq_nonneg _
  have hgg : ‖∑ x ∈ S, star (g x) * g x‖ = A := by
    have : ∑ x ∈ S, star (g x) * g x = ((A : ℝ) : ℂ) := by
      rw [hA, Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' _
    rw [this, Complex.norm_real, Real.norm_of_nonneg hA0]
  have h1 := h f g
  rw [hgg] at h1
  have hsA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0
  have h2 : Real.sqrt A ≤ c * Real.sqrt F := by
    rcases (Real.sqrt_nonneg A).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hc (Real.sqrt_nonneg _)
    · have : Real.sqrt A * Real.sqrt A ≤ c * Real.sqrt F * Real.sqrt A := by
        rw [hsA]
        linarith
      exact le_of_mul_le_mul_right this hpos
  calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA0).symm
    _ ≤ (c * Real.sqrt F) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = c ^ 2 * F := by rw [mul_pow, Real.sq_sqrt hF0]
theorem KerLe.mono {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c c' : ℝ} (hk: KerLe S S' k c)
    (hc : 0 ≤ c) (hcc : c ≤ c') : KerLe S S' k c' := fun f =>
  (hk f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcc 2)
    (sum_nonneg fun _ _ => sq_nonneg _))
theorem kerLe_zero (S: Finset α) (S' : Finset β): KerLe S S' (fun _ _ => 0) 0 := fun f => by
  simp
theorem KerLe.add {S: Finset α} {S' : Finset β} {k₁ k₂: α → β → ℂ} {c₁ c₂: ℝ}
    (h₁ : KerLe S S' k₁ c₁) (h₂ : KerLe S S' k₂ c₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    KerLe S S' (fun x y => k₁ x y + k₂ x y) (c₁ + c₂) := by
  refine kerLe_of_bilinear (add_nonneg hc₁ hc₂) fun f g => ?_
  have e : ∑ x ∈ S, star (g x) * ∑ y ∈ S', (k₁ x y + k₂ x y) * f y =
      ∑ x ∈ S, star (g x) * ∑ y ∈ S', k₁ x y * f y +
        ∑ x ∈ S, star (g x) * ∑ y ∈ S', k₂ x y * f y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    simp only [add_mul]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (h₁.bilinear hc₁ f g) (h₂.bilinear hc₂ f g)
  linarith
theorem KerLe.sum {S: Finset α} {S' : Finset β} (s: Finset ι) {k: ι → α → β → ℂ}
    {c : ι → ℝ} (hk : ∀ i ∈ s, KerLe S S' (k i) (c i)) (hc : ∀ i ∈ s, 0 ≤ c i) :
    KerLe S S' (fun x y => ∑ i ∈ s, k i x y) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kerLe_zero S S'
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hk i (mem_insert_self i s)).add (ih (fun j hj => hk j (mem_insert_of_mem hj))
      fun j hj => hc j (mem_insert_of_mem hj)) (hc i (mem_insert_self i s))
      (sum_nonneg fun j hj => hc j (mem_insert_of_mem hj))
theorem KerLe.const_mul {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c: ℝ}
    (hk : KerLe S S' k c) (a : ℂ) : KerLe S S' (fun x y => a * k x y) (‖a‖ * c) := fun f => by
  calc ∑ x ∈ S, ‖∑ y ∈ S', a * k x y * f y‖ ^ 2
      = ‖a‖ ^ 2 * ∑ x ∈ S, ‖∑ y ∈ S', k x y * f y‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have e : ∑ y ∈ S', a * k x y * f y = a * ∑ y ∈ S', k x y * f y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        rw [e, norm_mul, mul_pow]
    _ ≤ ‖a‖ ^ 2 * (c ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hk f) (sq_nonneg _)
    _ = (‖a‖ * c) ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2 := by ring
theorem KerLe.mul_diag {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c: ℝ}
    (hk : KerLe S S' k c) {φ : α → ℂ} {φ' : β → ℂ} (hφ : ∀ x ∈ S, ‖φ x‖ ≤ 1)
    (hφ' : ∀ y ∈ S', ‖φ' y‖ ≤ 1) : KerLe S S' (fun x y => φ x * k x y * φ' y) c := fun f => by
  calc ∑ x ∈ S, ‖∑ y ∈ S', φ x * k x y * φ' y * f y‖ ^ 2
      ≤ ∑ x ∈ S, ‖∑ y ∈ S', k x y * (φ' y * f y)‖ ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have e : ∑ y ∈ S', φ x * k x y * φ' y * f y = φ x * ∑ y ∈ S', k x y * (φ' y * f y) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        rw [e, norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hφ x hx))
    _ ≤ c ^ 2 * ∑ y ∈ S', ‖φ' y * f y‖ ^ 2 := hk _
    _ ≤ c ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (sq_nonneg c)
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hφ' y hy))
theorem KerLe.congr {S: Finset α} {S' : Finset β} {k k' : α → β → ℂ} {c: ℝ}
    (hk : KerLe S S' k c) (h : ∀ x ∈ S, ∀ y ∈ S', k x y = k' x y) : KerLe S S' k' c := fun f => by
  calc ∑ x ∈ S, ‖∑ y ∈ S', k' x y * f y‖ ^ 2 = ∑ x ∈ S, ‖∑ y ∈ S', k x y * f y‖ ^ 2 :=
        sum_congr rfl fun x hx => by rw [sum_congr rfl fun y hy => by rw [← h x hx y hy]]
    _ ≤ _ := hk f
theorem KerLe.comp_embed {S: Finset α} {S' : Finset β} {T: Finset γ} {T' : Finset δ}
    {G : γ → δ → ℂ} {c : ℝ} (hG : KerLe T T' G c) {e : α → γ} {e' : β → δ}
    (he : Set.InjOn e S) (he' : Set.InjOn e' S') (hmap : ∀ x ∈ S, e x ∈ T)
    (hmap' : ∀ y ∈ S', e' y ∈ T') : KerLe S S' (fun x y => G (e x) (e' y)) c := by
  classical
  intro f
  set F : δ → ℂ := fun w => ∑ y ∈ S' with e' y = w, f y with hF
  have hFe : ∀ y ∈ S', F (e' y) = f y := by
    intro y hy
    have hfib : S'.filter (fun y' => e' y' = e' y) = {y} := by
      ext y'
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hy', h⟩
        exact he' hy' hy h
      · rintro rfl
        exact ⟨hy, rfl⟩
    show ∑ y' ∈ S' with e' y' = e' y, f y' = f y
    rw [hfib, sum_singleton]
  have hF0 : ∀ w, w ∉ S'.image e' → F w = 0 := by
    intro w hw
    refine sum_eq_zero fun y hy => ?_
    exact (hw (mem_image.2 ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩)).elim
  have himg : S'.image e' ⊆ T' := fun w hw => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    exact hmap' y hy
  have hsum : ∀ v, ∑ y ∈ S', G v (e' y) * f y = ∑ w ∈ T', G v w * F w := by
    intro v
    rw [← sum_subset himg fun w _ hw => by rw [hF0 w hw, mul_zero], sum_image he']
    exact sum_congr rfl fun y hy => by rw [hFe y hy]
  have hnorm : ∑ w ∈ T', ‖F w‖ ^ 2 = ∑ y ∈ S', ‖f y‖ ^ 2 := by
    rw [← sum_subset himg fun w _ hw => by rw [hF0 w hw, norm_zero, sq, mul_zero], sum_image he']
    exact sum_congr rfl fun y hy => by rw [hFe y hy]
  have himgS : S.image e ⊆ T := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact hmap x hx
  calc ∑ x ∈ S, ‖∑ y ∈ S', G (e x) (e' y) * f y‖ ^ 2
      = ∑ v ∈ S.image e, ‖∑ w ∈ T', G v w * F w‖ ^ 2 := by
        rw [sum_image he]
        exact sum_congr rfl fun x _ => by rw [hsum]
    _ ≤ ∑ v ∈ T, ‖∑ w ∈ T', G v w * F w‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg himgS fun v _ _ => sq_nonneg _
    _ ≤ c ^ 2 * ∑ w ∈ T', ‖F w‖ ^ 2 := hG F
    _ = c ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2 := by rw [hnorm]
theorem KerLe.block [DecidableEq ι] {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {c: ℝ}
    (κ : α → ι) (κ' : β → ι) (hk : ∀ x ∈ S, ∀ y ∈ S', k x y ≠ 0 → κ x = κ' y)
    (hblock : ∀ i, KerLe (S.filter (κ · = i)) (S'.filter (κ' · = i)) k c) : KerLe S S' k c := by
  intro f
  set I := S.image κ ∪ S'.image κ' with hI
  have hrow : ∀ x ∈ S, ∑ y ∈ S', k x y * f y = ∑ y ∈ S'.filter (κ' · = κ x), k x y * f y := by
    intro x hx
    rw [sum_filter]
    refine sum_congr rfl fun y hy => ?_
    split_ifs with h
    · rfl
    · by_cases hz : k x y = 0
      · rw [hz, zero_mul]
      · exact (h (hk x hx y hy hz).symm).elim
  calc ∑ x ∈ S, ‖∑ y ∈ S', k x y * f y‖ ^ 2
      = ∑ i ∈ I, ∑ x ∈ S.filter (κ · = i), ‖∑ y ∈ S'.filter (κ' · = i), k x y * f y‖ ^ 2 := by
        rw [← sum_fiberwise_of_maps_to (g := κ) (t := I) fun x hx =>
          mem_union_left _ (mem_image_of_mem κ hx)]
        refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
        rw [hrow x (mem_filter.1 hx).1, (mem_filter.1 hx).2]
    _ ≤ ∑ i ∈ I, c ^ 2 * ∑ y ∈ S'.filter (κ' · = i), ‖f y‖ ^ 2 :=
        sum_le_sum fun i _ => hblock i f
    _ = c ^ 2 * ∑ y ∈ S', ‖f y‖ ^ 2 := by
        rw [← mul_sum]
        congr 1
        exact sum_fiberwise_of_maps_to (g := κ') (t := I) (fun y hy =>
          mem_union_right _ (mem_image_of_mem κ' hy)) fun y => ‖f y‖ ^ 2
theorem wkerLe_of_schur {S: Finset α} {S' : Finset β} {μ: α → ℝ} {ν: β → ℝ} {k: α → β → ℂ}
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hrow : ∀ x ∈ S, ∑ y ∈ S', ‖k x y‖ ≤ R)
    (hcol : ∀ y ∈ S', ∑ x ∈ S, μ x * ‖k x y‖ ≤ C * ν y) :
    WKerLe S S' μ ν k (Real.sqrt (R * C)) := by
  intro f
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  have hpt : ∀ x ∈ S, ‖∑ y ∈ S', k x y * f y‖ ^ 2 ≤ R * ∑ y ∈ S', ‖k x y‖ * ‖f y‖ ^ 2 := by
    intro x hx
    have h1 : ‖∑ y ∈ S', k x y * f y‖ ≤ ∑ y ∈ S', ‖k x y‖ * ‖f y‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ => norm_mul _ _))
    have h2 : (∑ y ∈ S', ‖k x y‖ * ‖f y‖) ^ 2 ≤
        (∑ y ∈ S', ‖k x y‖) * ∑ y ∈ S', ‖k x y‖ * ‖f y‖ ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => norm_nonneg _)
        (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun y _ => le_of_eq (by ring)
    calc ‖∑ y ∈ S', k x y * f y‖ ^ 2 ≤ (∑ y ∈ S', ‖k x y‖ * ‖f y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ R * ∑ y ∈ S', ‖k x y‖ * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow x hx)
            (sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc ∑ x ∈ S, μ x * ‖∑ y ∈ S', k x y * f y‖ ^ 2
      ≤ ∑ x ∈ S, μ x * (R * ∑ y ∈ S', ‖k x y‖ * ‖f y‖ ^ 2) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt x hx) (hμ x hx)
    _ = R * ∑ y ∈ S', ‖f y‖ ^ 2 * ∑ x ∈ S, μ x * ‖k x y‖ := by
        rw [mul_sum]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ R * ∑ y ∈ S', ‖f y‖ ^ 2 * (C * ν y) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hcol y hy) (sq_nonneg _)) hR
    _ = R * C * ∑ y ∈ S', ν y * ‖f y‖ ^ 2 := by
        rw [mul_assoc, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring
theorem kerLe_of_schur {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {R C: ℝ} (hR: 0 ≤ R)
    (hC : 0 ≤ C) (hrow : ∀ x ∈ S, ∑ y ∈ S', ‖k x y‖ ≤ R)
    (hcol : ∀ y ∈ S', ∑ x ∈ S, ‖k x y‖ ≤ C) : KerLe S S' k (Real.sqrt (R * C)) := by
  intro f
  have h := wkerLe_of_schur (μ := fun _ : α => (1 : ℝ)) (ν := fun _ : β => (1 : ℝ)) hR hC
    (fun _ _ => zero_le_one)
    hrow (fun y hy => by simpa using hcol y hy) f
  simpa using h
theorem kerLe_of_norm_le {S: Finset α} {S' : Finset β} {k: α → β → ℂ} {M: ℝ} (hM: 0 ≤ M)
    (h : ∀ x ∈ S, ∀ y ∈ S', ‖k x y‖ ≤ M) :
    KerLe S S' k (M * Real.sqrt (S.card * S'.card)) := by
  have hk := kerLe_of_schur (k := k) (R := S'.card * M) (C := S.card * M) (by positivity)
    (by positivity) (fun x hx => (sum_le_sum fun y hy => h x hx y hy).trans (by simp))
    (fun y hy => (sum_le_sum fun x hx => h x hx y hy).trans (by simp))
  refine hk.mono (Real.sqrt_nonneg _) (le_of_eq ?_)
  rw [show (S'.card : ℝ) * M * (S.card * M) = M ^ 2 * (S.card * S'.card) by ring,
    Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
theorem wkerLe_of_kerLe {S: Finset α} {S' : Finset β} {μ: α → ℝ} {ν: β → ℝ} {k: α → β → ℂ}
    {c : ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (hν : ∀ y ∈ S', 0 < ν y)
    (hk : KerLe S S' (fun x y => (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ)) c) :
    WKerLe S S' μ ν k c := by
  intro f
  set g : β → ℂ := fun y => (Real.sqrt (ν y) : ℂ) * f y with hg
  have h := hk g
  have e1 : ∀ x ∈ S, μ x * ‖∑ y ∈ S', k x y * f y‖ ^ 2 =
      ‖∑ y ∈ S', (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ) * g y‖ ^ 2 := by
    intro x hx
    have e : ∑ y ∈ S', (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ) * g y =
        (Real.sqrt (μ x) : ℂ) * ∑ y ∈ S', k x y * f y := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have : (Real.sqrt (ν y) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (hν y hy)).ne'
      rw [hg]
      field_simp
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hμ x hx)]
  have e2 : ∀ y ∈ S', ‖g y‖ ^ 2 = ν y * ‖f y‖ ^ 2 := by
    intro y hy
    rw [hg]
    dsimp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hν y hy).le]
  rw [sum_congr rfl e1, ← sum_congr rfl e2]
  exact h
theorem kerLe_of_wkerLe {S: Finset α} {S' : Finset β} {μ: α → ℝ} {ν: β → ℝ} {k: α → β → ℂ}
    {c : ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (hν : ∀ y ∈ S', 0 < ν y) (hk : WKerLe S S' μ ν k c) :
    KerLe S S' (fun x y => (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ)) c := by
  intro g
  set f : β → ℂ := fun y => g y / (Real.sqrt (ν y) : ℂ) with hf
  have h := hk f
  have e1 : ∀ x ∈ S, ‖∑ y ∈ S', (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ) * g y‖ ^ 2 =
      μ x * ‖∑ y ∈ S', k x y * f y‖ ^ 2 := by
    intro x hx
    have e : ∑ y ∈ S', (Real.sqrt (μ x) : ℂ) * k x y / (Real.sqrt (ν y) : ℂ) * g y =
        (Real.sqrt (μ x) : ℂ) * ∑ y ∈ S', k x y * f y := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [hf]
      ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hμ x hx)]
  have e2 : ∀ y ∈ S', ν y * ‖f y‖ ^ 2 = ‖g y‖ ^ 2 := by
    intro y hy
    have hs : (0 : ℝ) < Real.sqrt (ν y) := Real.sqrt_pos.2 (hν y hy)
    rw [hf]
    dsimp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow,
      Real.sq_sqrt (hν y hy).le, mul_div_assoc', mul_div_cancel_left₀ _ (hν y hy).ne']
  rw [sum_congr rfl e1, ← sum_congr rfl e2]
  exact h
theorem wkerLe_of_eq_zero {S: Finset α} {S' : Finset β} {μ: α → ℝ} {ν: β → ℝ}
    {k : α → β → ℂ} {c : ℝ} (hν : ∀ y ∈ S', 0 ≤ ν y) (hk : ∀ x ∈ S, ∀ y ∈ S', k x y = 0) :
    WKerLe S S' μ ν k c := by
  intro f
  calc ∑ x ∈ S, μ x * ‖∑ y ∈ S', k x y * f y‖ ^ 2 = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [sum_eq_zero fun y hy => by rw [hk x hx y hy, zero_mul]]
        simp
    _ ≤ c ^ 2 * ∑ y ∈ S', ν y * ‖f y‖ ^ 2 :=
        mul_nonneg (sq_nonneg c) (sum_nonneg fun y hy => mul_nonneg (hν y hy) (sq_nonneg _))
end Erdos408.OneSided
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
namespace Reindex
open RootResidue
variable {P₀: ℕ × ℕ}
theorem det_rootMap (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) (z z' : ℤ × ℤ) :
    (rootMap P₀ z).1 * (rootMap P₀ z').2 - (rootMap P₀ z).2 * (rootMap P₀ z').1 =
      z.1 * z'.2 - z.2 * z'.1 := by
  simp only [rootMap]
  linear_combination (z.1 * z'.2 - z.2 * z'.1) * root_det hu hco
theorem mul_tau (hu: 0 < P₀.1) (z: ℤ × ℤ) :
    (P₀.1 : ℝ) * tau ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) z = (rootMap P₀ z).1 := by
  have hu' : (P₀.1 : ℝ) ≠ 0 := by positivity
  simp only [tau, rootMap]
  push_cast
  field_simp
theorem mul_tau_add_div (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) (z: ℤ × ℤ) :
    (P₀.2 : ℝ) * tau ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) z + z.2 / P₀.1 = (rootMap P₀ z).2 := by
  have hu' : (P₀.1 : ℝ) ≠ 0 := by positivity
  have h : (P₀.1 * rootD P₀.1 P₀.2 : ℝ) = 1 + P₀.2 * rootC P₀.1 P₀.2 := by
    exact_mod_cast mul_rootD hu hco
  simp only [tau, rootMap]
  push_cast
  field_simp
  linear_combination (-(z.2 : ℝ)) * h
theorem dvd_iff_lineOf_eq {p: ℕ} (hp: p.Prime) {a b: ℤ} (hab: IsCoprime a b) {z: ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) : (p : ℤ) ∣ a * z.1 + b * z.2 ↔ lineOf p z = lineOf p (b, -a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne {x y : ℤ} (h : IsCoprime x y) : ¬((x : ZMod p) = 0 ∧ (y : ZMod p) = 0) := by
    rintro ⟨hx, hy⟩
    obtain ⟨s, t, h⟩ := h
    have h' := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at h'
    rw [hx, hy] at h'
    simp at h'
  have hval (w : ZMod p) : w.val ≠ p := (ZMod.val_lt w).ne
  have hz' := hne hz
  have hab' := hne hab
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [lineOf]
  push_cast
  by_cases h1 : (z.1 : ZMod p) = 0 <;> by_cases h2 : (b : ZMod p) = 0
  · simp [h1, h2]
  · have h3 : (z.2 : ZMod p) ≠ 0 := fun h3 => hz' ⟨h1, h3⟩
    simp [h1, h2, h3, (hval _).symm]
  · have h3 : (a : ZMod p) ≠ 0 := fun h3 => hab' ⟨h3, h2⟩
    simp [h1, h2, h3, hval]
  · simp only [h1, h2, ite_false, (ZMod.val_injective p).eq_iff]
    constructor
    · intro h
      field_simp
      linear_combination h
    · intro h
      field_simp at h
      linear_combination h
theorem rootRatio_sub_div {n m: ℕ} (hn: 0 < n) {Q₁ Q₂: ℤ} (h: n * Q₂ - m * Q₁ = 1) :
    ∃ k : ℤ, rootRatio (n, m) - Q₁ / n = k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hm : (m : ZMod n) * (-Q₁ : ℤ) = 1 := by
    have h' := congrArg (Int.cast : ℤ → ZMod n) h
    push_cast at h'
    rw [ZMod.natCast_self] at h'
    push_cast
    linear_combination h'
  have hQ : ((((-(m : ZMod n)⁻¹ : ZMod n).val : ℤ) - Q₁ : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.inv_eq_of_mul_eq_one _ _ _ hm]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hQ
  refine ⟨k, ?_⟩
  have hk' : ((-(m : ZMod n)⁻¹ : ZMod n).val : ℝ) - Q₁ = n * k := by exact_mod_cast hk
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [rootRatio]
  field_simp
  linear_combination hk'
variable {d: Data K} {Y d₀: ℝ}
theorem mem_positions_iff (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) {P: ℕ × ℕ} :
    P ∈ positions d Y d₀ ↔ P.1.Coprime P.2 ∧ d₀ * Y * d.Hm ≤ P.1 ∧
      (P.1 : ℝ) ≤ 16 * (d₀ * Y * d.Hm) ∧ d.Hn ≤ P.2 ∧ (P.2 : ℝ) ≤ 2 * d.Hn := by
  simp only [positions, mem_filter, mem_product, mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 16 * (d₀ * Y * d.Hm)),
    Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * d.Hn)]
  tauto
theorem mem_rootPositions_iff {U V: ℝ} (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2)
    {z : ℤ × ℤ} :
    z ∈ rootPositions U V P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) ↔
      z ∈ Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ
          Icc (-(rootBound U V : ℤ)) (rootBound U V) ∧
        Int.gcd z.1 z.2 = 1 ∧ U ≤ (rootMap P₀ z).1 ∧ ((rootMap P₀ z).1 : ℝ) ≤ 16 * U ∧
          V ≤ (rootMap P₀ z).2 ∧ ((rootMap P₀ z).2 : ℝ) ≤ 2 * V := by
  rw [rootPositions, mem_filter, mul_tau hu, mul_tau_add_div hu hco]
theorem natCast_toNat {n: ℤ} (hn: 0 ≤ n): ((n.toNat: ℕ): ℝ) = n := by
  exact_mod_cast Int.toNat_of_nonneg hn
theorem rootMap_pos (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hu: 0 < P₀.1)
    (hco : P₀.1.Coprime P₀.2) {z : ℤ × ℤ}
    (hz : z ∈ rootPositions (d₀ * Y * d.Hm) d.Hn P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1)) :
    0 < (rootMap P₀ z).1 ∧ 0 ≤ (rootMap P₀ z).2 := by
  obtain ⟨-, -, h₁, -, h₂, -⟩ := (mem_rootPositions_iff hu hco).1 hz
  constructor
  · exact_mod_cast hU.trans_le h₁
  · exact_mod_cast hV.trans h₂
theorem toNat_rootMap_mem (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hu: 0 < P₀.1)
    (hco : P₀.1.Coprime P₀.2) {z : ℤ × ℤ}
    (hz : z ∈ rootPositions (d₀ * Y * d.Hm) d.Hn P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1)) :
    ((rootMap P₀ z).1.toNat, (rootMap P₀ z).2.toNat) ∈ positions d Y d₀ := by
  obtain ⟨-, hg, h₁, h₂, h₃, h₄⟩ := (mem_rootPositions_iff hu hco).1 hz
  obtain ⟨hp₁, hp₂⟩ := rootMap_pos hU hV hu hco hz
  have hc := isCoprime_rootMap hu hco (Int.isCoprime_iff_gcd_eq_one.2 hg)
  rw [← Int.toNat_of_nonneg hp₁.le, ← Int.toNat_of_nonneg hp₂] at hc
  rw [mem_positions_iff hU hV, natCast_toNat hp₁.le, natCast_toNat hp₂]
  exact ⟨Nat.isCoprime_iff_coprime.1 hc, h₁, h₂, h₃, h₄⟩
theorem rootMapInv_mem_square (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn)
    (hP₀ : P₀ ∈ positions d Y d₀) {P : ℕ × ℕ} (hP : P ∈ positions d Y d₀) :
    rootMapInv P₀ (P.1, P.2) ∈
      Icc (-(rootBound (d₀ * Y * d.Hm) d.Hn : ℤ)) (rootBound (d₀ * Y * d.Hm) d.Hn) ×ˢ
        Icc (-(rootBound (d₀ * Y * d.Hm) d.Hn : ℤ)) (rootBound (d₀ * Y * d.Hm) d.Hn) := by
  set U := d₀ * Y * d.Hm
  set V := d.Hn
  obtain ⟨hco, hu₁, hu₂, -, hv₂⟩ := (mem_positions_iff hU hV).1 hP₀
  obtain ⟨-, hP₁, hP₁', hP₂, hP₂'⟩ := (mem_positions_iff hU hV).1 hP
  have hu : 0 < P₀.1 := by exact_mod_cast hU.trans_le hu₁
  have hc : (rootC P₀.1 P₀.2 : ℝ) ≤ P₀.1 := by exact_mod_cast (rootC_lt hu P₀.2).le
  have hd : (rootD P₀.1 P₀.2 : ℝ) ≤ 1 + P₀.2 := by
    have h : P₀.1 * rootD P₀.1 P₀.2 ≤ P₀.1 * (1 + P₀.2) := by
      rw [mul_rootD hu hco]
      nlinarith [rootC_lt hu P₀.2]
    exact_mod_cast Nat.le_of_mul_le_mul_left h hu
  have hB : 2 * (16 * U + 2 * V + 1) ^ 2 ≤ (rootBound U V : ℝ) := Nat.le_ceil _
  have hP₁0 : (0 : ℝ) ≤ P.1 := by positivity
  have hP₂0 : (0 : ℝ) ≤ P.2 := by positivity
  have hc0 : (0 : ℝ) ≤ rootC P₀.1 P₀.2 := by positivity
  have hd0 : (0 : ℝ) ≤ rootD P₀.1 P₀.2 := by positivity
  have hv0 : (0 : ℝ) ≤ P₀.2 := by positivity
  have h₁ : (rootD P₀.1 P₀.2 : ℝ) * P.1 ≤ (1 + 2 * V) * (16 * U) :=
    mul_le_mul (by linarith) hP₁' hP₁0 (by linarith)
  have h₂ : (rootC P₀.1 P₀.2 : ℝ) * P.2 ≤ (16 * U) * (2 * V) :=
    mul_le_mul (by linarith) hP₂' hP₂0 (by linarith)
  have h₃ : (P₀.2 : ℝ) * P.1 ≤ (2 * V) * (16 * U) := mul_le_mul hv₂ hP₁' hP₁0 (by linarith)
  have h₄ : (P₀.1 : ℝ) * P.2 ≤ (16 * U) * (2 * V) := mul_le_mul hu₂ hP₂' hP₂0 (by linarith)
  have h₅ : 0 ≤ (rootD P₀.1 P₀.2 : ℝ) * P.1 := by positivity
  have h₆ : 0 ≤ (rootC P₀.1 P₀.2 : ℝ) * P.2 := by positivity
  have h₇ : 0 ≤ (P₀.2 : ℝ) * P.1 := by positivity
  have h₈ : 0 ≤ (P₀.1 : ℝ) * P.2 := by positivity
  have hUV : 0 ≤ U * V := by positivity
  simp only [rootMapInv, mem_product, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    nlinarith
theorem rootMapInv_mem (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hP₀: P₀ ∈ positions d Y d₀)
    {P : ℕ × ℕ} (hP : P ∈ positions d Y d₀) :
    rootMapInv P₀ (P.1, P.2) ∈
      rootPositions (d₀ * Y * d.Hm) d.Hn P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) := by
  obtain ⟨hco, hu₁, -⟩ := (mem_positions_iff hU hV).1 hP₀
  have hu : 0 < P₀.1 := by exact_mod_cast hU.trans_le hu₁
  obtain ⟨hPc, hP₁, hP₁', hP₂, hP₂'⟩ := (mem_positions_iff hU hV).1 hP
  have hc := isCoprime_rootMapInv hu hco (w := ((P.1 : ℤ), (P.2 : ℤ)))
    (Nat.isCoprime_iff_coprime.2 hPc)
  rw [mem_rootPositions_iff hu hco, rootMap_rootMapInv hu hco]
  exact ⟨rootMapInv_mem_square hU hV hP₀ hP, Int.isCoprime_iff_gcd_eq_one.1 hc,
    by exact_mod_cast hP₁, by exact_mod_cast hP₁', by exact_mod_cast hP₂,
    by exact_mod_cast hP₂'⟩
theorem pos_of_mem (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hP₀: P₀ ∈ positions d Y d₀) :
    0 < P₀.1 := by
  exact_mod_cast hU.trans_le ((mem_positions_iff hU hV).1 hP₀).2.1
theorem coprime_of_mem (hP₀: P₀ ∈ positions d Y d₀): P₀.1.Coprime P₀.2 :=
  (mem_filter.1 hP₀).2
theorem rootMapInv_self (hu: 0 < P₀.1) (hco: P₀.1.Coprime P₀.2) :
    rootMapInv P₀ (P₀.1, P₀.2) = (1, 0) := by
  refine Prod.ext ?_ ?_ <;> simp only [rootMapInv]
  · linear_combination root_det hu hco
  · ring
def rootEquiv (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hP₀: P₀ ∈ positions d Y d₀) :
    ↥(rootPositions (d₀ * Y * d.Hm) d.Hn P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1)) ≃
      ↥(positions d Y d₀) where
  toFun z := ⟨_, toNat_rootMap_mem hU hV (pos_of_mem hU hV hP₀) (coprime_of_mem hP₀) z.2⟩
  invFun P := ⟨_, rootMapInv_mem hU hV hP₀ P.2⟩
  left_inv z := by
    obtain ⟨h₁, h₂⟩ := rootMap_pos hU hV (pos_of_mem hU hV hP₀) (coprime_of_mem hP₀) z.2
    refine Subtype.ext ?_
    simp only [Int.toNat_of_nonneg h₁.le, Int.toNat_of_nonneg h₂]
    exact rootMapInv_rootMap (pos_of_mem hU hV hP₀) (coprime_of_mem hP₀) z.1
  right_inv P := by
    refine Subtype.ext ?_
    simp only [rootMap_rootMapInv (pos_of_mem hU hV hP₀) (coprime_of_mem hP₀), Int.toNat_natCast]
def rootIso (hU: 0 < d₀ * Y * d.Hm) (hV: 0 ≤ d.Hn) (hP₀: P₀ ∈ positions d Y d₀) :
    (rootModel d Y d₀ P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) (rootLines P₀)).Iso
      (physModel d Y d₀) where
  toEquiv := rootEquiv hU hV hP₀
  det_eq := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩
    have hu := pos_of_mem hU hV hP₀
    have hco := coprime_of_mem hP₀
    obtain ⟨h₁, h₂⟩ := rootMap_pos hU hV hu hco hz
    obtain ⟨h₁', h₂'⟩ := rootMap_pos hU hV hu hco hz'
    show ((rootMap P₀ z).1.toNat : ℤ) * ((rootMap P₀ z').2.toNat : ℤ) -
      ((rootMap P₀ z).2.toNat : ℤ) * ((rootMap P₀ z').1.toNat : ℤ) = z.1 * z'.2 - z.2 * z'.1
    rw [Int.toNat_of_nonneg h₁.le, Int.toNat_of_nonneg h₂, Int.toNat_of_nonneg h₁'.le,
      Int.toNat_of_nonneg h₂']
    exact det_rootMap hu hco z z'
  firstDvd_iff := by
    rintro p hp ⟨z, hz⟩
    have hu := pos_of_mem hU hV hP₀
    have hco := coprime_of_mem hP₀
    obtain ⟨h₁, -⟩ := rootMap_pos hU hV hu hco hz
    obtain ⟨-, hg, -⟩ := (mem_rootPositions_iff hu hco).1 hz
    show p ∣ (rootMap P₀ z).1.toNat ↔ lineOf p z = rootLines P₀ p
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg h₁.le, rootLines]
    exact dvd_iff_lineOf_eq hp ⟨rootD P₀.1 P₀.2, -(P₀.2 : ℤ), by linear_combination root_det hu hco⟩
      (Int.isCoprime_iff_gcd_eq_one.2 hg)
  ratio_sub := by
    rintro ⟨z, hz⟩
    have hu := pos_of_mem hU hV hP₀
    have hco := coprime_of_mem hP₀
    have hu' : (P₀.1 : ℝ) ≠ 0 := by positivity
    obtain ⟨h₁, h₂⟩ := rootMap_pos hU hV hu hco hz
    obtain ⟨-, hg, -⟩ := (mem_rootPositions_iff hu hco).1 hz
    show ∃ k : ℤ, rootRatio ((rootMap P₀ z).1.toNat, (rootMap P₀ z).2.toNat) -
      tau ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) (complement z) /
        tau ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) z = k
    rw [← mul_div_mul_left _ _ hu', mul_tau hu, mul_tau hu, ← natCast_toNat h₁.le]
    refine rootRatio_sub_div (Q₂ := (rootMap P₀ (complement z)).2) (by omega) ?_
    rw [Int.toNat_of_nonneg h₁.le, Int.toNat_of_nonneg h₂, det_rootMap hu hco]
    have h := Int.gcd_eq_gcd_ab z.1 z.2
    rw [hg, Nat.cast_one] at h
    simp only [complement]
    linear_combination -h
end Reindex
theorem detMoment_eq_sum_rootMoment (q A₀ x: ℝ) {d: Data K} {Y d₀: ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 ≤ d.Hn) :
    detMoment q A₀ x d Y d₀ =
      ∑ P₀ ∈ positions d Y d₀, rootMoment q A₀ x d Y d₀ P₀.1 P₀.2
        ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) (rootLines P₀) := by
  rw [detMoment_eq_sum_moment, ← sum_coe_sort (positions d Y d₀)]
  refine Fintype.sum_congr _ _ fun P₀ => ?_
  have hu := Reindex.pos_of_mem hU hV P₀.2
  have hco := Reindex.coprime_of_mem P₀.2
  have h : ((1 : ℤ), (0 : ℤ)) ∈
      rootPositions (d₀ * Y * d.Hm) d.Hn P₀.1.1 P₀.1.2 ((rootC P₀.1.1 P₀.1.2 : ℝ) / P₀.1.1) := by
    have h := Reindex.rootMapInv_mem hU hV P₀.2 P₀.2
    rwa [Reindex.rootMapInv_self hu hco] at h
  rw [rootMoment, dite_eq_left_of_eq_true (eq_true h)]
  refine Eq.trans ?_ ((Reindex.rootIso hU hV P₀.2).moment_eq q A₀ x d Y d₀ _)
  congr 1
  refine Subtype.ext ?_
  show P₀.1 = ((Reindex.rootMap P₀.1 (1, 0)).1.toNat, (Reindex.rootMap P₀.1 (1, 0)).2.toNat)
  simp [Reindex.rootMap]
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
theorem circleDist_nonneg (t: ℝ): 0 ≤ circleDist t := abs_nonneg _
theorem circleDist_le_abs_sub (t: ℝ) (n: ℤ): circleDist t ≤ |t - n| := round_le t n
theorem circleDist_le_half (t: ℝ): circleDist t ≤ 1 / 2 := abs_sub_round t
theorem circleDist_add_le (s t: ℝ): circleDist (s + t) ≤ circleDist s + |t| := by
  calc circleDist (s + t) ≤ |s + t - round s| := circleDist_le_abs_sub _ _
    _ = |(s - round s) + t| := by ring_nf
    _ ≤ |s - round s| + |t| := abs_add_le _ _
theorem one_div_le_circleDist_div {n: ℤ} {d: ℕ} (hd: 0 < d) (hn: ¬ (d: ℤ) ∣ n) :
    1 / (d : ℝ) ≤ circleDist (n / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold circleDist
  set k := round ((n : ℝ) / d)
  have hne : n - k * d ≠ 0 := fun h => hn ⟨k, by linear_combination h⟩
  have h1 : (1 : ℝ) ≤ |((n - k * d : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have e : (n : ℝ) / d - k = ((n - k * d : ℤ) : ℝ) / d := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos hd']
  exact div_le_div_of_nonneg_right h1 hd'.le
def ephase (t: ℝ): ℂ := Complex.exp (2 * π * Complex.I * t)
theorem norm_ephase (t: ℝ): ‖ephase t‖ = 1 := by
  rw [ephase, show 2 * (π : ℂ) * Complex.I * t = ((2 * π * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem ephase_add (s t: ℝ): ephase (s + t) = ephase s * ephase t := by
  rw [ephase, ephase, ephase, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem ephase_intCast (n: ℤ): ephase n = 1 := by
  rw [ephase, show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
