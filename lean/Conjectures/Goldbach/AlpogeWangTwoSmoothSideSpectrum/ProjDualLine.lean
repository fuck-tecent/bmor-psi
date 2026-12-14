import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualDef
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRamUnit
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjLineRiemann

/- ProjDualLine -/
section SourceProjDualLine

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

namespace Ram

variable {q K M L d b : ℕ} {u : ZPoint}

lemma ray_ge_one (hM : 0 < M) (hL : 0 < L) (hu : prim u) :
    1 ≤ rayLength M L u := by
  have hn : u ≠ 0 := by
    rintro rfl
    obtain ⟨a,b,h⟩ := hu
    simp at h
  rcases oriented.or_neg hn with h|h
  · exact h.rayLength_ge_one hM hL
  · simpa [rayLength] using h.rayLength_ge_one hM hL

lemma dual_vanish [NeZero q] (hv : 1 ≤ rayLength M L u) (m : ℕ) (hm : q < m) :
    dualWeight q M L (timesZ m u) = 0 := by
  by_contra hn
  have h := dualWeight_rayLength hn
  rw [rayLength_timesZ] at h
  exact (not_lt_of_ge (Nat.cast_le.mpr hm.le)) ((le_mul_of_one_le_right (Nat.cast_nonneg _) hv).trans_lt h)

lemma dual_profile (q M L b e k : ℕ) (u : ZPoint) (hv : 1 ≤ rayLength M L u) :
    dualWeight q M L (timesZ (b*e*k:ℕ) u) =
      Line.profile (rayRatio M L u) ((k:ℝ)/((q:ℝ) / ((b:ℝ)*e*rayLength M L u))) := by
  rw [dualWeight_rayRatio _ _ _ _ _ (zero_lt_one.trans_le hv),Line.profile]
  have he : ((b*e*k:ℕ):ℝ) * rayLength M L u / q =
      (k:ℝ)/((q:ℝ) / ((b:ℝ)*e*rayLength M L u)) := by
    rw [div_div_eq_mul_div]
    push_cast
    ring
  rw [he]

lemma dual_scalar [NeZero q] (hq : q ≤ K) (hd : 0 < d) (hb : 0 < b) (hv : 1 ≤ rayLength M L u) :
    2 * (∑ m ∈ Icc 1 q, dualWeight q M L (timesZ m u) * ramSel m d b) =
      ((q:ℝ) / rayLength M L u * rayIntegral (rayRatio M L u)) * ramMean d b +
      ∑ e ∈ d.divisors, (μ e:ℝ) *
        rayRem K (rayRatio M L u) ((q:ℝ) / ((b:ℝ)*e*rayLength M L u)) := by
  rw [selector_weighted q K d b hq hd hb _ (dual_vanish hv),mean_mobius d b hd hb,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [dual_profile q M L b e _ u hv]
  unfold rayRem
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma complex_weight_sum {I : Finset ℕ} (f g : ℕ → ℝ) (a R L r : ℝ) (B : ℂ)
    (h : 2 * (∑ i ∈ I, f i * g i) = L*r + R) :
    2 * (∑ i ∈ I, (f i : ℂ) * (((a * g i:ℝ):ℂ) * B)) =
      (L:ℂ) * (((a * r:ℝ):ℂ) * B) + ((a*R:ℝ):ℂ) * B := by
  calc
    _ = ((2 * (∑ i ∈ I, f i * g i) : ℝ) : ℂ) * a * B := by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc (↑(2:ℝ):ℂ),
        mul_assoc (↑(2:ℝ):ℂ), Finset.sum_mul, Finset.sum_mul]
      push_cast
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h]; push_cast; ring

end Ram

theorem dual_line_identity : DualLineIdentity := by
  intro q _ K M L hq hM hL F hf u hu
  have hv := Ram.ray_ge_one hM hL hu
  have hlead :
      (((q:ℝ)*q.totient / rayLength M L u * rayIntegral (rayRatio M L u):ℝ):ℂ) * F (red q u) =
        (((q:ℝ) / rayLength M L u * rayIntegral (rayRatio M L u):ℝ):ℂ) *
          ((q.totient:ℂ)*F (red q u)) := by push_cast; ring
  rw [hlead,← ramanujan_average q F hf u hu]
  simp_rw [ramanujan_expansion q F hf u hu]
  simp_rw [Finset.mul_sum]
  rw [dualResidual,Finset.sum_comm,← Finset.sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [← Finset.mul_sum]
  exact Ram.complex_weight_sum (fun m : ℕ => dualWeight q M L (timesZ m u)) (fun m => ramSel m d b)
    (ramCoef q d b) _ _ (ramMean d b) (meanArc F u d) (Ram.dual_scalar hq (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hb) hv)

end
end WangSieve

end SourceProjDualLine

/- ProjSlicePair -/
section SourceProjSlicePair

namespace WangSieve
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

variable {t s q d : ℕ} {F : RPoint t → ℂ} {G : RPoint s → ℂ}

lemma pairProd_invariant (ht : t ∣ q) (hs : s ∣ q) (hf : Layer F) (hg : Layer G)
    (a : (ZMod q)ˣ) (v : RPoint q) :
    pairProd ht hs F G (scaleP (a:ZMod q) v) = pairProd ht hs F G v := by
  have ht' : ZMod.castHom ht (ZMod t) (a:ZMod q) = (↑(ZMod.unitsMap ht a):ZMod t) := rfl
  have hs' : ZMod.castHom hs (ZMod s) (a:ZMod q) = (↑(ZMod.unitsMap hs a):ZMod s) := rfl
  simp only [pairProd,shrink_scaleP,ht',hs',hf.invariant,hg.invariant]

lemma pairProd_cut (ht : t ∣ q) (hs : s ∣ q) (hf : Layer F) (hg : Layer G) :
    Layer (cutoff (pairProd ht hs F G)) := by
  constructor
  · intro a x
    simp only [cutoff,primitive_scaleP_iff,pairProd_invariant ht hs hf hg]
  · intro v hv
    by_contra h
    simp [cutoff,h] at hv

theorem pair_layer : PairLayer := by
  intro t s q _ ht hs hq F G hf hg
  refine ⟨pairProd_invariant ht hs hf hg, ?_⟩
  intro v hv
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hv
  refine primitive_of_joint ht hs hq (hf.support _ ha) (hg.support _ ?_)
  exact fun he => hb (by rw [he,map_zero])

lemma meanArc_arc [NeZero q] (hd : d ∣ q) (H : RPoint q → ℂ) (u : ZPoint) :
    meanArc H u d = pavg (fun x => H x * arc (red d u) (shrink hd x)) := by
  apply pavg_congr
  intro v _
  have he : (((crossP (red q u) v).val:ℤ):ZMod d) = crossP (red d u) (shrink hd v) := by
    rw [Int.cast_natCast,← red_shrink u hd,shrink_crossP,← map_natCast (ZMod.castHom hd (ZMod d)),
      ZMod.natCast_zmod_val]
  simp only [congrKernel,arc,he]
  split_ifs <;> simp

lemma RPoint.arc_scaleP (a : (ZMod q)ˣ) (v w : RPoint q) :
    arc v (scaleP (a:ZMod q) w) = arc v w := by
  simp [arc,crossP_scaleP_right]

lemma RPoint.arc_conj (v w : RPoint q) : conj (arc v w) = arc v w := by
  unfold arc
  split_ifs <;> simp

lemma RPoint.pavg_conj [NeZero q] (H : RPoint q → ℂ) :
    conj (pavg H) = pavg (fun v => conj (H v)) := by
  rw [pavg,pavg,map_div₀,map_sum,Complex.conj_ofReal]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Primitive x <;> simp [cutoff,hx]

lemma arc_product_layer (hs : s ∣ q) (hd : d ∣ q) (hg : Layer G) (u : ZPoint) :
    Layer (cutoff (fun x => conj (G (shrink hs x)) * arc (red d u) (shrink hd x))) := by
  constructor
  · intro a v
    have hs' : ZMod.castHom hs (ZMod s) (a:ZMod q) = (↑(ZMod.unitsMap hs a):ZMod s) := rfl
    have hd' : ZMod.castHom hd (ZMod d) (a:ZMod q) = (↑(ZMod.unitsMap hd a):ZMod d) := rfl
    simp only [cutoff,primitive_scaleP_iff,shrink_scaleP,hs',hd',hg.invariant,arc_scaleP]
  · intro v hv
    by_contra h
    simp [cutoff,h] at hv

lemma pair_zero_left [NeZero t] [NeZero s] [NeZero q]
    (ht : t ∣ q) (hs : s ∣ q) (hd : d ∣ q) (hn : ¬ t ∣ Nat.lcm s d)
    (hf : Top F) (hg : Layer G) (u : ZPoint) :
    meanArc (pairProd ht hs F G) u d = 0 := by
  let L := Nat.lcm s d
  let hl : L ∣ q := Nat.lcm_dvd hs hd
  let : NeZero L := ⟨(Nat.pos_of_dvd_of_pos hl (NeZero.pos q)).ne'⟩
  have h := hf.cross_orth
    (arc_product_layer (Nat.dvd_lcm_left s d) (Nat.dvd_lcm_right s d) hg u) ht hl hn
  rw [meanArc_arc hd]
  refine Eq.trans (pavg_congr ?_) h
  intro x hx
  simp only [pairProd,cutoff,ite_eq_left (hx.reduce hl),shrink_comp,mul_assoc]

theorem pair_zero : PairZero := by
  intro t s q d _ _ _ ht hs hd hn F G hf hg u
  rcases hn with h|h
  · exact pair_zero_left ht hs hd h hf hg.toLayer u
  · have he := pair_zero_left hs ht hd h hg hf.toLayer u
    rw [meanArc_arc hd] at he ⊢
    have hc := congrArg (fun z : ℂ => conj z) he
    simp only [pavg_conj,pairProd,map_mul,starRingEnd_self_apply,arc_conj,map_zero] at hc
    refine Eq.trans (pavg_congr ?_) hc
    intro x _
    unfold pairProd
    ring

end
end WangSieve

end SourceProjSlicePair

/- ProjCompareBase -/
section SourceProjCompareBase

namespace WangSieve.Compare

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {P q M L e t s : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint} {H : RPoint q → ℂ}

def bulk (W Z : ZMod P → ℝ) [NeZero P] (H : RPoint q → ℂ) : ℝ :=
  ∑ v : RPoint P, Line.weight W Z v * (H (red q (center v))).re

def strip (W Z : ZMod P → ℝ) (H : RPoint q → ℂ) (u : ZPoint) : ℝ :=
  2 * ∑ m ∈ lineRange P u, Line.weight W Z (scaleP (m:ZMod P) (red P u)) *
      (H (scaleP (m:ZMod q) (red q u))).re

def lead (q M L : ℕ) (u : ZPoint) : ℝ :=
  ((M:ℝ)*L/rayLength M L u * rayIntegral (rayRatio M L u)) * ramMean q 1

def err (M L : ℕ) (W Z : ZMod P → ℝ) (e : ℕ) (u : ZPoint) : ℝ :=
  if e ∣ P then lineMass W Z u e -
    ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) * rayIntegral (rayRatio M L u) else 0

def rem (q : ℕ) (R : ℕ → ZPoint → ℝ) (u : ZPoint) : ℝ :=
  ∑ e ∈ q.divisors, (μ e:ℝ) * R e u

lemma red_center_dvd (hq : q ∣ P) (v : RPoint P) :
    red q (center v) = shrink hq v := by rw [← red_shrink _ hq,red_center]

lemma center_red_dvd (hq : q ∣ P) (u : ZPoint) :
    red q (center (red P u)) = red q u := by rw [red_center_dvd hq,red_shrink]

lemma scale_neg_one (x : RPoint q) : scaleP (↑(-1:(ZMod q)ˣ)) x = -x := by
  apply Prod.ext <;> simp [scaleP]

lemma layer_neg (h : Layer H) (x : RPoint q) : H (-x) = H x := by
  rw [← scale_neg_one,h.invariant]

lemma layer_fft_neg [NeZero q] (h : Layer H) (x : RPoint q) : fft H (-x) = fft H x := by
  rw [← scale_neg_one,h.fft_invariant]

lemma mult_eval (h : Layer H) (m : ℕ) (v : RPoint q) :
    (H (scaleP (m:ZMod q) v)).re = ramSel m q 1 * (H v).re := by
  simp only [ramSel,one_dvd,Nat.div_one,true_and]
  by_cases hm : Nat.Coprime m q
  · have hv := (ZMod.isUnit_iff_coprime m q).mpr hm
    rw [ite_eq_left hm,one_mul,← hv.unit_spec,h.invariant]
  · have hz : H (scaleP (m:ZMod q) v) = 0 := by
      by_contra he
      exact hm ((ZMod.isUnit_iff_coprime m q).mp (h.support _ he).of_scaleP.1)
    rw [ite_eq_right hm,hz,Complex.zero_re,zero_mul]

lemma err_bound [NeZero P] (hp : (16 * ((M:ℝ)*L) * max 1 T)^4 ≤ P)
    (hm : 2 ≤ M) (hl : 2 ≤ L) (hw : LineWindow M W) (hz : LineWindow L Z)
    (e : ℕ) (u : ZPoint) (hu : u ∈ rays T M L) :
    |err M L W Z e u| ≤ 100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) := by
  unfold err
  split
  · rename_i he
    exact line_estimate hm hl he hp hu hw hz
  · rw [abs_zero]
    have := Line.rayLength_nonneg M L u
    positivity

lemma levelPair_red (F : Family) (t s : ℕ) (u : ZPoint) :
    levelPair F t s (red (Nat.lcm t s) u) = F t (red t u) * conj (F s (red s u)) := by
  rw [levelPair,pairProd,red_shrink,red_shrink]

lemma pair_is_layer [NeZero t] [NeZero s] [NeZero (Nat.lcm t s)] (ht : Top (F t)) (hs : Top (F s)) :
    Layer (levelPair F t s) :=
  pair_layer _ _ (Nat.lcm_dvd_mul _ _) _ _ ht.toLayer hs.toLayer

end
end WangSieve.Compare

end SourceProjCompareBase

/- ProjCompareInputs -/
section SourceProjCompareInputs

namespace WangSieve.Compare
open Finset RPoint
open scoped Classical
noncomputable section

variable {P q M L e t s : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint}

structure Block (T : ℝ) (I : Finset ℕ) (F : Family) : Prop where
  lower : 1 ≤ T
  range : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T
  new : NewOn I F

lemma Block.pos (b : Block T I F) (h : t ∈ I) : 0 < t :=
  Nat.cast_pos.mp ((zero_lt_one.trans_le b.lower).trans_le (b.range t h).1)

lemma Block.nz (b : Block T I F) (h : t ∈ I) : NeZero t := ⟨(b.pos h).ne'⟩

lemma Block.lcm_nz (b : Block T I F) (ht : t ∈ I) (hs : s ∈ I) : NeZero (Nat.lcm t s) :=
  ⟨Nat.lcm_ne_zero (b.pos ht).ne' (b.pos hs).ne'⟩

lemma Block.lcm_le (b : Block T I F) (ht : t ∈ I) (hs : s ∈ I) :
    (Nat.lcm t s:ℝ) ≤ 4*T^2 := by
  apply (Nat.cast_le.mpr (Nat.lcm_le_mul (b.pos ht) (b.pos hs))).trans
  rw [Nat.cast_mul]
  have h := b.lower
  exact (mul_le_mul (b.range t ht).2 (b.range s hs).2 (Nat.cast_nonneg _) (by linarith)).trans
    (le_of_eq (by ring))

lemma Block.lcm_ceil (b : Block T I F) (ht : t ∈ I) (hs : s ∈ I) :
    Nat.lcm t s ≤ ⌈64*T^2⌉₊ := by
  have h : 4*T^2 ≤ 64*T^2 := by gcongr; norm_num
  exact Nat.cast_le.mp ((b.lcm_le ht hs).trans (h.trans (Nat.le_ceil _)))

structure Windows (T : ℝ) (M L : ℕ) (I : Finset ℕ) {P : ℕ} [NeZero P]
    (W Z : ZMod P → ℝ) : Prop where
  hm : 2 ≤ M
  hl : 2 ≤ L
  maxM : 16*M ≤ P
  maxL : 16*L ≤ P
  size : (16 * ((M:ℝ)*L) * max 1 (4*T^2))^4 ≤ P
  levels : ∀ t ∈ I, t ∣ P
  hw : LineWindow M W
  hz : LineWindow L Z
  lowW : ∀ x : ℤ, 8*x.natAbs ≤ M → (1:ℝ)/100 ≤ W x
  lowZ : ∀ x : ℤ, 8*x.natAbs ≤ L → (1:ℝ)/100 ≤ Z x

lemma windows_exist (b : Block T I F) (hm : 2 ≤ M) (hl : 2 ≤ L) :
    ∃ P : ℕ, ∃ _ : NeZero P, ∃ W Z : ZMod P → ℝ, Windows T M L I W Z := by
  let A := (16 * ((M:ℝ)*L) * max 1 (4*T^2))^4
  let D := insert M (insert L I)
  let J := ∏ t ∈ D, t
  let N := ⌈A⌉₊ + 16
  let P := N * J
  have hD : ∀ t ∈ D, 0 < t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · omega
    rcases mem_insert.mp ht with rfl|ht
    · omega
    exact b.pos ht
  have hJ : 0 < J := prod_pos hD
  have hN : 16 ≤ N := by unfold N; omega
  have hp : 0 < P := Nat.mul_pos (by omega) hJ
  have : NeZero P := ⟨hp.ne'⟩
  have hd (t) (ht : t ∈ D) : t ∣ J := dvd_prod_of_mem (fun t => t) ht
  have he (t) (ht : t ∈ D) : t ∣ P := dvd_trans (hd t ht) (dvd_mul_left _ _)
  have ha (t) (ht : t ∈ D) : 16*t ≤ P := Nat.mul_le_mul hN (Nat.le_of_dvd hJ (hd t ht))
  have h₁ : M ∈ D := mem_insert_self _ _
  have h₂ : L ∈ D := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨W,hw,hw',hw'',hs⟩ := finite_window P M hm (he _ h₁) (ha _ h₁)
  obtain ⟨Z,hz,hz',hz'',ht⟩ := finite_window P L hl (he _ h₂) (ha _ h₂)
  refine ⟨P,‹NeZero P›,W,Z,hm,hl,ha _ h₁,ha _ h₂,?_,?_,⟨hw,hw'',hs⟩,⟨hz,hz'',ht⟩,hw',hz'⟩
  · have h : ⌈A⌉₊ ≤ N := by unfold N; omega
    exact (Nat.le_ceil A).trans (Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_right _ hJ)))
  · exact fun t ht => he t (mem_insert_of_mem (mem_insert_of_mem ht))

end
end WangSieve.Compare

end SourceProjCompareInputs

/- ProjCompareLines -/
section SourceProjCompareLines

namespace WangSieve.Compare

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {P q M L e t s K : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint} {H : RPoint q → ℂ}

lemma weight_scale (P m : ℕ) (W Z : ZMod P → ℝ) (u : ZPoint) :
    Line.weight W Z (scaleP (m:ZMod P) (red P u)) =
      W (↑m * ↑u.1) * Z (↑m * ↑u.2) := rfl

lemma selector_sieve {A : Finset ℕ} (f : ℕ → ℝ) (hq : 0 < q) :
    2 * (∑ m ∈ A, f m * ramSel m q 1) =
      ∑ e ∈ q.divisors, (μ e:ℝ) * (2 * ∑ m ∈ A with e ∣ m, f m) := by
  simp_rw [Ram.selector_mobius _ _ _ hq,one_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_filter]
  exact sum_congr rfl fun m _ => by split <;> ring

lemma lead_err (M L : ℕ) (W Z : ZMod P → ℝ) (h : q ∣ P) (hq : 0 < q) (u : ZPoint) :
    (∑ e ∈ q.divisors, (μ e:ℝ)*lineMass W Z u e) =
      lead q M L u + rem q (err M L W Z) u := by
  rw [lead,Ram.mean_mobius q 1 hq (by decide),mul_sum,rem,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [err,ite_eq_left (dvd_trans (Nat.dvd_of_mem_divisors he) h)]
  simp only [Nat.cast_one,div_eq_mul_inv,mul_inv]
  ring

lemma strip_eq (M L : ℕ) (W Z : ZMod P → ℝ) (h : q ∣ P) (hq : 0 < q)
    (hh : Layer H) (u : ZPoint) :
    strip W Z H u =
      (lead q M L u + rem q (err M L W Z) u) * (H (red q u)).re := by
  rw [strip,← lead_err M L W Z h hq]
  simp_rw [mult_eval hh,← mul_assoc,← sum_mul,weight_scale]
  rw [← mul_assoc,selector_sieve _ hq]
  rfl

lemma transfer_main (M L : ℕ) [NeZero q] (u : ZPoint) :
    ((M:ℝ)*L / (q:ℝ)^2) *
      ((q:ℝ)*q.totient/rayLength M L u * rayIntegral (rayRatio M L u)) =
      lead q M L u := by
  have hq := NeZero.pos q
  simp only [lead,ramMean,Nat.cast_one,mul_one,div_eq_mul_inv]
  have hc : (q:ℝ) ≠ 0 := by positivity
  field_simp

lemma bulk_eq [NeZero P] [NeZero q] (hq : q ∣ P) (ht : (q:ℝ) ≤ T) (hk : q ≤ K)
    (hm : 2 ≤ M) (hl : 2 ≤ L) (hw : LineWindow M W) (hz : LineWindow L Z)
    (hh : Layer H) :
    bulk W Z H =
      ((M:ℝ)*L / (q:ℝ)^2) * (fft H 0).re +
        ∑ u ∈ rays T M L, (lead q M L u * (H (red q u)).re +
          ((M:ℝ)*L / (q:ℝ)^2) * (dualResidual K M L H u).re) := by
  have h := finite_poisson hq hm hl hw.spectrum hz.spectrum H
  rw [sum_dual_rays (by omega) (by omega) ht _ (layer_fft_neg hh),mul_sum] at h
  have h₁ := congrArg Complex.re h
  have he : (M:ℂ)*L/(q:ℂ)^2 = (((M:ℝ)*L/(q:ℝ)^2:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.re_ofReal_mul,Complex.add_re,Complex.re_sum,Complex.re_sum,
    mul_add,mul_sum] at h₁
  rw [bulk]
  conv_lhs => simp only [red_center_dvd hq,Line.weight,← Complex.re_ofReal_mul,Complex.ofReal_mul]
  rw [h₁]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [dual_line_identity q K M L hk (by omega) (by omega) H hh u (ray_facts hu).1,
    Complex.add_re,Complex.re_ofReal_mul,mul_add,← mul_assoc,transfer_main]

lemma bulk_minus_strips [NeZero P] [NeZero q] (hq : q ∣ P) (ht : (q:ℝ) ≤ T) (hk : q ≤ K)
    (hm : 2 ≤ M) (hl : 2 ≤ L) (hw : LineWindow M W) (hz : LineWindow L Z)
    (hh : Layer H) :
    bulk W Z H - ∑ u ∈ rays T M L, strip W Z H u =
      ((M:ℝ)*L / (q:ℝ)^2) * (fft H 0).re +
        (∑ u ∈ rays T M L, ((M:ℝ)*L / (q:ℝ)^2) * (dualResidual K M L H u).re) -
        ∑ u ∈ rays T M L, rem q (err M L W Z) u * (H (red q u)).re := by
  rw [bulk_eq hq ht hk hm hl hw hz hh,sum_add_distrib]
  simp_rw [strip_eq M L W Z hq (NeZero.pos q) hh,add_mul]
  rw [sum_add_distrib]
  ring

end
end WangSieve.Compare

end SourceProjCompareLines

/- ProjCompareZero -/
section SourceProjCompareZero

namespace WangSieve.Compare

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {P q M L e t s : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint} {H : RPoint q → ℂ}

lemma fft_zero [NeZero q] (H : RPoint q → ℂ) :
    fft H 0 = ∑ x, H x := by simp [fft,crossP]

lemma mass_upper (q : ℕ) [NeZero q] : mass q ≤ (q:ℝ)^2 := by
  rw [mass_def]
  calc
    _ ≤ ∑ _v : RPoint q, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp [RPoint, Fintype.card_prod, ZMod.card, sq]

lemma diag_sum [NeZero q] [NeZero t] (h : q = t) (a b : t ∣ q) (H : RPoint t → ℂ) :
    (fft (pairProd a b H H) 0).re ≤ (q:ℝ)^2 * rowEnergy t H := by
  subst q
  rw [fft_zero,Complex.re_sum,rowEnergy_eq]
  simp only [pairProd,shrink_self,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  have he : ∑ x, ‖H x‖^2 = mass t * energy H := by
    rw [energy,mul_div_cancel₀ _ (mass_pos t).ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right (mass_upper t) (energy_nonneg _)

lemma offdiag_sum [NeZero q] [NeZero t] [NeZero s] (h : t ≠ s) (a : t ∣ q) (b : s ∣ q)
    (ht : Top (F t)) (hs : Top (F s)) :
    fft (pairProd a b (F t) (F s)) 0 = 0 := by
  rw [fft_zero]
  by_cases hn : t ∣ s
  · have hk : ¬s ∣ t := fun h' => h (Nat.dvd_antisymm hn h')
    have hz := congrArg (conj : ℂ →+* ℂ) (hs.sum_orth b a hk (fun x => conj (F t x)))
    simpa only [pairProd,map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using hz
  exact ht.sum_orth a b hn (fun x => conj (F s x))

lemma zero_bound [NeZero t] [NeZero s] [NeZero (Nat.lcm t s)]
    (ht : Top (F t)) (hs : Top (F s)) (M L : ℕ) :
    ((M:ℝ)*L/(Nat.lcm t s:ℝ)^2) * (fft (levelPair F t s) 0).re ≤
      if t = s then (M:ℝ)*L*rowEnergy t (F t) else 0 := by
  by_cases h : t = s
  · subst s
    rw [ite_eq_left rfl]
    have hd := diag_sum (Nat.lcm_self t) (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) (F t)
    have hq : (0:ℝ) < (Nat.lcm t t:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    apply (mul_le_mul_of_nonneg_left hd (by positivity :
      0 ≤ (M:ℝ)*L/(Nat.lcm t t:ℝ)^2)).trans
    exact le_of_eq (by field_simp)
  · rw [ite_eq_right h,levelPair,offdiag_sum h _ _ ht hs,Complex.zero_re,mul_zero]

end
end WangSieve.Compare

end SourceProjCompareZero

/- ProjCompareDual -/
section SourceProjCompareDual

namespace WangSieve.Compare
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

variable {P q M L K e t s : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint} {A : Finset ZPoint}

lemma cost_eq [NeZero (Nat.lcm t s)] (F : Family) (M L K : ℕ) (u : ZPoint) :
    dualCost K M L F t s u =
      ((M:ℝ)*L / (Nat.lcm t s:ℝ)^2) * (dualResidual K M L (levelPair F t s) u).re := by
  simp [dualCost,NeZero.ne (Nat.lcm t s)]

variable [NeZero P]

lemma pair_comparison (w : Windows T M L I W Z) (b : Block T I F) (ht : t ∈ I) (hs : s ∈ I) :
    bulk W Z (levelPair F t s) - (∑ u ∈ rays (4*T^2) M L, strip W Z (levelPair F t s) u) ≤
      (if t = s then (M:ℝ)*L*rowEnergy t (F t) else 0) +
      (∑ u ∈ rays (4*T^2) M L, dualCost ⌈64*T^2⌉₊ M L F t s u) -
      ∑ u ∈ rays (4*T^2) M L,
        rem (Nat.lcm t s) (err M L W Z) u * (F t (red t u) * conj (F s (red s u))).re := by
  have := b.nz ht
  have := b.nz hs
  have := b.lcm_nz ht hs
  have hh := pair_is_layer (b.new t ht) (b.new s hs)
  rw [bulk_minus_strips (Nat.lcm_dvd (w.levels _ ht) (w.levels _ hs))
    (b.lcm_le ht hs) (b.lcm_ceil ht hs) w.hm w.hl w.hw w.hz hh]
  simp_rw [levelPair_red,cost_eq]
  exact sub_le_sub_right (add_le_add_left (zero_bound (b.new t ht) (b.new s hs) M L) _) _

lemma all_comparison (w : Windows T M L I W Z) (b : Block T I F) :
    (∑ t ∈ I, ∑ s ∈ I,
      (bulk W Z (levelPair F t s) - ∑ u ∈ rays (4*T^2) M L, strip W Z (levelPair F t s) u)) ≤
      (M:ℝ)*L * (∑ t ∈ I, rowEnergy t (F t)) + dualError T M L I F -
        origError T M L I F (err M L W Z) := by
  have h := sum_le_sum (s:=I) (fun t ht => sum_le_sum (s:=I) (fun s hs =>
    pair_comparison w b ht hs))
  simp_rw [sum_sub_distrib,sum_add_distrib] at h
  have h₁ : (∑ t ∈ I, ∑ s ∈ I, if t = s then (M:ℝ)*L*rowEnergy t (F t) else 0) =
      (M:ℝ)*L*(∑ t ∈ I, rowEnergy t (F t)) := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_ite_eq,ite_eq_left ht]
  rw [h₁] at h
  simp_rw [sum_sub_distrib]
  exact h

end
end WangSieve.Compare

end SourceProjCompareDual

/- ProjComparePrimal -/
section SourceProjComparePrimal

namespace WangSieve.Compare
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

variable {P q M L e t s : ℕ} {W Z : ZMod P → ℝ} {T : ℝ}
  {I : Finset ℕ} {F : Family} {u : ZPoint} {A : Finset ZPoint}

def testWeight (W Z : ZMod P → ℝ) (I : Finset ℕ) (F : Family) (v : RPoint P) : ℝ :=
  Line.weight W Z v * ‖acts I F (center v)‖^2

lemma acts_expand (I : Finset ℕ) (F : Family) (v : ZPoint) :
    ‖acts I F v‖^2 =
      ∑ t ∈ I, ∑ s ∈ I, (levelPair F t s (red (Nat.lcm t s) v)).re := by
  have h (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [h,acts,map_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_sum,Complex.re_sum]
  exact sum_congr rfl fun s _ => congrArg Complex.re (levelPair_red F t s v).symm

lemma testWeight_sum [NeZero P] (W Z : ZMod P → ℝ) (I : Finset ℕ) (F : Family) :
    (∑ v : RPoint P, testWeight W Z I F v) =
      ∑ t ∈ I, ∑ s ∈ I, bulk W Z (levelPair F t s) := by
  simp_rw [testWeight,acts_expand,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_comm

variable [NeZero P]

lemma Windows.acts_red (w : Windows T M L I W Z) (F : Family) (u : ZPoint) :
    acts I F (center (red P u)) = acts I F u := by
  exact sum_congr rfl fun t ht => congrArg (F t) (center_red_dvd (w.levels t ht) _)

lemma Windows.acts_neg (w : Windows T M L I W Z) (b : Block T I F) (v : RPoint P) :
    acts I F (center (-v)) = acts I F (center v) := by
  refine sum_congr rfl fun t ht => ?_
  have := b.nz ht
  have he (h : t ∣ P) : shrink h (-v) = -shrink h v := by
    apply Prod.ext <;> simp [shrink,-ZMod.castHom_apply]
  rw [red_center_dvd (w.levels t ht),red_center_dvd (w.levels t ht),he,
    layer_neg (b.new t ht).toLayer]

lemma Windows.testWeight_neg (w : Windows T M L I W Z) (b : Block T I F) (v : RPoint P) :
    testWeight W Z I F (-v) = testWeight W Z I F v := by
  rw [testWeight,testWeight,Line.weight_neg w.hw w.hz,w.acts_neg b]

lemma Windows.testWeight_pos (w : Windows T M L I W Z) (F : Family) (v : RPoint P) :
    0 ≤ testWeight W Z I F v := mul_nonneg (Line.weight_nonneg w.hw w.hz _) (sq_nonneg _)

lemma Windows.testWeight_cover (w : Windows T M L I W Z) (F : Family) (v : ZPoint)
    (hx : 8*v.1.natAbs ≤ M) (hy : 8*v.2.natAbs ≤ L) :
    ‖acts I F v‖^2 ≤ 10000 * testWeight W Z I F (red P v) := by
  have k : 1 ≤ 10000 * Line.weight W Z (red P v) := calc
    (1:ℝ) = 10000 * ((1/100:ℝ) * (1/100)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (w.lowW _ hx) (w.lowZ _ hy) (by norm_num) (w.hw.bounds _).1)
      (by norm_num)
  rw [testWeight,w.acts_red,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) k

lemma Windows.testWeight_scale (w : Windows T M L I W Z) (F : Family) (m : ℕ) (u : ZPoint) :
    testWeight W Z I F (scaleP (m:ZMod P) (red P u)) =
      ∑ t ∈ I, ∑ s ∈ I, Line.weight W Z (scaleP (m:ZMod P) (red P u)) *
        (levelPair F t s (scaleP (m:ZMod (Nat.lcm t s)) (red (Nat.lcm t s) u))).re := by
  rw [testWeight,← timesZ_red,w.acts_red,acts_expand]
  simp_rw [mul_sum,timesZ_red]

lemma Windows.strips_sum (w : Windows T M L I W Z) (F : Family) (U : Finset ZPoint) :
    2 * (∑ u ∈ U, ∑ m ∈ lineRange P u,
      testWeight W Z I F (scaleP (m:ZMod P) (red P u))) =
      ∑ t ∈ I, ∑ s ∈ I, ∑ u ∈ U, strip W Z (levelPair F t s) u := by
  have hu (u : ZPoint) :
      2 * (∑ m ∈ lineRange P u, testWeight W Z I F (scaleP (m:ZMod P) (red P u))) =
        ∑ t ∈ I, ∑ s ∈ I, strip W Z (levelPair F t s) u := by
    simp_rw [w.testWeight_scale,strip,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_comm
  rw [mul_sum]
  simp_rw [hu]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_comm

lemma primal_comparison (w : Windows T M L I W Z) (b : Block T I F)
    (ha : ∀ v ∈ A, prim v ∧ oriented v ∧ 8*v.1.natAbs ≤ M ∧ 8*v.2.natAbs ≤ L) :
    (∑ v ∈ A \ rays (4*T^2) M L, ‖acts I F v‖^2) ≤
      10000 * ∑ t ∈ I, ∑ s ∈ I,
        (bulk W Z (levelPair F t s) - ∑ u ∈ rays (4*T^2) M L, strip W Z (levelPair F t s) u) := by
  have hc (v) (hv : v ∈ A) : prim v ∧ oriented v ∧ centerBox P v := by
    obtain ⟨h₁,h₂,hx,hy⟩ := ha v hv
    have := w.maxM
    have := w.maxL
    exact ⟨h₁,h₂,by unfold centerBox; omega⟩
  have h := sum_primal_rays (4*T^2) M L hc (testWeight W Z I F)
    (w.testWeight_pos F) (w.testWeight_neg b)
  rw [w.strips_sum,testWeight_sum,← le_sub_iff_add_le,
    ← sum_sub_distrib] at h
  simp_rw [← sum_sub_distrib] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun v hv =>
    w.testWeight_cover F v (ha v (mem_sdiff.mp hv).1).2.2.1 (ha v (mem_sdiff.mp hv).1).2.2.2

end
end WangSieve.Compare

end SourceProjComparePrimal

/- ProjCombine -/
section SourceProjCombine

namespace WangSieve

open Compare

/-- Exact cancellation of the original and dual ray terms, leaving the
diagonal estimate and the two prescribed residual bilinear forms. -/
theorem poisson_comparison : PoissonComparison := by
  intro T M L ht hm hl _ I hi F hf A ha
  have b : Compare.Block T I F := ⟨ht,hi,hf⟩
  obtain ⟨P,hP,W,Z,w⟩ := windows_exist b hm hl
  refine ⟨err M L W Z,fun e _ u hu => err_bound w.size hm hl w.hw w.hz e u hu,?_⟩
  exact (primal_comparison w b ha).trans
    (mul_le_mul_of_nonneg_left (all_comparison w b) (by norm_num))

end WangSieve

end SourceProjCombine

/- ProjGroupDef -/
section SourceProjGroupDef

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius

noncomputable section

def GoodPart (g a h : ℕ) : Prop :=
  0 < h ∧ h ∣ g ∧ a ∣ h ∧ Nat.Coprime h (g/h) ∧
    ∀ n : ℕ, Nat.Coprime a n → Nat.Coprime h n

def sharedPart (g a : ℕ) : ℕ :=
  if hh : ∃ h, GoodPart g a h then Classical.choose hh else 1

instance sharedPart_neZero (g a : ℕ) : NeZero (sharedPart g a) := by
  unfold sharedPart
  split
  · rename_i h
    exact ⟨(Classical.choose_spec h).1.ne'⟩
  exact ⟨one_ne_zero⟩

def sharedLevel (g a : ℕ) := g / sharedPart g a
def sharedLine (g a : ℕ) := sharedPart g a / a

def sliced (F : Family) {h : ℕ} (z : RPoint h) : Family :=
  fun m => RPoint.slice (F (h*m)) z

def sharedMean (F : Family) (g a x y : ℕ) (u : ZPoint) : ℂ :=
  meanArc (q := sharedPart g a)
    (fun z => sliced F z (sharedLevel g a * x) (red _ u) *
      conj (sliced F z (sharedLevel g a * y) (red _ u))) u (sharedLine g a)

def shareFactor (g a b e0 : ℕ) : ℝ :=
  (μ (a/b):ℝ) * (μ e0:ℝ) * g * b * psi (sharedPart g a) / ((a:ℝ)*psi (sharedLine g a))

def shareY (T V : ℝ) (g b e0 e1 e2 : ℕ) : ℝ :=
  T^2 / ((g:ℝ)*b*e0*e1*e2*V)

def shareX (T : ℝ) (g x y : ℕ) : ℝ := ((g:ℝ)*x / T) * ((g:ℝ)*y / T)

def groupTerm (T : ℝ) (M L K : ℕ) (F : Family) (g a b e0 e1 e2 x y : ℕ) (u : ZPoint) : ℝ :=
  let Y := shareY T (rayLength M L u) g b e0 e1 e2
  let X := shareX T g x y
  (μ e1:ℝ) * (μ e2:ℝ) * ((M:ℝ)*L/T^2 * shareFactor g a b e0) *
    (rayRem K (rayRatio M L u) (Y*X) / X) * (sharedMean F g a x y u).re

def cleanDivs (n d : ℕ) := n.divisors.filter (fun e : ℕ => Nat.Coprime e d)

def PairGrouping : Prop :=
  ∀ (T : ℝ) (M L K : ℕ) (F : Family) (g x y : ℕ) (u : ZPoint),
    0 < T → 0 < M → 0 < L → 0 < g → 0 < x → 0 < y → x.Coprime y → prim u →
    (∀ [NeZero (g*x)], Top (F (g*x))) → (∀ [NeZero (g*y)], Top (F (g*y))) →
    dualCost K M L F (g*x) (g*y) u =
      ∑ a ∈ cleanDivs g (x*y), ∑ b ∈ a.divisors, ∑ e0 ∈ (g/a).divisors,
        ∑ e1 ∈ cleanDivs x (g/a), ∑ e2 ∈ cleanDivs y (g/a),
          groupTerm T M L K F g a b e0 e1 e2 x y u

end

end WangSieve

end SourceProjGroupDef

/- ProjDualArith -/
section SourceProjDualArith

namespace WangSieve.DualMath

open Finset
open scoped Classical
noncomputable section
variable {q g x y t s a d : ℕ}

lemma lcm_quotient (hq : 0 < q) (hs : s ∣ q) (hd : d ∣ q) :
    Nat.lcm s d = q ↔ (q/s).Coprime (q/d) := by
  constructor
  · intro he
    let c := Nat.gcd (q/s) (q/d)
    have hcs : c*s ∣ q := by
      rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hs).mp (Nat.gcd_dvd_left _ _)
    have hcd : c*d ∣ q := by
      rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.gcd_dvd_right _ _)
    have hc := Nat.lcm_dvd hcs hcd
    rw [Nat.lcm_mul_left,he] at hc
    exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_right hq).mp (by rw [one_mul];exact hc))
  · intro hc
    have hl := Nat.lcm_dvd hs hd
    have h1 : q / s.lcm d = 1 :=
      Nat.eq_one_of_dvd_one ((Nat.dvd_gcd
        (Nat.div_dvd_div_left hl (Nat.dvd_lcm_left _ _))
        (Nat.div_dvd_div_left hl (Nat.dvd_lcm_right _ _))).trans (dvd_of_eq hc.gcd_eq_one))
    simpa only [h1,one_mul] using Nat.div_mul_cancel hl

lemma simultaneous_lcm (hq : 0 < q) (hl : t.lcm s = q) (hd : d ∣ q) :
    (t ∣ s.lcm d ∧ s ∣ t.lcm d) ↔ (q/d).Coprime ((q/s)*(q/t)) := by
  have ht : t ∣ q := hl ▸ Nat.dvd_lcm_left t s
  have hs : s ∣ q := hl ▸ Nat.dvd_lcm_right t s
  rw [Nat.coprime_mul_iff_right, (show (q/d).Coprime (q/s) ↔ (q/s).Coprime (q/d) from Nat.coprime_comm),
    (show (q/d).Coprime (q/t) ↔ (q/t).Coprime (q/d) from Nat.coprime_comm), ← lcm_quotient hq hs hd, ← lcm_quotient hq ht hd]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨Nat.dvd_antisymm (Nat.lcm_dvd hs hd) (hl ▸ Nat.lcm_dvd h1 (Nat.dvd_lcm_left _ _)),
      Nat.dvd_antisymm (Nat.lcm_dvd ht hd) (hl ▸ Nat.lcm_dvd (Nat.dvd_lcm_left _ _) h2)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1.symm ▸ ht,h2.symm ▸ hs⟩

lemma lcm_frame (hc : x.Coprime y) :
    (g*x).lcm (g*y) = g*x*y := by
  rw [Nat.lcm_mul_left,hc.lcm_eq_mul,mul_assoc]

lemma active_iff (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hd : d ∣ g*x*y) :
    (g*x ∣ (g*y).lcm d ∧ g*y ∣ (g*x).lcm d) ↔
      (g*x*y/d).Coprime (x*y) := by
  have hl : g*x*y/(g*y) = x :=
    Nat.div_eq_of_eq_mul_right (Nat.mul_pos hg hy) (by ring)
  rw [simultaneous_lcm (q:=g*x*y) (by positivity) (lcm_frame hc) hd,
    hl,Nat.mul_div_cancel_left _ (Nat.mul_pos hg hx)]

lemma active_arithmetic (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hd : d ∣ g*x*y) (ha : g*x ∣ (g*y).lcm d ∧ g*y ∣ (g*x).lcm d) :
    let a := g*x*y/d
    a ∣ g ∧ a.Coprime (x*y) ∧ d = g/a*x*y := by
  let a := g*x*y/d
  have hp : 0 < g*x*y := by positivity
  have hac : a.Coprime (x*y) := (active_iff hg hx hy hc hd).mp ha
  have had : a ∣ g := hac.dvd_of_dvd_mul_right (by rw [← mul_assoc];exact Nat.div_dvd_of_dvd hd)
  have hpa := Nat.pos_of_dvd_of_pos had hg
  refine ⟨had,hac,?_⟩
  change d = g/a*x*y
  apply Nat.eq_of_mul_eq_mul_left hpa
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' had]
  exact Nat.div_mul_cancel hd

lemma sum_active {A : Type*} [AddCommMonoid A] (hg : 0 < g) (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (f : ℕ → A)
    (hs : ∀ d ∈ (g*x*y).divisors,
      (¬ g*x ∣ (g*y).lcm d ∨ ¬ g*y ∣ (g*x).lcm d) → f d = 0) :
    (∑ d ∈ (g*x*y).divisors, f d) =
      ∑ a ∈ g.divisors with a.Coprime (x*y), f (g/a*x*y) := by
  have hp : 0 < g*x*y := by positivity
  rw [← Nat.sum_div_divisors (g*x*y) f]
  let D := g.divisors.filter fun a => a.Coprime (x*y)
  have hsub : D ⊆ (g*x*y).divisors := by
    intro a ha
    have h := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _,hp.ne'⟩
  calc
    _ = ∑ a ∈ D, f (g*x*y/a) := by
      symm
      refine sum_subset hsub fun a ha hn => ?_
      have hd := (Nat.mem_divisors.mp ha).1
      have had := Nat.div_dvd_of_dvd hd
      refine hs _ (Nat.mem_divisors.mpr ⟨had,hp.ne'⟩) (not_and_or.mp ?_)
      intro h
      obtain ⟨h₁,h₂,_⟩ := active_arithmetic hg hx hy hc had h
      rw [Nat.div_div_self hd hp.ne'] at h₁ h₂
      exact hn (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hg.ne'⟩,h₂⟩)
    _ = _ := by
      refine sum_congr rfl fun a ha => congrArg f ?_
      have had := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
      exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_dvd_of_pos had hg)
        (by rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' had])

end
end WangSieve.DualMath

end SourceProjDualArith
