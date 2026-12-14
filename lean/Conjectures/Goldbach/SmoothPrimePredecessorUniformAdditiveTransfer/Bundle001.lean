import Mathlib

section
section
open scoped BigOperators
open Finset

namespace SmoothPred.D2




structure SlotOp (ι : Type*) (J : ℕ) (α : Type*) where
  pick : ι → Fin (J + 1)
  kept : ι → Fin J → α
  old : ι → α
  new : ι → α

namespace SlotOp
variable {ι α : Type*} {J : ℕ}

def src (e : SlotOp ι J α) : ι → Fin (J+1) → α :=
  fun i => Fin.insertNth (e.pick i) (e.old i) (e.kept i)

def dst (e : SlotOp ι J α) : ι → Fin (J+1) → α :=
  fun i => Fin.insertNth (e.pick i) (e.new i) (e.kept i)



def ofSrc (pick : ι → Fin (J+1)) (a : ι → Fin (J+1) → α) (b : ι → α) :
    SlotOp ι J α :=
  ⟨pick, fun i => Fin.removeNth (pick i) (a i), fun i => a i (pick i), b⟩



def srcEquiv : SlotOp ι J α ≃
    (ι → Fin (J+1)) × (ι → Fin (J+1) → α) × (ι → α) where
  toFun e := (e.pick, e.src, e.new)
  invFun t := ofSrc t.1 t.2.1 t.2.2
  left_inv e := by
    cases e
    simp only [ofSrc, src, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  right_inv t := by
    rcases t with ⟨pick, a, b⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    exact Fin.insertNth_self_removeNth (pick i) (a i)



theorem dst_eq_update (e : SlotOp ι J α) (i : ι) :
    e.dst i = Function.update (e.src i) (e.pick i) (e.new i) := by
  simp only [src, dst, Fin.update_insertNth]

def reverse (e : SlotOp ι J α) : SlotOp ι J α :=
  ⟨e.pick, e.kept, e.new, e.old⟩

@[simp] theorem reverse_reverse (e : SlotOp ι J α) : e.reverse.reverse = e := by
  cases e
  rfl

@[simp] theorem src_reverse (e : SlotOp ι J α) : e.reverse.src = e.dst := rfl
@[simp] theorem dst_reverse (e : SlotOp ι J α) : e.reverse.dst = e.src := rfl



theorem insertNth_injective_iff (p : Fin (J+1)) (x : α) (f : Fin J → α) :
    Function.Injective (Fin.insertNth p x f) ↔
      Function.Injective f ∧ x ∉ Set.range f := by
  constructor
  · intro h
    constructor
    · intro i j hij
      apply Fin.succAbove_right_injective (p := p)
      apply h
      simpa only [Fin.insertNth_apply_succAbove] using hij
    · rintro ⟨i, hi⟩
      have hp : p.succAbove i = p := h (by simpa only
        [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hi)
      exact Fin.succAbove_ne p i hp
  · rintro ⟨hf, hx⟩ u v huv
    rcases Fin.eq_self_or_eq_succAbove p u with hu | ⟨i,hu⟩
    · subst u
      rcases Fin.eq_self_or_eq_succAbove p v with hv | ⟨j,hv⟩
      · exact hv.symm
      · rw [hv] at huv
        exact (hx ⟨j, by simpa only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove] using huv.symm⟩).elim
    · rcases Fin.eq_self_or_eq_succAbove p v with hv | ⟨j,hv⟩
      · rw [hu,hv] at huv
        exact (hx ⟨i, by simpa only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove] using huv⟩).elim
      · rw [hu,hv] at huv ⊢
        exact congrArg (p.succAbove)
          (hf (by simpa only [Fin.insertNth_apply_succAbove] using huv))




def Valid (e : SlotOp ι J α) (B : ι → Set α) : Prop :=
  ∀ i, Function.Injective (e.kept i) ∧
    (∀ j, e.kept i j ∈ B i) ∧ e.old i ∈ B i ∧ e.new i ∈ B i ∧
    e.old i ∉ Set.range (e.kept i) ∧ e.new i ∉ Set.range (e.kept i) ∧
    e.old i ≠ e.new i

theorem valid_iff_src (e : SlotOp ι J α) (B : ι → Set α) :
    e.Valid B ↔ ∀ i, Function.Injective (e.src i) ∧
      (∀ j, e.src i j ∈ B i) ∧ e.new i ∈ B i ∧ e.new i ∉ Set.range (e.src i) := by
  unfold Valid
  apply forall_congr'
  intro i
  simp only [src, insertNth_injective_iff, Fin.range_insertNth]
  rw [Fin.forall_iff_succAbove (e.pick i)]
  have hnot : e.new i ∉ Set.insert (e.old i) (Set.range (e.kept i)) ↔
      e.old i ≠ e.new i ∧ e.new i ∉ Set.range (e.kept i) := by
    change (¬ (e.new i = e.old i ∨ e.new i ∈ Set.range (e.kept i))) ↔ _
    rw [not_or]
    exact and_congr (not_congr eq_comm) Iff.rfl
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hnot]
  tauto

@[simp] theorem valid_reverse_iff (e : SlotOp ι J α) (B : ι → Set α) :
    e.reverse.Valid B ↔ e.Valid B := by
  simp only [Valid, reverse]
  apply forall_congr'
  intro i
  rw [ne_comm (a := e.new i)]
  tauto


def reverseEquiv (B : ι → Set α) : {e : SlotOp ι J α // e.Valid B} ≃
    {e : SlotOp ι J α // e.Valid B} where
  toFun e := ⟨e.val.reverse, (valid_reverse_iff _ _).mpr e.property⟩
  invFun e := ⟨e.val.reverse, (valid_reverse_iff _ _).mpr e.property⟩
  left_inv e := Subtype.ext (reverse_reverse e.val)
  right_inv e := Subtype.ext (reverse_reverse e.val)

section Products
variable [Fintype ι] [CommMonoid α]

def srcProd (e : SlotOp ι J α) : α := ∏ i, ∏ j, e.src i j
def dstProd (e : SlotOp ι J α) : α := ∏ i, ∏ j, e.dst i j
def sharedProd (e : SlotOp ι J α) : α := ∏ i, ∏ j, e.kept i j
def oldProd (e : SlotOp ι J α) : α := ∏ i, e.old i
def newProd (e : SlotOp ι J α) : α := ∏ i, e.new i

@[simp] theorem srcProd_reverse (e : SlotOp ι J α) :
    e.reverse.srcProd = e.dstProd := rfl

@[simp] theorem dstProd_reverse (e : SlotOp ι J α) :
    e.reverse.dstProd = e.srcProd := rfl

@[simp] theorem sharedProd_reverse (e : SlotOp ι J α) :
    e.reverse.sharedProd = e.sharedProd := rfl

@[simp] theorem oldProd_reverse (e : SlotOp ι J α) :
    e.reverse.oldProd = e.newProd := rfl

@[simp] theorem newProd_reverse (e : SlotOp ι J α) :
    e.reverse.newProd = e.oldProd := rfl


theorem srcProd_eq (e : SlotOp ι J α) : e.srcProd = e.oldProd * e.sharedProd := by
  simp only [srcProd, oldProd, sharedProd, src, Fin.prod_insertNth, prod_mul_distrib]

theorem dstProd_eq (e : SlotOp ι J α) : e.dstProd = e.newProd * e.sharedProd := by
  simpa only [srcProd_reverse, oldProd_reverse, sharedProd_reverse] using
    srcProd_eq e.reverse

end Products
end SlotOp

section Algebra
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable {S C : Type*} [CommRing S] [Div S] [CommMonoid C] [StarMul C]

def det2 (P Q : S × S) : S := P.1 * Q.2 - Q.1 * P.2

def SlotOp.detCondition (e : SlotOp ι J ℕ) (P Q : S × S) : Prop :=
  det2 P Q = (e.srcProd : S) - (e.dstProd : S)

omit [Div S] in
@[simp] theorem SlotOp.detCondition_reverse_iff (e : SlotOp ι J ℕ) (P Q : S × S) :
    e.reverse.detCondition Q P ↔ e.detCondition P Q := by
  have hd : det2 Q P = -(det2 P Q) := by unfold det2; ring
  simp only [SlotOp.detCondition, SlotOp.srcProd_reverse, SlotOp.dstProd_reverse,
    hd, ← neg_sub (a := (e.srcProd : S)), neg_inj]



def SlotOp.phaseArg (e : SlotOp ι J ℕ) (P Q : S × S) (a : S) : S :=
  a * (P.1 * Q.2 / (e.srcProd : S) - Q.1 * P.2 / (e.dstProd : S))

@[simp] theorem SlotOp.phaseArg_reverse (e : SlotOp ι J ℕ) (P Q : S × S) (a : S) :
    e.reverse.phaseArg Q P a = -(e.phaseArg P Q a) := by
  simp only [SlotOp.phaseArg, SlotOp.srcProd_reverse, SlotOp.dstProd_reverse]
  ring





def SlotOp.edgeWeight (e : SlotOp ι J ℕ) (P Q : S × S) (a : S)
    (prefactor ξ : ℕ → C) (phase : S → C) : C :=
  prefactor e.sharedProd * ξ e.newProd * star (ξ e.oldProd) * phase (e.phaseArg P Q a)

theorem SlotOp.edgeWeight_reverse (e : SlotOp ι J ℕ) (P Q : S × S) (a : S)
    (prefactor ξ : ℕ → C) (phase : S → C)
    (hpref : ∀ D, star (prefactor D) = prefactor D)
    (hphase : ∀ t, phase (-t) = star (phase t)) :
    e.reverse.edgeWeight Q P a prefactor ξ phase = star (e.edgeWeight P Q a prefactor ξ phase) := by
  simp only [SlotOp.edgeWeight, SlotOp.sharedProd_reverse, SlotOp.oldProd_reverse,
    SlotOp.newProd_reverse, SlotOp.phaseArg_reverse, hphase, star_mul', hpref, star_star]
  ac_rfl

end Algebra

section Prefactors
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable {R : Type*} [Field R] [CharZero R]


def slotPrefactor (V : ι → R) (ratio : R) (J : ℕ) : R :=
  (((J+1 : ℕ) : R) ^ Fintype.card ι)⁻¹ * (∏ i, (V i)⁻¹) * ratio


def statePrefactor (V : ι → R) (J : ℕ) : R :=
  ∏ i, ((V i)⁻¹) ^ (J+1)




theorem slot_sum_prefactor (V : ι → R) (ratio : R) :
    (∑ _pick : ι → Fin (J+1), statePrefactor V J * slotPrefactor V ratio J) =
      (∏ i, ((V i)⁻¹) ^ (J+2)) * ratio := by
  simp only [statePrefactor, slotPrefactor, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  let n : R := ((J+1 : ℕ) : R) ^ Fintype.card ι
  have hn : n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J))
  change n * ((∏ i, ((V i)⁻¹) ^ (J+1)) * (n⁻¹ * (∏ i, (V i)⁻¹) * ratio)) = _
  calc
    _ = n * n⁻¹ * (((∏ i, ((V i)⁻¹) ^ (J+1)) * (∏ i, (V i)⁻¹)) * ratio) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul, ← prod_mul_distrib]; simp only [pow_succ]

end Prefactors

section ComplexWeight
variable {ι : Type*} [Fintype ι] {J : ℕ}



noncomputable def phaseExp (τ t : ℝ) : ℂ :=
  Complex.exp ((↑(τ*t) : ℂ) * Complex.I)

theorem phaseExp_neg (τ t : ℝ) : phaseExp τ (-t) = star (phaseExp τ t) := by
  rw [phaseExp, phaseExp, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
    neg_mul]



theorem SlotOp.complexEdgeWeight_reverse (e : SlotOp ι J ℕ) (P Q : ℝ × ℝ) (a τ : ℝ)
    (prefactor : ℕ → ℝ) (ξ : ℕ → ℂ) :
    e.reverse.edgeWeight Q P a (fun D => (prefactor D : ℂ)) ξ (phaseExp τ) =
      star (e.edgeWeight P Q a (fun D => (prefactor D : ℂ)) ξ (phaseExp τ)) := by
  apply SlotOp.edgeWeight_reverse
  · intro D
    rw [Complex.star_def, Complex.conj_ofReal]
  · exact phaseExp_neg τ





def SlotOp.EdgeAllowed (e : SlotOp ι J ℕ) (P Q : ℝ × ℝ)
    (B : ι → Set ℕ) (good : (ℝ × ℝ) → (ι → Fin (J+1) → ℕ) → Prop)
    (labelBox sharedBox : ℕ → Prop) : Prop :=
  e.Valid B ∧ good P e.src ∧ good Q e.dst ∧ labelBox e.oldProd ∧ labelBox e.newProd ∧
    sharedBox e.sharedProd ∧ e.detCondition P Q

@[simp] theorem SlotOp.edgeAllowed_reverse_iff (e : SlotOp ι J ℕ) (P Q : ℝ × ℝ)
    (B : ι → Set ℕ) (good : (ℝ × ℝ) → (ι → Fin (J+1) → ℕ) → Prop)
    (labelBox sharedBox : ℕ → Prop) :
    e.reverse.EdgeAllowed Q P B good labelBox sharedBox ↔
      e.EdgeAllowed P Q B good labelBox sharedBox := by
  simp only [SlotOp.EdgeAllowed, SlotOp.valid_reverse_iff, SlotOp.src_reverse, SlotOp.dst_reverse,
    SlotOp.oldProd_reverse, SlotOp.newProd_reverse, SlotOp.sharedProd_reverse,
    SlotOp.detCondition_reverse_iff]
  tauto

open scoped Classical in


theorem SlotOp.gatedComplexEdgeWeight_reverse (e : SlotOp ι J ℕ) (P Q : ℝ × ℝ) (a τ : ℝ)
    (B : ι → Set ℕ) (good : (ℝ × ℝ) → (ι → Fin (J+1) → ℕ) → Prop)
    (labelBox sharedBox : ℕ → Prop) (prefactor : ℕ → ℝ) (ξ : ℕ → ℂ) :
    (if e.reverse.EdgeAllowed Q P B good labelBox sharedBox then
      e.reverse.edgeWeight Q P a (fun D => (prefactor D : ℂ)) ξ (phaseExp τ) else 0) =
    star (if e.EdgeAllowed P Q B good labelBox sharedBox then
      e.edgeWeight P Q a (fun D => (prefactor D : ℂ)) ξ (phaseExp τ) else 0) := by
  split
  · rename_i h
    have ho := (SlotOp.edgeAllowed_reverse_iff _ _ _ _ _ _ _).mp h
    simpa only [ho, ite_true] using
      e.complexEdgeWeight_reverse P Q a τ prefactor ξ
  · rename_i h
    have ho := mt (SlotOp.edgeAllowed_reverse_iff _ _ _ _ _ _ _).mpr h
    simp only [ho, ite_false, star_zero]

end ComplexWeight


end SmoothPred.D2
end


section
open MeasureTheory Finset
open scoped ENNReal

namespace SmoothPred.D3




noncomputable def collisionArcs (m : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc 0 1 ∩ ⋃ a ∈ Finset.Icc 0 m,
    Set.Icc (((a:ℝ)-ε)/(m:ℝ)) (((a:ℝ)+ε)/(m:ℝ))

theorem collisionArcs_measurable (m : ℕ) (ε : ℝ) :
    MeasurableSet (collisionArcs m ε) := by
  unfold collisionArcs
  exact measurableSet_Icc.inter (Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc))

theorem collision_covered {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : ε < 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {z : ℤ}
    (hz : |(m:ℝ)*x-(z:ℝ)| ≤ ε) : x ∈ collisionArcs m ε := by
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hMx : 0 ≤ (m:ℝ)*x := mul_nonneg hmp.le hx.1
  have hMx' : (m:ℝ)*x ≤ m := by simpa using mul_le_mul_of_nonneg_left hx.2 hmp.le
  have hh := abs_le.mp hz
  have hlow : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < (z:ℝ) by linarith)
  have hhigh : z < (m:ℤ)+1 := by exact_mod_cast (show (z:ℝ) < (m:ℝ)+1 by linarith)
  have h0 : 0 ≤ z := by omega
  have hzcast : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  refine ⟨hx, Set.mem_iUnion.mpr ⟨z.toNat, Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨zero_le, by omega⟩, ?_⟩⟩⟩
  constructor
  · rw [div_le_iff₀ hmp, hzcast, mul_comm x]; linarith [hh.1]
  · rw [le_div_iff₀ hmp, hzcast, mul_comm x]; linarith [hh.2]



theorem collision_volume_le {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 ≤ ε) :
    volume (collisionArcs m ε) ≤ ENNReal.ofReal (4*ε) := by
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hw (a : ℕ) : ((a:ℝ)+ε)/(m:ℝ) - ((a:ℝ)-ε)/(m:ℝ) = 2*ε/(m:ℝ) := by
    rw [← sub_div]; congr 1; ring
  have hb :
      ((m:ℝ)+1)*(2*ε/(m:ℝ)) ≤ 4*ε := by
    rw [← mul_div_assoc, div_le_iff₀ hmp]
    nlinarith only [mul_nonneg he (show 0 ≤ (m:ℝ)-1 by
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      linarith)]
  calc
    _ ≤ volume (⋃ a ∈ Finset.Icc 0 m, Set.Icc (((a:ℝ)-ε)/(m:ℝ)) (((a:ℝ)+ε)/(m:ℝ))) :=
      measure_mono Set.inter_subset_right
    _ ≤ ∑ a ∈ Finset.Icc 0 m, volume (Set.Icc (((a:ℝ)-ε)/(m:ℝ)) (((a:ℝ)+ε)/(m:ℝ))) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (((m:ℝ)+1)*(2*ε/(m:ℝ))) := by
      simp only [Real.volume_Icc, hw, sum_const, Nat.card_Icc, Nat.sub_zero]
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb




theorem bad_state_markov {α : Type*} (T : Finset α) (D : α → Finset ℕ)
    (w : α → ℝ≥0∞) (threshold : ℝ≥0∞) (K : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hmass : ∑ t ∈ T, w t ≤ 1) (hK : ∀ t ∈ T, (D t).card ≤ K)
    (hD : ∀ t ∈ T, ∀ m ∈ D t, 0 < m) :
    let E := fun t => ⋃ m ∈ D t, collisionArcs m ε
    threshold * volume {x | threshold ≤
      ∑ t ∈ T, (E t).indicator (fun _ => w t) x} ≤
      (K:ℝ≥0∞) * ENNReal.ofReal (4*ε) := by
  let E := fun t => ⋃ m ∈ D t, collisionArcs m ε
  let F : α → ℝ → ℝ≥0∞ := fun t => (E t).indicator (fun _ => w t)
  have hm (t : α) : MeasurableSet (E t) :=
    Finset.measurableSet_biUnion _ (fun _ _ => collisionArcs_measurable _ _)
  have hFm (t : α) : Measurable (F t) := measurable_const.indicator (hm t)
  have hMeas : Measurable (fun x => ∑ t ∈ T, F t x) := Finset.measurable_fun_sum _ (fun a _ => hFm a)
  have hB (t) (ht : t ∈ T) : volume (E t) ≤ (K:ℝ≥0∞)*ENNReal.ofReal (4*ε) := by
    calc
      _ ≤ ∑ m ∈ D t, volume (collisionArcs m ε) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ D t, ENNReal.ofReal (4*ε) :=
        sum_le_sum (fun m hm => collision_volume_le (hD t ht m hm) he)
      _ = ((D t).card : ℝ≥0∞)*ENNReal.ofReal (4*ε) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK t ht) zero_le
  change threshold * volume {x | threshold ≤ ∑ t ∈ T, F t x} ≤ _
  calc
    _ ≤ ∫⁻ x, (∑ t ∈ T, F t x) ∂volume := mul_meas_ge_le_lintegral hMeas _
    _ = ∑ t ∈ T, (∫⁻ x, F t x ∂volume) := lintegral_finsetSum T (fun t _ => hFm t)
    _ = ∑ t ∈ T, w t * volume (E t) := sum_congr rfl (fun t _ => lintegral_indicator_const (hm t) _)
    _ ≤ ∑ t ∈ T, w t * ((K:ℝ≥0∞)*ENNReal.ofReal (4*ε)) :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hB t ht) zero_le)
    _ = (∑ t ∈ T, w t) * ((K:ℝ≥0∞)*ENNReal.ofReal (4*ε)) := by rw [Finset.sum_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hmass (show 0 ≤ (K:ℝ≥0∞)*ENNReal.ofReal (4*ε) from zero_le)





theorem bad_state_volume_exp {α : Type*} (T : Finset α) (D : α → Finset ℕ)
    (w : α → ℝ≥0∞) (K : ℕ) {A c s : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hmass : ∑ t ∈ T, w t ≤ 1)
    (hK : ∀ t ∈ T, (D t).card ≤ K) (hD : ∀ t ∈ T, ∀ m ∈ D t, 0 < m)
    (hbound : (K:ℝ) ≤ A * Real.exp (4*s/15)) :
    let E := fun t => ⋃ m ∈ D t, collisionArcs m (c * Real.exp (-s))
    volume {x | ENNReal.ofReal (Real.exp (-s/4)) ≤
      ∑ t ∈ T, (E t).indicator (fun _ => w t) x} ≤
      ENNReal.ofReal (4*c*A*Real.exp (-29*s/60)) := by
  dsimp only
  let ε := c * Real.exp (-s)
  let δ := Real.exp (-s/4)
  have hp : 0 < δ := Real.exp_pos _
  have hε : 0 ≤ ε := mul_nonneg hc (Real.exp_pos _).le
  have hK' : (K:ℝ≥0∞) ≤ ENNReal.ofReal (A * Real.exp (4*s/15)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hbound
  have hx := bad_state_markov T D w (ENNReal.ofReal δ) K hε hmass hK hD
  dsimp only at hx
  rw [show (4*c*A*Real.exp (-29*s/60)) =
        (A * Real.exp (4*s/15))*(4*ε)/δ from ?_]
  · rw [ENNReal.ofReal_div_of_pos hp]
    apply (ENNReal.le_div_iff_mul_le
      (Or.inl ((ENNReal.ofReal_pos.mpr hp).ne')) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact hx.trans (by
      rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right hK' zero_le)
  · dsimp [δ,ε]
    rw [show -29*s/60 = (4*s/15 + (-s))-(-s/4) by ring, Real.exp_sub, Real.exp_add]
    ring

end SmoothPred.D3
end


section






open Finset

namespace SmoothPred.D3



theorem second_row_iff {u c v₀ d₀ v d : ℤ} (h₀ : u*d₀-c*v₀=1) :
    u*d-c*v=1 ↔ ∃ k : ℤ, v=v₀+k*u ∧ d=d₀+k*c := by
  constructor
  · intro h
    refine ⟨d₀*v-d*v₀, ?_, ?_⟩
    · calc
        v = v*(u*d₀-c*v₀) := by rw [h₀, mul_one]
        _ = v₀*(u*d-c*v)+(d₀*v-d*v₀)*u := by ring
        _ = _ := by rw [h, mul_one]
    · calc
        d = d*(u*d₀-c*v₀) := by rw [h₀, mul_one]
        _ = d₀*(u*d-c*v)+(d₀*v-d*v₀)*c := by ring
        _ = _ := by rw [h, mul_one]
  · rintro ⟨k, rfl, rfl⟩
    calc
      _ = u*d₀-c*v₀ := by ring
      _ = _ := h₀



theorem path_height {u c v₀ d₀ v d k : ℤ} (hv : v=v₀+k*u) (hd : d=d₀+k*c)
    (x y : ℤ) : v*x+d*y = v₀*x+d₀*y + k*(u*x+c*y) := by
  rw [hv,hd]; ring


theorem height_modEq {u c v w : ℕ} {d e : ℤ}
    (h : (u:ℤ)*d-(c:ℤ)*v=1) (h' : (u:ℤ)*e-(c:ℤ)*w=1) :
    v ≡ w [MOD u] := by
  obtain ⟨k,hk,_⟩ := (second_row_iff h).mp h'
  apply Nat.modEq_iff_dvd.mpr
  exact ⟨k, by rw [hk]; ring⟩



theorem block_inj {m x y l : ℕ} (hx : l ≤ x) (hy : l ≤ y)
    (hr : x ≡ y [MOD m]) (hb : (x-l)/m=(y-l)/m) : x=y := by
  have he : (x-l) % m=(y-l) % m := Nat.ModEq.sub_right hx hy hr
  have hh : x-l=y-l := by
    calc
      _ = m*((x-l)/m)+(x-l) % m := (Nat.div_add_mod _ _).symm
      _ = m*((y-l)/m)+(y-l) % m := by rw [hb,he]
      _ = _ := Nat.div_add_mod _ _
  omega



structure Root where
  u : ℕ
  c : ℕ
  v : ℕ
  d : ℤ
  deriving DecidableEq

def Root.IsUnit (p : Root) : Prop := (p.u:ℤ)*p.d - (p.c:ℤ)*p.v=1



def InSector (U X V Y W : ℕ) (L : ℕ → ℕ) (p : Root) : Prop :=
  U ≤ p.u ∧ p.u ≤ U+X ∧ L p.u ≤ p.c ∧ p.c ≤ L p.u+W ∧
  V ≤ p.v ∧ p.v ≤ V+Y

def key (U V S : ℕ) (L : ℕ → ℕ) (p : Root) : (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  ((p.u % S,p.c % S),(p.u-U)/S,(p.c-L p.u)/S,(p.v-V)/p.u)

theorem key_inj {U X V Y W S : ℕ} {L : ℕ → ℕ} {p q : Root}
    (hU : 0 < U) (hp : p.IsUnit) (hq : q.IsUnit)
    (hp' : InSector U X V Y W L p) (hq' : InSector U X V Y W L q)
    (he : key U V S L p = key U V S L q) : p=q := by
  rcases p with ⟨u,c,v,d⟩
  rcases q with ⟨u',c',v',d'⟩
  simp only [key, Prod.mk.injEq] at he
  unfold InSector at hp' hq'
  simp only at hp' hq'
  unfold Root.IsUnit at hp hq
  simp only at hp hq
  obtain ⟨⟨hu,hc⟩,huq,hcq,hvq⟩ := he
  have heu : u=u' := block_inj hp'.1 hq'.1 hu huq
  subst u'
  have hec : c=c' := block_inj hp'.2.2.1 hq'.2.2.1 hc hcq
  subst c'
  have hev : v=v' := block_inj hp'.2.2.2.2.1 hq'.2.2.2.2.1 (height_modEq hp hq) hvq
  subst v'
  have hpos : 0 < u := hU.trans_le hp'.1
  have hu0 : (u:ℤ) ≠ 0 := by omega
  have hed : d=d' := Int.eq_of_mul_eq_mul_left hu0 (by omega)
  subst d'
  rfl




theorem card_sector {U X V Y W S : ℕ} {L : ℕ → ℕ}
    (R : Finset Root) (C : Finset (ℕ × ℕ)) (hU : 0 < U)
    (hunit : ∀ p ∈ R, p.IsUnit)
    (hsector : ∀ p ∈ R, InSector U X V Y W L p)
    (hres : ∀ p ∈ R, (p.u % S,p.c % S) ∈ C) :
    R.card ≤ C.card * ((X/S+1) * ((W/S+1) * (Y/U+1))) := by
  let K := C ×ˢ (range (X/S+1) ×ˢ (range (W/S+1) ×ˢ range (Y/U+1)))
  have hmap : Set.MapsTo (key U V S L) ↑R ↑K := by
    intro p hp
    obtain ⟨hu,hu',hc,hc',hv,hv'⟩ := hsector p hp
    have h1 : (p.u-U)/S ≤ X/S := Nat.div_le_div_right (by omega)
    have h2 : (p.c-L p.u)/S ≤ W/S := Nat.div_le_div_right (by omega)
    have h3 : (p.v-V)/p.u ≤ Y/U := by
      apply (Nat.le_div_iff_mul_le hU).mpr
      calc
        _ ≤ (p.v-V)/p.u*p.u := Nat.mul_le_mul_left _ hu
        _ ≤ p.v-V := Nat.div_mul_le_self _ _
        _ ≤ Y := by omega
    exact mem_product.mpr ⟨hres p hp,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le h1),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le h2),mem_range.mpr (Nat.lt_succ_of_le h3)⟩⟩⟩
  have hinj : Set.InjOn (key U V S L) ↑R :=
    fun p hp q hq => key_inj hU (hunit p hp) (hunit q hq) (hsector p hp) (hsector q hq)
  simpa only [K,card_product,card_range] using card_le_card_of_injOn _ hmap hinj



def InWedge (U X V Y D a b : ℕ) (p : Root) : Prop :=
  U ≤ p.u ∧ p.u ≤ U+X ∧ a*p.u ≤ D*p.c ∧ D*p.c ≤ b*p.u ∧
  V ≤ p.v ∧ p.v ≤ V+Y

theorem wedge_to_sector {U X V Y D a b : ℕ} {p : Root}
    (hD : 0 < D) (hab : a ≤ b) (hp : InWedge U X V Y D a b p) :
    InSector U X V Y ((b-a)*(U+X)/D+1) (fun u => a*u/D) p := by
  obtain ⟨hu,hu',hc,hc',hv,hv'⟩ := hp
  refine ⟨hu,hu',Nat.div_le_of_le_mul hc,?_,hv,hv'⟩
  let M := (b-a)*(U+X)
  have hcap : D*p.c ≤ a*p.u+M := by
    calc
      _ ≤ b*p.u := hc'
      _ = (a+(b-a))*p.u := by rw [Nat.add_sub_of_le hab]
      _ = a*p.u+(b-a)*p.u := by rw [add_mul]
      _ ≤ a*p.u+M := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu') _
  have h1 := Nat.lt_mul_div_succ (a*p.u) hD
  have h2 := Nat.lt_mul_div_succ M hD
  have ht : D*p.c < D*(a*p.u/D+(M/D+1)+1) := by
    apply lt_of_le_of_lt hcap
    calc
      _ < D*(a*p.u/D+1)+D*(M/D+1) := Nat.add_lt_add h1 h2
      _ = _ := by ring
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)

private theorem block_bound (X S : ℕ) : S*(X/S+1) ≤ X+S := by
  rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _



theorem card_wedge {U X V Y S D a b : ℕ}
    (R : Finset Root) (C : Finset (ℕ × ℕ))
    (hU : 0 < U) (hS : 0 < S) (hD : 0 < D) (hab : a ≤ b) (hb : b ≤ D)
    (hC : C.card ≤ S) (hunit : ∀ p ∈ R, p.IsUnit)
    (hw : ∀ p ∈ R, InWedge U X V Y D a b p)
    (hres : ∀ p ∈ R, (p.u % S,p.c % S) ∈ C) :
    D*S*R.card ≤ (Y/U+1) * ((U+X)^2*(b-a) + D*(3*(U+X)*S+2*S^2)) := by
  let H := U+X
  let W := (b-a)*H/D+1
  let T := Y/U+1
  have hcard : R.card ≤ S*((X/S+1)*((W/S+1)*T)) :=
    (card_sector R C hU hunit (fun p hp => wedge_to_sector hD hab (hw p hp)) hres).trans
      (Nat.mul_le_mul_right _ hC)
  have hu : S*(X/S+1) ≤ H+S :=
    (block_bound X S).trans (Nat.add_le_add_right (Nat.le_add_left X U) _)
  have hc : D*(S*(W/S+1)) ≤ (b-a)*H+D*(S+1) := by
    calc
      _ ≤ D*(W+S) := Nat.mul_le_mul_left _ (block_bound W S)
      _ = D*((b-a)*H/D)+D*(S+1) := by dsimp [W]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hδ : b-a ≤ D := (Nat.sub_le b a).trans hb
  have h1 : S*H*(b-a) ≤ S*H*D := Nat.mul_le_mul_left _ hδ
  have h2 : D*H ≤ D*H*S := by simpa using Nat.mul_le_mul_left (D*H) hS
  have h3 : D*S ≤ D*S*S := by simpa using Nat.mul_le_mul_left (D*S) hS
  calc
    _ ≤ D*S*(S*((X/S+1)*((W/S+1)*T))) := Nat.mul_le_mul_left _ hcard
    _ = T*((S*(X/S+1))*(D*(S*(W/S+1)))) := by ring
    _ ≤ T*((H+S)*((b-a)*H+D*(S+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hc)
    _ ≤ T*(H^2*(b-a)+D*(3*H*S+2*S^2)) := by
      apply Nat.mul_le_mul_left
      calc
        _ = H^2*(b-a)+D*H*S+D*S^2+(S*H*(b-a)+D*H+D*S) := by ring
        _ ≤ H^2*(b-a)+D*H*S+D*S^2+(S*H*D+D*H*S+D*S*S) :=
          Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _
        _ = _ := by ring





theorem card_wedges {ι : Type*} {U X V Y S D : ℕ}
    (I : Finset ι) (a b : ι → ℕ) (R : ι → Finset Root) (C : Finset (ℕ × ℕ))
    (hU : 0 < U) (hS : 0 < S) (hD : 0 < D)
    (hab : ∀ i ∈ I, a i ≤ b i) (hb : ∀ i ∈ I, b i ≤ D) (hC : C.card ≤ S)
    (hunit : ∀ i ∈ I, ∀ p ∈ R i, p.IsUnit)
    (hw : ∀ i ∈ I, ∀ p ∈ R i, InWedge U X V Y D (a i) (b i) p)
    (hres : ∀ i ∈ I, ∀ p ∈ R i, (p.u % S,p.c % S) ∈ C) :
    U * (D*S*(I.biUnion R).card) ≤
      (Y+U) * ((U+X)^2*(∑ i ∈ I, (b i-a i)) + I.card*(D*(3*(U+X)*S+2*S^2))) := by
  let B := D*(3*(U+X)*S+2*S^2)
  let F := fun i => (U+X)^2*(b i-a i)+B
  have hs : D*S*(I.biUnion R).card ≤ (Y/U+1) * ∑ i ∈ I, F i := by
    calc
      _ ≤ D*S*∑ i ∈ I, (R i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, D*S*(R i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ I, (Y/U+1)*F i := by
        exact Finset.sum_le_sum fun i hi =>
          card_wedge (R i) C hU hS hD (hab i hi) (hb i hi) hC
            (hunit i hi) (hw i hi) (hres i hi)
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ U*((Y/U+1)*∑ i ∈ I, F i) := Nat.mul_le_mul_left _ hs
    _ = (U*(Y/U+1))*(∑ i ∈ I, F i) := (mul_assoc _ _ _).symm
    _ ≤ (Y+U)*(∑ i ∈ I, F i) := Nat.mul_le_mul_right _ (block_bound Y U)
    _ = _ := by
      dsimp [F,B]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]



def cross (p q : Root) : ℤ := (p.u:ℤ)*q.c - (p.c:ℤ)*q.u



theorem common_label {p q : Root} {m x y z w : ℤ}
    (hzw : x*w-y*z=1)
    (hp : m ∣ (p.u:ℤ)*x+(p.c:ℤ)*y) (hq : m ∣ (q.u:ℤ)*x+(q.c:ℤ)*y) :
    m ∣ cross p q := by
  have h := dvd_sub (dvd_mul_of_dvd_left hp ((q.u:ℤ)*z+(q.c:ℤ)*w))
    (dvd_mul_of_dvd_left hq ((p.u:ℤ)*z+(p.c:ℤ)*w))
  have he : cross p q =
      ((p.u:ℤ)*x+(p.c:ℤ)*y)*((q.u:ℤ)*z+(q.c:ℤ)*w) -
      ((q.u:ℤ)*x+(q.c:ℤ)*y)*((p.u:ℤ)*z+(p.c:ℤ)*w) := by
    calc
      _ = cross p q * (x*w-y*z) := by rw [hzw,mul_one]
      _ = _ := by unfold cross; ring
  rw [he]
  exact h



theorem common_labels {p q : Root} {P : Finset ℕ} (hp : ∀ m ∈ P, m.Prime)
    (h : ∀ m ∈ P, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      (m:ℤ) ∣ (p.u:ℤ)*x+(p.c:ℤ)*y ∧ (m:ℤ) ∣ (q.u:ℤ)*x+(q.c:ℤ)*y) :
    ((∏ m ∈ P, m : ℕ):ℤ) ∣ cross p q := by
  apply Int.natCast_dvd.mpr
  apply Finset.prod_primes_dvd _ (fun m hm => (hp m hm).prime)
  intro m hm
  obtain ⟨_,_,_,_,h1,h2,h3⟩ := h m hm
  exact Int.natCast_dvd.mp (common_label h1 h2 h3)




def multiples (S : ℕ) (p : Root) : Finset (ℕ × ℕ) :=
  (range S).image fun k => (k*p.u % S,k*p.c % S)

theorem card_multiples (S : ℕ) (p : Root) : (multiples S p).card ≤ S := by
  unfold multiples
  exact card_image_le.trans (card_range _).le

private theorem reduce_scalar {m : ℤ} {S a b : ℕ} (hS : 0 < S)
    (hd : (S:ℤ) ∣ (b:ℤ)-m*a) : (m % S).toNat*a % S=b % S := by
  have hS' : (0:ℤ) < S := by omega
  have h0 := Int.emod_nonneg m hS'.ne'
  have hr : m % S ≡ m [ZMOD (S:ℤ)] := by
    unfold Int.ModEq
    rw [Int.emod_emod]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod, Int.natCast_mod, Int.natCast_mul, Int.toNat_of_nonneg h0]
  exact (hr.mul_right a).trans (Int.modEq_iff_dvd.mpr hd)

theorem mem_multiples {S : ℕ} {p q : Root} (hS : 0 < S)
    (hp : p.IsUnit) (h : (S:ℤ) ∣ cross p q) :
    (q.u % S,q.c % S) ∈ multiples S p := by
  unfold Root.IsUnit at hp
  let m := p.d*(q.u:ℤ) - (p.v:ℤ)*q.c
  have hs : (0:ℤ) < S := by omega
  have hk : (m % S).toNat < S :=
    (Int.toNat_lt (Int.emod_nonneg m hs.ne')).mpr (Int.emod_lt_of_pos m hs)
  refine mem_image.mpr ⟨(m % S).toNat,mem_range.mpr hk,Prod.ext ?_ ?_⟩
  · apply reduce_scalar hS
    have hu : (q.u:ℤ)-m*p.u = (p.v:ℤ)*cross p q := by
      calc
        _ = (q.u:ℤ)*((p.u:ℤ)*p.d-(p.c:ℤ)*p.v)-m*p.u := by rw [hp,mul_one]
        _ = _ := by dsimp [m,cross]; ring
    rw [hu]
    exact dvd_mul_of_dvd_right h _
  · apply reduce_scalar hS
    have hc : (q.c:ℤ)-m*p.c = p.d*cross p q := by
      calc
        _ = (q.c:ℤ)*((p.u:ℤ)*p.d-(p.c:ℤ)*p.v)-m*p.c := by rw [hp,mul_one]
        _ = _ := by dsimp [m,cross]; ring
    rw [hc]
    exact dvd_mul_of_dvd_right h _



theorem card_labelled_wedges {ι : Type*} {U X V Y D : ℕ} (P : Finset ℕ)
    (I : Finset ι) (a b : ι → ℕ) (R : ι → Finset Root)
    (hU : 0 < U) (hD : 0 < D) (hP : ∀ m ∈ P, m.Prime)
    (hab : ∀ i ∈ I, a i ≤ b i) (hb : ∀ i ∈ I, b i ≤ D)
    (hunit : ∀ i ∈ I, ∀ p ∈ R i, p.IsUnit)
    (hw : ∀ i ∈ I, ∀ p ∈ R i, InWedge U X V Y D (a i) (b i) p)
    (htag : ∀ m ∈ P, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ p ∈ R i, (m:ℤ) ∣ (p.u:ℤ)*x+(p.c:ℤ)*y) :
    let S := ∏ m ∈ P, m
    U * (D*S*(I.biUnion R).card) ≤
      (Y+U) * ((U+X)^2*(∑ i ∈ I, (b i-a i)) + I.card*(D*(3*(U+X)*S+2*S^2))) := by
  let S := ∏ m ∈ P, m
  have hS : 0 < S := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm => (hP m hm).ne_zero)
  by_cases hex : (I.biUnion R).Nonempty
  · obtain ⟨p,hp⟩ := hex
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
    apply card_wedges I a b R (multiples S p) hU hS hD hab hb (card_multiples _ _) hunit hw
    intro i hi q hq
    apply mem_multiples hS (hunit j hj p hpj)
    apply common_labels hP
    intro m hm
    obtain ⟨x,y,z,w,hd,hg⟩ := htag m hm
    exact ⟨x,y,z,w,hd,hg j hj p hpj,hg i hi q hq⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hex]

end SmoothPred.D3
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.D3




theorem card_labelled_real_wedges {ι : Type*} {U X V Y : ℕ} (P : Finset ℕ)
    (I : Finset ι) (a b : ι → ℝ) (R : ι → Finset Root)
    (hU : 0 < U) (hP : ∀ m ∈ P, m.Prime)
    (hab : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hunit : ∀ i ∈ I, ∀ p ∈ R i, p.IsUnit)
    (hw : ∀ i ∈ I, ∀ p ∈ R i, U ≤ p.u ∧ p.u ≤ U+X ∧
      a i ≤ (p.c : ℝ)/(p.u : ℝ) ∧ (p.c : ℝ)/(p.u : ℝ) ≤ b i ∧ V ≤ p.v ∧ p.v ≤ V+Y)
    (htag : ∀ m ∈ P, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ p ∈ R i, (m:ℤ) ∣ (p.u:ℤ)*x+(p.c:ℤ)*y) :
    let S : ℝ := (∏ m ∈ P, m : ℕ)
    (U:ℝ)*S*((I.biUnion R).card : ℝ) ≤
      ((Y:ℝ)+U) * (((U:ℝ)+X)^2 * (∑ i ∈ I, (b i-a i)) +
        (I.card:ℝ)*(3*((U:ℝ)+X)*S+2*S^2)) := by
  classical
  dsimp only
  let S : ℕ := ∏ m ∈ P, m
  let C : ℝ := ((Y:ℝ)+U)*((U:ℝ)+X)^2*((I.card:ℝ)*2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨D,hD⟩ := exists_nat_gt (C/ε+1)
  have hD0 : (0:ℝ) < D := by linarith [div_nonneg hC hε.le]
  have hDn : 0 < D := Nat.cast_pos.mp hD0
  have hCe : C < (D:ℝ)*ε := (div_lt_iff₀ hε).mp (by linarith)
  let A (i : ι) := ⌊(D:ℝ)*a i⌋₊
  let B (i : ι) := ⌈(D:ℝ)*b i⌉₊
  have hA (i) (hi : i ∈ I) : (A i : ℝ) ≤ (D:ℝ)*a i :=
    Nat.floor_le (mul_nonneg hD0.le (hab i hi).1)
  have hB (i) : (D:ℝ)*b i ≤ (B i : ℝ) := Nat.le_ceil _
  have hAB (i) (hi : i ∈ I) : A i ≤ B i :=
    Nat.cast_le.mp ((hA i hi).trans ((mul_le_mul_of_nonneg_left (hab i hi).2.1 hD0.le).trans (hB i)))
  have hBD (i) (hi : i ∈ I) : B i ≤ D :=
    Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left (hab i hi).2.2 hD0.le)
  have hW (i) (hi : i ∈ I) (p) (hp : p ∈ R i) :
      InWedge U X V Y D (A i) (B i) p := by
    obtain ⟨hu,hu',hl,hr,hv,hv'⟩ := hw i hi p hp
    have hup : (0:ℝ) < p.u := Nat.cast_pos.mpr (hU.trans_le hu)
    have hl' := (le_div_iff₀ hup).mp hl
    have hr' := (div_le_iff₀ hup).mp hr
    refine ⟨hu,hu',?_,?_,hv,hv'⟩
    · apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      calc
        _ ≤ ((D:ℝ)*a i)*(p.u:ℝ) := mul_le_mul_of_nonneg_right (hA i hi) hup.le
        _ = (D:ℝ)*(a i*(p.u:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl' hD0.le
    · apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      calc
        _ ≤ (D:ℝ)*(b i*(p.u:ℝ)) := mul_le_mul_of_nonneg_left hr' hD0.le
        _ = ((D:ℝ)*b i)*(p.u:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hB i) hup.le
  have hlen : (∑ i ∈ I, ((B i-A i : ℕ) : ℝ)) ≤
      (D:ℝ)*(∑ i ∈ I, (b i-a i))+(I.card:ℝ)*2 := by
    calc
      _ ≤ ∑ i ∈ I, ((D:ℝ)*(b i-a i)+2) := by
        apply sum_le_sum
        intro i hi
        have ha := Nat.lt_floor_add_one ((D:ℝ)*a i)
        have hb := Nat.ceil_lt_add_one (mul_nonneg hD0.le ((hab i hi).1.trans (hab i hi).2.1))
        change (D:ℝ)*a i < (A i:ℝ)+1 at ha
        change (B i:ℝ) < (D:ℝ)*b i+1 at hb
        rw [Nat.cast_sub (hAB i hi)]
        linarith
      _ = _ := by simp [sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
  have hcN := card_labelled_wedges P I A B R hU hDn hP hAB hBD hunit hW htag
  have hcR : ((U * (D*S*(I.biUnion R).card) : ℕ) : ℝ) ≤
      (((Y+U) * ((U+X)^2*(∑ i ∈ I, (B i-A i)) +
        I.card*(D*(3*(U+X)*S+2*S^2))) : ℕ) : ℝ) := Nat.cast_le.mpr hcN
  push_cast at hcR
  apply le_of_mul_le_mul_left (a := (D:ℝ)) _ hD0
  calc
    _ = (U:ℝ)*((D:ℝ)*(S:ℝ)*((I.biUnion R).card:ℝ)) := by dsimp [S]; ring
    _ ≤ _ := hcR
    _ ≤ ((Y:ℝ)+U) *
      (((U:ℝ)+X)^2*((D:ℝ)*(∑ i ∈ I, (b i-a i))+(I.card:ℝ)*2) +
        (I.card:ℝ)*((D:ℝ)*(3*((U:ℝ)+X)*(S:ℝ)+2*(S:ℝ)^2))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)) le_rfl) (by positivity)
    _ = (D:ℝ)*(((Y:ℝ)+U)*(((U:ℝ)+X)^2*(∑ i ∈ I, (b i-a i))+
      (I.card:ℝ)*(3*((U:ℝ)+X)*(S:ℝ)+2*(S:ℝ)^2)))+C := by dsimp [C]; ring
    _ ≤ _ := by dsimp [S] at *; rw [mul_add]; linarith only [hCe]





theorem card_labelled_real_wedges_normalized {ι : Type*} {U X V Y : ℕ} (P : Finset ℕ)
    (I : Finset ι) (a b : ι → ℝ) (R : ι → Finset Root)
    (hU : 0 < U) (hUV : U ≤ V) (C : ℝ) (hC : 0 ≤ C)
    (hX : (X:ℝ) ≤ C*(U:ℝ)) (hY : (Y:ℝ) ≤ C*(V:ℝ))
    (hP : ∀ m ∈ P, m.Prime) (hab : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hunit : ∀ i ∈ I, ∀ p ∈ R i, p.IsUnit)
    (hw : ∀ i ∈ I, ∀ p ∈ R i, U ≤ p.u ∧ p.u ≤ U+X ∧
      a i ≤ (p.c : ℝ)/(p.u : ℝ) ∧ (p.c : ℝ)/(p.u : ℝ) ≤ b i ∧ V ≤ p.v ∧ p.v ≤ V+Y)
    (htag : ∀ m ∈ P, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ p ∈ R i, (m:ℤ) ∣ (p.u:ℤ)*x+(p.c:ℤ)*y) :
    let S : ℝ := (∏ m ∈ P, m : ℕ)
    ((I.biUnion R).card : ℝ)/((U:ℝ)*(V:ℝ)) ≤
      (C+1)*((C+1)^2*(∑ i ∈ I, (b i-a i))/S +
        (I.card:ℝ)*(3*(C+1)/(U:ℝ)+2*S/(U:ℝ)^2)) := by
  classical
  let S : ℝ := (∏ m ∈ P, m : ℕ)
  let W : ℝ := ∑ i ∈ I, (b i-a i)
  have hS : 0 < S := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm => (hP m hm).ne_zero))
  have hu : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hv : 0 < (V:ℝ) := Nat.cast_pos.mpr (hU.trans_le hUV)
  have hW : 0 ≤ W := sum_nonneg (fun i hi => sub_nonneg.mpr (hab i hi).2.1)
  have hA : (U:ℝ)+X ≤ (C+1)*(U:ℝ) := by linarith only [hX]
  have hB : (Y:ℝ)+U ≤ (C+1)*(V:ℝ) := by
    linarith only [hY, show (U:ℝ) ≤ (V:ℝ) from Nat.cast_le.mpr hUV]
  let T := ((U:ℝ)+X)^2*W + (I.card:ℝ)*(3*((U:ℝ)+X)*S+2*S^2)
  let T' := ((C+1)*(U:ℝ))^2*W + (I.card:ℝ)*(3*((C+1)*(U:ℝ))*S+2*S^2)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTT' : T ≤ T' := by
    unfold T T'
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2) hW)
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA (by norm_num)) hS.le) le_rfl) (by positivity))
  have h0 : (U:ℝ)*S*((I.biUnion R).card : ℝ) ≤ ((Y:ℝ)+U)*T :=
    card_labelled_real_wedges P I a b R hU hP hab hunit hw htag
  have h1 := h0.trans (mul_le_mul hB hTT' hT0 (by positivity))
  have hden : 0 < (U:ℝ)^2*S*(V:ℝ) := mul_pos (mul_pos (pow_pos hu _) hS) hv
  change _ ≤ (C+1)*((C+1)^2*W/S + (I.card:ℝ)*(3*(C+1)/(U:ℝ)+2*S/(U:ℝ)^2))
  calc
    _ = ((U:ℝ)*S*((I.biUnion R).card : ℝ))/((U:ℝ)^2*S*(V:ℝ)) := by
      field_simp [hu.ne',hv.ne',hS.ne']
    _ ≤ (((C+1)*(V:ℝ))*T')/((U:ℝ)^2*S*(V:ℝ)) :=
      div_le_div_of_nonneg_right h1 hden.le
    _ = _ := by
      unfold T'
      field_simp [hu.ne',hv.ne',hS.ne']

end SmoothPred.D3
end

end


section
section
open Finset
open scoped BigOperators

namespace SmoothPred
namespace D1

private def quad (n u v : ℕ) : Fin 4 → ℕ :=
  ![u.gcd v, u / u.gcd v, v / u.gcd v, n / u.lcm v]

private theorem quad_recover {n u v : ℕ} :
    quad n u v 0 * quad n u v 1 = u ∧ quad n u v 0 * quad n u v 2 = v := by
  simp only [quad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left u v), Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)⟩

private theorem quad_prod {n u v : ℕ} (hn : n ≠ 0) (hu : u ∣ n) (hv : v ∣ n) :
    ∏ i, quad n u v i = n := by
  have hg : 0 < u.gcd v := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero (by
    intro h; exact hn (by simpa [h] using hu)))
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have h3 := Nat.gcd_mul_lcm u v
  have h4 := Nat.mul_div_cancel' (Nat.lcm_dvd hu hv)
  rw [Fin.prod_univ_four]
  change u.gcd v * (u / u.gcd v) * (v / u.gcd v) * (n / u.lcm v) = n
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = (u.gcd v * (u / u.gcd v)) * (u.gcd v * (v / u.gcd v)) *
          (n / u.lcm v) := by ac_rfl
    _ = u * v * (n / u.lcm v) := by rw [h1, h2]
    _ = u.gcd v * (u.lcm v * (n / u.lcm v)) := by rw [← h3, mul_assoc]
    _ = _ := by rw [h4]

private theorem quad_pos {n u v : ℕ} (hn : n ≠ 0) (hu : u ∣ n) (hv : v ∣ n)
    (i : Fin 4) : 0 < quad n u v i := by
  by_contra! h
  have hz : quad n u v i = 0 := by omega
  exact hn ((quad_prod hn hu hv).symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) hz))

private theorem exists_max_slot (q : Fin 4 → ℕ) : ∃ j, ∀ i, q i ≤ q j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ q univ_nonempty
  exact ⟨j, fun _ => hj _ (mem_univ _)⟩

private noncomputable def maxSlot (q : Fin 4 → ℕ) : Fin 4 :=
  Classical.choose (exists_max_slot q)

private theorem le_maxSlot (q : Fin 4 → ℕ) (i : Fin 4) : q i ≤ q (maxSlot q) :=
  Classical.choose_spec (exists_max_slot q) i

private theorem rotate_prod (q : Fin 4 → ℕ) (j : Fin 4) :
    q j * (q (j + 1) * q (j + 2) * q (j + 3)) = ∏ i, q i := by
  have h : (∏ i : Fin 4, q (j + i)) = ∏ i, q i :=
    Finset.prod_equiv (Equiv.addLeft j) (fun _ => by simp) (fun _ _ => rfl)
  rw [Fin.prod_univ_four] at h
  simpa only [add_zero, mul_assoc] using h

private theorem bound_drop {q : Fin 4 → ℕ} {n D : ℕ}
    (hp : ∏ i, q i = n) (hD : n^3 ≤ D^4) :
    let j := maxSlot q
    q (j + 1) * q (j + 2) * q (j + 3) ≤ D := by
  dsimp only
  let j := maxSlot q
  let d := q (j + 1) * q (j + 2) * q (j + 3)
  have hd : d ≤ q j ^ 3 := by
    dsimp [d]
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_maxSlot q _) (le_maxSlot q _)) (le_maxSlot q _)
  have hpr : q j * d = n := (rotate_prod q j).trans hp
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.zero_le _)
  calc
    d ^ 4 = d ^ 3 * d := by rw [pow_succ]
    _ ≤ d ^ 3 * (q j ^ 3) := Nat.mul_le_mul_left _ hd
    _ = n ^ 3 := by rw [← mul_pow, mul_comm d, hpr]
    _ ≤ _ := hD

private theorem quot_inj {A d h k : ℕ} (hh : d ∣ A*h+1) (hk : d ∣ A*k+1)
    (hq : h/d = k/d) : h = k := by
  have hg : d.gcd A = 1 := by
    apply Nat.dvd_one.mp
    have g1 : d.gcd A ∣ A*h := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d A) h
    have g2 : d.gcd A ∣ A*h+1 := (Nat.gcd_dvd_left d A).trans hh
    simpa using Nat.dvd_sub g2 g1
  have hm : A*h+1 ≡ A*k+1 [MOD d] := by
    exact (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hk).symm
  have hr := Nat.ModEq.cancel_left_of_coprime hg (hm.add_right_cancel' 1)
  change h % d = k % d at hr
  calc
    h = d * (h/d) + h % d := (Nat.div_add_mod _ _).symm
    _ = d * (k/d) + k % d := by rw [hq,hr]
    _ = k := Nat.div_add_mod _ _

private abbrev Triple := ℕ × ℕ × ℕ

private def volume (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

private def drop (q : Fin 4 → ℕ) (j : Fin 4) : Triple :=
  (q (j+1), q (j+2), q (j+3))

private theorem vol_drop (q : Fin 4 → ℕ) (j : Fin 4) :
    q j * volume (drop q j) = ∏ i, q i := rotate_prod q j

private theorem recover_quad {q r : Fin 4 → ℕ} {j : Fin 4}
    (hpos : 0 < volume (drop q j)) (h : drop q j = drop r j)
    (hp : (∏ i, q i) = ∏ i, r i) : q = r := by
  have hj : q j = r j := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      _ = ∏ i, q i := vol_drop q j
      _ = ∏ i, r i := hp
      _ = _ := by rw [← vol_drop r j, ← h]
  have h1 : q (j+1) = r (j+1) := congrArg Prod.fst h
  have h2 : q (j+2) = r (j+2) := congrArg (fun t => t.2.1) h
  have h3 : q (j+3) = r (j+3) := congrArg (fun t => t.2.2) h
  funext i
  have hi : j + (i - j) = i := by rw [add_comm, sub_add_cancel]
  have hf : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rw [← hi]
  rcases hf (i-j) with z|z|z|z
  · simpa [z] using hj
  · simpa [z] using h1
  · simpa [z] using h2
  · simpa [z] using h3

private def source (A H : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Icc 1 H).sigma fun h => (A*h+1).divisors ×ˢ (A*h+1).divisors

private def triples (D : ℕ) : Finset Triple :=
  (Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)).filter fun t => volume t ≤ D

private def target (H D : ℕ) : Finset (Fin 4 × (Σ _ : Triple, ℕ)) :=
  univ ×ˢ (triples D).sigma fun t => range (H / volume t + 1)

private noncomputable def pack (A : ℕ) (x : Σ _ : ℕ, ℕ × ℕ) :
    Fin 4 × (Σ _ : Triple, ℕ) :=
  let q := quad (A*x.1+1) x.2.1 x.2.2
  let j := maxSlot q
  let t := drop q j
  (j, ⟨t, x.1 / volume t⟩)

private theorem mem_source {A H : ℕ} {x : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ source A H) :
    1 ≤ x.1 ∧ x.1 ≤ H ∧ x.2.1 ∣ A*x.1+1 ∧ x.2.2 ∣ A*x.1+1 := by
  rcases mem_sigma.mp hx with ⟨h, hw⟩
  rcases mem_Icc.mp h with ⟨h1, h2⟩
  rcases mem_product.mp hw with ⟨hu,hv⟩
  exact ⟨h1,h2,(Nat.mem_divisors.mp hu).1,(Nat.mem_divisors.mp hv).1⟩

private theorem volume_bounds {u v w D : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u*v*w ≤ D) : u ≤ D ∧ v ≤ D ∧ w ≤ D := by
  have h1 : u ≤ u*v := by simpa using Nat.mul_le_mul_left u hv
  have h2 : v ≤ u*v := by simpa using Nat.mul_le_mul_right v hu
  have h3 : u*v ≤ u*v*w := by simpa using Nat.mul_le_mul_left (u*v) hw
  have h4 : w ≤ u*v*w := by simpa using Nat.mul_le_mul_right w (Nat.mul_pos hu hv)
  exact ⟨h1.trans (h3.trans h),h2.trans (h3.trans h),h4.trans h⟩

private theorem pack_mem {A H D N : ℕ} (hN : A*H+1 ≤ N) (hND : N^3 ≤ D^4) :
    Set.MapsTo (pack A) ↑(source A H) ↑(target H D) := by
  intro x hx
  obtain ⟨_, hh, hu, hv⟩ := mem_source hx
  have hn : A*x.1+1 ≠ 0 := by omega
  let q := quad (A*x.1+1) x.2.1 x.2.2
  let j := maxSlot q
  have hp := quad_prod hn hu hv
  have pos : ∀ i, 0 < q i := quad_pos hn hu hv
  have hsize : (A*x.1+1)^3 ≤ D^4 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left A hh) |>.trans hN) 3).trans hND
  have hvol : volume (drop q j) ≤ D := bound_drop hp hsize
  obtain ⟨ha,hb,hc⟩ := volume_bounds (pos (j+1)) (pos (j+2)) (pos (j+3)) hvol
  have ht : drop q j ∈ triples D :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pos (j+1),ha⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨pos (j+2),hb⟩, mem_Icc.mpr ⟨pos (j+3),hc⟩⟩⟩,hvol⟩
  change (j, ⟨drop q j, x.1 / volume (drop q j)⟩) ∈ target H D
  exact mem_product.mpr ⟨mem_univ _, mem_sigma.mpr ⟨ht,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hh))⟩⟩

private theorem pack_inj (A H : ℕ) : Set.InjOn (pack A) ↑(source A H) := by
  intro x hx y hy he
  obtain ⟨_,_,hxu,hxv⟩ := mem_source hx
  obtain ⟨_,_,hyu,hyv⟩ := mem_source hy
  have hnx : A*x.1+1 ≠ 0 := by omega
  have hny : A*y.1+1 ≠ 0 := by omega
  let q := quad (A*x.1+1) x.2.1 x.2.2
  let r := quad (A*y.1+1) y.2.1 y.2.2
  let j := maxSlot q
  let k := maxSlot r
  have hj : j = k := congrArg Prod.fst he
  have ht : drop q j = drop r k := congrArg (fun e => e.2.1) he
  have hquot : x.1 / volume (drop q j) = y.1 / volume (drop r k) :=
    congrArg (fun e => e.2.2) he
  have hxprod : q j * volume (drop q j) = A*x.1+1 :=
    (vol_drop q j).trans (quad_prod hnx hxu hxv)
  have hyprod : r k * volume (drop r k) = A*y.1+1 :=
    (vol_drop r k).trans (quad_prod hny hyu hyv)
  have hxdiv : volume (drop q j) ∣ A*x.1+1 := by
    rw [← hxprod]; exact dvd_mul_left _ _
  have hydiv : volume (drop q j) ∣ A*y.1+1 := by
    rw [ht, ← hyprod]; exact dvd_mul_left _ _
  have hxy := quot_inj hxdiv hydiv (by rw [← ht] at hquot; exact hquot)
  have hpq : (∏ i, q i) = ∏ i, r i :=
    (quad_prod hnx hxu hxv).trans (by rw [hxy, quad_prod hny hyu hyv])
  have hpos : 0 < volume (drop q j) := by
    have hp := quad_pos hnx hxu hxv
    exact Nat.mul_pos (Nat.mul_pos (hp (j+1)) (hp (j+2))) (hp (j+3))
  have hqq : q = r := recover_quad hpos (by simpa only [← hj] using ht) hpq
  have hrx := @quad_recover (A*x.1+1) x.2.1 x.2.2
  have hry := @quad_recover (A*y.1+1) y.2.1 y.2.2
  have hu : x.2.1 = y.2.1 := hrx.1.symm.trans
    ((congrArg (fun f : Fin 4 → ℕ => f 0 * f 1) hqq).trans hry.1)
  have hv : x.2.2 = y.2.2 := hrx.2.symm.trans
    ((congrArg (fun f : Fin 4 → ℕ => f 0 * f 2) hqq).trans hry.2)
  cases x
  cases y
  simp_all [Prod.ext_iff]



private theorem progression_divisors_sq_count {A H D N : ℕ} (hN : A*H+1 ≤ N) (hND : N^3 ≤ D^4) :
    (∑ h ∈ Icc 1 H, ((A*h+1).divisors.card)^2) ≤
      4 * ∑ t ∈ triples D, (H / volume t + 1) := by
  have h := card_le_card_of_injOn (pack A) (pack_mem hN hND) (pack_inj A H)
  simpa [source, target, card_sigma, card_product, pow_two] using h


section OrderedField
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private theorem frac_bound {H d : ℕ} (hd : 0 < d) (hle : d ≤ H) :
    ((H / d + 1 : ℕ) : 𝕜) ≤ 2 * (H : 𝕜) * (1/(d : 𝕜)) := by
  have h1 : ((H / d : ℕ) : 𝕜) ≤ (H : 𝕜) / (d : 𝕜) := Nat.cast_div_le
  have h2 : (1 : 𝕜) ≤ (H : 𝕜) / (d : 𝕜) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd), one_mul]
    exact Nat.cast_le.mpr hle
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (H : 𝕜) / (d : 𝕜) + (H : 𝕜) / (d : 𝕜) := add_le_add h1 h2
    _ = _ := by simp only [div_eq_mul_inv, one_mul]; ring

private theorem sum_triples_le (D : ℕ) :
    (∑ t ∈ triples D, (1 : 𝕜) / (volume t : 𝕜)) ≤
      (∑ h ∈ Icc 1 D, (1 : 𝕜) / (h : 𝕜))^3 := by
  calc
    _ ≤ ∑ t ∈ (Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)), (1 : 𝕜) / (volume t : 𝕜) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      simp only [sum_product, volume, Nat.cast_mul, one_div, mul_inv]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring




theorem progression_divisors_sq_harmonic {A H D N : ℕ}
    (hN : A*H+1 ≤ N) (hND : N^3 ≤ D^4) (hDH : D ≤ H) :
    (∑ h ∈ Icc 1 H, (((A*h+1).divisors.card : 𝕜)^2)) ≤
      8 * (H : 𝕜) * (∑ d ∈ Icc 1 D, (1 : 𝕜) / (d : 𝕜))^3 := by
  have base : (((∑ h ∈ Icc 1 H, ((A*h+1).divisors.card)^2) : ℕ) : 𝕜) ≤
      ((4 * ∑ t ∈ triples D, (H / volume t + 1) : ℕ) : 𝕜) :=
    Nat.cast_le.mpr (progression_divisors_sq_count hN hND)
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at base
  calc
    _ ≤ 4 * ∑ t ∈ triples D, ((H / volume t + 1 : ℕ) : 𝕜) := base
    _ ≤ 4 * ∑ t ∈ triples D, 2 * (H : 𝕜) * (1 / (volume t : 𝕜)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum (fun t ht => ?_)) (by norm_num)
      obtain ⟨hts, htd⟩ := mem_filter.mp ht
      obtain ⟨hu, hvw⟩ := mem_product.mp hts
      obtain ⟨hv, hw⟩ := mem_product.mp hvw
      exact frac_bound
        (Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1) (mem_Icc.mp hw).1)
        (htd.trans hDH)
    _ = (8 * (H : 𝕜)) * ∑ t ∈ triples D, (1 : 𝕜) / (volume t : 𝕜) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_triples_le D)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg H))


theorem progression_divisors_mixed_harmonic {A B H D N : ℕ}
    (hA : A*H+1 ≤ N) (hB : B*H+1 ≤ N) (hND : N^3 ≤ D^4) (hDH : D ≤ H) :
    (∑ h ∈ Icc 1 H, ((A*h+1).divisors.card : 𝕜) * ((B*h+1).divisors.card : 𝕜)) ≤
      8 * (H : 𝕜) * (∑ d ∈ Icc 1 D, (1 : 𝕜) / (d : 𝕜))^3 := by
  have hAA := progression_divisors_sq_harmonic (𝕜 := 𝕜) hA hND hDH
  have hBB := progression_divisors_sq_harmonic (𝕜 := 𝕜) hB hND hDH
  have h := Finset.sum_le_sum (s := Icc 1 H) (fun h _ =>
    show 2 * (((A*h+1).divisors.card : 𝕜) * ((B*h+1).divisors.card : 𝕜)) ≤
      ((A*h+1).divisors.card : 𝕜)^2 + ((B*h+1).divisors.card : 𝕜)^2 by
      have := sq_nonneg (((A*h+1).divisors.card : 𝕜) - ((B*h+1).divisors.card : 𝕜))
      linarith only [this])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith only [h, hAA, hBB]


private theorem card_factor_fiber_le (S : Finset (ℕ × ℕ)) {n : ℕ} (hn : n ≠ 0) :
    ((S.filter fun uv => uv.1*uv.2 = n).card) ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro uv h
    exact Nat.mem_divisors.mpr ⟨⟨uv.2, (mem_filter.mp h).2.symm⟩, hn⟩
  · intro u hu v hv h
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have hp : 0 < u.1 := Nat.pos_of_ne_zero (fun hz => hn (by
      rw [hz, zero_mul] at hu'
      exact hu'.symm))
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hp (by rw [hu', h, hv']))

private theorem weighted_factor_fiber_le (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → 𝕜)
    {n : ℕ} {C : 𝕜} (hn : n ≠ 0) (hC : 0 ≤ C) (hw : ∀ uv, w uv ≤ C) :
    (∑ uv ∈ S.filter (fun uv => uv.1*uv.2 = n), w uv) ≤ C * (n.divisors.card : 𝕜) := by
  calc
    _ ≤ ∑ _uv ∈ S.filter (fun uv => uv.1*uv.2 = n), C := sum_le_sum (fun uv _ => hw uv)
    _ = C * ((S.filter fun uv => uv.1*uv.2 = n).card : 𝕜) := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_factor_fiber_le S hn)) hC




theorem progression_weighted_factor_fibers {A B H D N : ℕ}
    (hA : A*H+1 ≤ N) (hB : B*H+1 ≤ N) (hND : N^3 ≤ D^4) (hDH : D ≤ H)
    (S T : Finset (ℕ × ℕ)) (w v : ℕ → ℕ × ℕ → 𝕜) {C₁ C₂ : 𝕜}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hw : ∀ h uv, 0 ≤ w h uv ∧ w h uv ≤ C₁)
    (hv : ∀ h uv, 0 ≤ v h uv ∧ v h uv ≤ C₂) :
    (∑ h ∈ Icc 1 H,
      (∑ uv ∈ S.filter (fun uv => uv.1*uv.2 = A*h+1), w h uv) *
      (∑ uv ∈ T.filter (fun uv => uv.1*uv.2 = B*h+1), v h uv)) ≤
      (C₁*C₂) * (8 * (H : 𝕜) * (∑ d ∈ Icc 1 D, (1 : 𝕜) / (d : 𝕜))^3) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 H,
        (C₁ * ((A*h+1).divisors.card : 𝕜)) * (C₂ * ((B*h+1).divisors.card : 𝕜)) := by
      refine sum_le_sum (fun h _ => ?_)
      exact mul_le_mul
        (weighted_factor_fiber_le S (w h) (by omega) hC₁ (fun uv => (hw h uv).2))
        (weighted_factor_fiber_le T (v h) (by omega) hC₂ (fun uv => (hv h uv).2))
        (sum_nonneg (fun uv _ => (hv h uv).1)) (mul_nonneg hC₁ (Nat.cast_nonneg _))
    _ = (C₁*C₂) * (∑ h ∈ Icc 1 H,
          ((A*h+1).divisors.card : 𝕜) * ((B*h+1).divisors.card : 𝕜)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (progression_divisors_mixed_harmonic hA hB hND hDH) (mul_nonneg hC₁ hC₂)

end OrderedField

private theorem box_cutoff {X B H N C : ℕ} (hB : 0 < B)
    (hX : X ≤ H * B) (hN : N ≤ C * X) (hsmall : C^3 * B^4 ≤ X) :
    N^3 ≤ H^4 := by
  apply (Nat.le_of_mul_le_mul_left · (Nat.pow_pos hB))
  calc
    B^4 * N^3 ≤ B^4 * (C*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
    _ = (C^3*B^4)*X^3 := by ring
    _ ≤ X * X^3 := Nat.mul_le_mul_right (X^3) hsmall
    _ = X^4 := by ring
    _ ≤ (H*B)^4 := Nat.pow_le_pow_left hX _
    _ = _ := by ring

private theorem harmonic_bound_real (n : ℕ) :
    (∑ j ∈ Icc 1 n, 1 / (j : ℝ)) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases h : n = 0
    · simp [h]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp' : 0 < (n : ℝ) + 1 := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne', inv_div] at hl
    have hstep : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hstep] at hl
    push_cast
    linarith




theorem progression_divisors_mixed_log_box {A A' X B : ℕ}
    (hB : 0 < B) (hX : 0 < X) (ha : A ≤ 4*B) (ha' : A' ≤ 4*B)
    (hsmall : 17^3 * B^4 ≤ X) :
    let H := 4*X / B
    (∑ h ∈ Icc 1 H, ((A*h+1).divisors.card : ℝ) * ((A'*h+1).divisors.card : ℝ)) ≤
      8 * (H : ℝ) * (1 + Real.log H)^3 := by
  dsimp only
  let H := 4*X/B
  have hB' : B ≤ 3*X := by
    have h0 : B ≤ B^4 := by simpa using (pow_right_mono₀ (show 1 ≤ B by omega) (show 1 ≤ 4 by omega))
    have h1 : B^4 ≤ 17^3*B^4 := by
      simpa using Nat.mul_le_mul_right (B^4) (show 1 ≤ 17^3 by decide)
    exact (h0.trans (h1.trans hsmall)).trans (by omega)
  have hXH : X ≤ H*B := by
    have hmod := Nat.mod_lt (4*X) hB
    have hdecomp : H*B + (4*X) % B = 4*X := by
      simpa [H, mul_comm] using Nat.div_add_mod (4*X) B
    omega
  have hc : (17*X)^3 ≤ H^4 := box_cutoff hB hXH (C := 17) le_rfl hsmall
  have hAH (a : ℕ) (ha : a ≤ 4*B) : a*H+1 ≤ 17*X := by
    have hBH : B*H ≤ 4*X := by simpa [H, mul_comm] using Nat.div_mul_le_self (4*X) B
    have h4 : a*H ≤ 16*X := calc
      _ ≤ (4*B)*H := Nat.mul_le_mul_right _ ha
      _ = 4*(B*H) := by ring
      _ ≤ 4*(4*X) := Nat.mul_le_mul_left 4 hBH
      _ = _ := by ring
    omega
  refine le_trans (progression_divisors_mixed_harmonic (𝕜 := ℝ) (hAH A ha) (hAH A' ha') hc le_rfl) ?_
  have h0 : 0 ≤ ∑ d ∈ Icc 1 H, (1 : ℝ) / (d : ℝ) := sum_nonneg (fun _ _ =>
    Nat.one_div_cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (harmonic_bound_real H) 3)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg H))

end D1
end SmoothPred
end


section







open scoped BigOperators Classical
open Finset Fintype

namespace SmoothPred.D1

section
variable {ι α R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α]
variable [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]


theorem weight_union_le {β γ : Type*} (t : Finset β) (s : Finset γ) (f : γ → R)
    (P : β → γ → Prop) [DecidableRel P] [DecidablePred (fun x => ∃ i ∈ t, P i x)]
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s.filter (fun x => ∃ i ∈ t, P i x), f x) ≤
      ∑ i ∈ t, ∑ x ∈ s.filter (P i), f x := by
  simp only [sum_filter]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro x hx
  by_cases h : ∃ i ∈ t, P i x
  · obtain ⟨i, hi, hp⟩ := h
    simp only [show (∃ j ∈ t, P j x) from ⟨i, hi, hp⟩, ite_true]
    calc
      f x = (if P i x then f x else 0) := by simp only [hp, ite_true]
      _ ≤ ∑ j ∈ t, (if P j x then f x else 0) :=
        single_le_sum (f := fun j => if P j x then f x else 0)
          (fun j _ => by split; exact hf x hx; exact le_rfl) hi
  · simp only [h, ite_false]
    exact sum_nonneg (fun j _ => by split; exact hf x hx; exact le_rfl)

variable (s : ι → Finset α) (w : ι → α → R)


def listWeight (a : ι → α) : R := ∏ i, w i (a i)

omit [LinearOrder R] [IsStrictOrderedRing R] in


theorem listWeight_one_restriction
    (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (i : ι) (T : Finset α) (hT : T ⊆ s i) :
    (∑ a ∈ (piFinset s).filter (fun a => a i ∈ T), listWeight w a) =
      ∑ x ∈ T, w i x := by
  classical
  rw [← piFinset_update_eq_filter_piFinset_mem s i hT]
  simp only [listWeight]
  rw [← prod_univ_sum]
  calc
    _ = ∑ x ∈ Function.update s i T i, w i x := by
      apply Finset.prod_eq_single i
      · intro j _ hj; rw [Function.update_of_ne hj, hn]
      · simp
    _ = _ := by simp

omit [LinearOrder R] [IsStrictOrderedRing R] in

theorem listWeight_at
    (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (i : ι) (p : α) (hp : p ∈ s i) :
    (∑ a ∈ (piFinset s).filter (fun a => a i = p), listWeight w a) = w i p := by
  simpa using listWeight_one_restriction s w hn i {p} (singleton_subset_iff.mpr hp)



theorem collision_mass_le
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (T : Finset ((ι → α) × (ι → α)))
    (hT : T ⊆ piFinset s ×ˢ piFinset s) :
    (∑ z ∈ T.filter (fun z => ∃ i, z.1 i = z.2 i), listWeight w z.1 * listWeight w z.2) ≤
      ∑ i, ∑ x ∈ s i, (w i x)^2 := by
  classical
  let S := piFinset s ×ˢ piFinset s
  let C := univ.sigma s
  let f : ((ι → α) × (ι → α)) → R := fun z => listWeight w z.1 * listWeight w z.2
  let P (q : Sigma (fun _ : ι => α)) (z : (ι → α) × (ι → α)) : Prop :=
    z.1 q.1 = q.2 ∧ z.2 q.1 = q.2
  have hf (z) : 0 ≤ f z := mul_nonneg (prod_nonneg (fun i _ => hw i _))
    (prod_nonneg (fun i _ => hw i _))
  have hsub : T.filter (fun z => ∃ i, z.1 i = z.2 i) ⊆
      S.filter (fun z => ∃ q ∈ C, P q z) := by
    intro z hz
    obtain ⟨hmem, i, he⟩ := mem_filter.mp hz
    have hs := hT hmem
    have hp := (mem_piFinset.mp ((mem_product.mp hs).1)) i
    exact mem_filter.mpr ⟨hs, ⟨⟨i, z.1 i⟩, mem_sigma.mpr ⟨mem_univ _, hp⟩, rfl, he.symm⟩⟩
  calc
    _ ≤ ∑ z ∈ S.filter (fun z => ∃ q ∈ C, P q z), f z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf z)
    _ ≤ ∑ q ∈ C, ∑ z ∈ S.filter (P q), f z :=
      weight_union_le C S f P (fun z _ => hf z)
    _ = _ := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p hp
      have hs : S.filter (P ⟨i,p⟩) =
          ((piFinset s).filter (fun a => a i = p)) ×ˢ
          ((piFinset s).filter (fun a => a i = p)) := by
        ext z
        simp only [S, P, mem_filter, mem_product]
        tauto
      rw [hs, sum_product]
      simp only [f, ← mul_sum, ← sum_mul, listWeight_at s w hn i p hp, pow_two]
omit [DecidableEq ι] [DecidableEq α] in


theorem sum_sq_weights_le_card_mul_max (M : R)
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (hM : ∀ i x, x ∈ s i → w i x ≤ M) :
    (∑ i, ∑ x ∈ s i, (w i x)^2) ≤ (Fintype.card ι : R) * M := by
  calc
    _ ≤ ∑ i, ∑ x ∈ s i, M * w i x := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x hx
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hM i x hx) (hw i x)
    _ = _ := by simp only [← mul_sum, hn, mul_one, sum_const, nsmul_eq_mul,
      card_univ]




theorem boxed_count_le_mass {β : Type*} (S : Finset (β × β))
    (u μ : β → R) (C M : R)
    (hu : ∀ z ∈ S, 0 ≤ u z.1 ∧ u z.1 ≤ M ∧ 0 ≤ u z.2 ∧ u z.2 ≤ M)
    (hμ : ∀ z ∈ S, 0 ≤ μ z.1 ∧ 0 ≤ μ z.2)
    (hC : ∀ z ∈ S, u z.1 * μ z.1 = C ∧ u z.2 * μ z.2 = C) :
    (S.card : R) * C^2 ≤ M^2 * ∑ z ∈ S, μ z.1 * μ z.2 := by
  calc
    _ = ∑ _z ∈ S, C^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ z ∈ S, (u z.1 * μ z.1) * (u z.2 * μ z.2) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(hC z hz).1,(hC z hz).2,pow_two]
    _ ≤ ∑ z ∈ S, M^2 * (μ z.1 * μ z.2) := by
      apply sum_le_sum
      intro z hz
      have huM : 0 ≤ M := (hu z hz).1.trans (hu z hz).2.1
      have hm1 := mul_le_mul_of_nonneg_right (hu z hz).2.1 (hμ z hz).1
      have hm2 := mul_le_mul_of_nonneg_right (hu z hz).2.2.2 (hμ z hz).2
      calc
        _ ≤ (M * μ z.1) * (M * μ z.2) :=
          mul_le_mul hm1 hm2 (mul_nonneg (hu z hz).2.2.1 (hμ z hz).2)
            (mul_nonneg huM (hμ z hz).1)
        _ = _ := by rw [pow_two]; ac_rfl
    _ = _ := by rw [mul_sum]



theorem forbidden_mass_le
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (F : ι → Finset α) (hF : ∀ i, F i ⊆ s i) :
    (∑ z ∈ (piFinset s).filter (fun z => ∃ i, z i ∈ F i), listWeight w z) ≤
      ∑ i, ∑ x ∈ F i, w i x := by
  classical
  simpa only [mem_univ, true_and, listWeight_one_restriction s w hn _ _ (hF _)] using
    (weight_union_le univ (piFinset s) (listWeight w)
      (fun i z => z i ∈ F i) (fun z _ => prod_nonneg (fun i _ => hw i _)))

omit [LinearOrder R] [IsStrictOrderedRing R] in


theorem listWeight_two_at
    (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    {i j : ι} (hij : i ≠ j)
    {p q : α} (hp : p ∈ s i) (hq : q ∈ s j) :
    (∑ a ∈ (piFinset s).filter (fun a => a i = p ∧ a j = q), listWeight w a) =
      w i p * w j q := by
  classical
  let S := Function.update (Function.update s i {p}) j {q}
  have hS : (piFinset s).filter (fun a => a i = p ∧ a j = q) = piFinset S := by
    rw [piFinset_update_singleton_eq_filter_piFinset_eq]
    · rw [piFinset_update_singleton_eq_filter_piFinset_eq s i hp]
      ext a
      simp only [mem_filter, and_assoc]
    · rw [Function.update_of_ne hij.symm]
      exact hq
  rw [hS]
  simp only [listWeight]
  rw [← prod_univ_sum]
  let f : ι → R := fun k => ∑ t ∈ S k, w k t
  change ∏ k, f k = _
  have hjm : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hrest : (∏ k ∈ ((univ : Finset ι).erase i).erase j, f k) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (mem_erase.mp hk).imp id mem_erase.mp
    simp only [f, S, Function.update_of_ne hkj, Function.update_of_ne hki, hn]
  rw [← mul_prod_erase univ f (mem_univ i), ← mul_prod_erase _ f hjm, hrest, mul_one]
  simp [f, S, Function.update_of_ne hij]




theorem repeat_mass_le
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x ∈ s i, w i x = 1)
    (E : Finset (ι × ι)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ a ∈ (piFinset s).filter (fun a => ∃ e ∈ E, a e.1 = a e.2), listWeight w a) ≤
      ∑ e ∈ E, ∑ p ∈ s e.1 ∩ s e.2, w e.1 p * w e.2 p := by
  classical
  let C := E.sigma (fun e => s e.1 ∩ s e.2)
  let P (z : Sigma (fun _ : ι × ι => α)) (a : ι → α) : Prop :=
    a z.1.1 = z.2 ∧ a z.1.2 = z.2
  have hh (a) : 0 ≤ listWeight w a := prod_nonneg (fun i _ => hw i _)
  have hsub : (piFinset s).filter (fun a => ∃ e ∈ E, a e.1 = a e.2) ⊆
      (piFinset s).filter (fun a => ∃ z ∈ C, P z a) := by
    intro a ha
    obtain ⟨hmem,e,he,heq⟩ := mem_filter.mp ha
    have hp1 := mem_piFinset.mp hmem e.1
    have hp2 := mem_piFinset.mp hmem e.2
    exact mem_filter.mpr ⟨hmem, ⟨⟨e,a e.1⟩,
      mem_sigma.mpr ⟨he, mem_inter.mpr ⟨hp1, heq ▸ hp2⟩⟩, rfl, heq.symm⟩⟩
  calc
    _ ≤ ∑ a ∈ (piFinset s).filter (fun a => ∃ z ∈ C, P z a), listWeight w a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hh a)
    _ ≤ ∑ z ∈ C, ∑ a ∈ (piFinset s).filter (P z), listWeight w a :=
      weight_union_le C (piFinset s) (listWeight w) P (fun a _ => hh a)
    _ = _ := by
      rw [Finset.sum_sigma]
      exact sum_congr rfl fun e he => sum_congr rfl fun p hp =>
        listWeight_two_at s w hn (hE e he) (mem_inter.mp hp).1 (mem_inter.mp hp).2


theorem sum_filter_or_le {β : Type*} (S : Finset β) (f : β → R)
    (P Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ x ∈ S.filter (fun x => P x ∨ Q x), f x) ≤
      (∑ x ∈ S.filter P, f x) + ∑ x ∈ S.filter Q, f x := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases hp : P x <;> by_cases hq : Q x <;>
    simp_all only [or_true, or_false, ite_true, ite_false,
      zero_add, add_zero, le_refl, le_add_iff_nonneg_right]

end

section Padding
variable {α R : Type*} [DecidableEq α]
variable [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]



theorem pad_failure_mass_le {J : ℕ} (S F : Finset α) (hF : F ⊆ S)
    (w : α → R) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1) :
    (∑ a ∈ (piFinset (fun _ : Fin J => S)).filter
      (fun a => (∃ i j, i < j ∧ a i = a j) ∨ (∃ i, a i ∈ F)),
        listWeight (fun _ : Fin J => w) a) ≤
    ((J.choose 2 : ℕ) : R) * (∑ x ∈ S, (w x)^2) +
      (J : R) * ∑ x ∈ F, w x := by
  classical
  let T : Finset (Fin J → α) := piFinset (fun _ => S)
  let E : Finset (Fin J × Fin J) := univ.filter (fun e => e.1 < e.2)
  let f : (Fin J → α) → R := listWeight (fun _ => w)
  have hev (a : Fin J → α) : (∃ i j, i < j ∧ a i = a j) ↔
      ∃ e ∈ E, a e.1 = a e.2 := by
    constructor
    · rintro ⟨i,j,hij,h⟩
      exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hij⟩,h⟩
    · rintro ⟨⟨i,j⟩,he,h⟩
      exact ⟨i,j,(mem_filter.mp he).2,h⟩
  have hR := repeat_mass_le (fun _ : Fin J => S) (fun _ => w)
      (fun _ p => hw p) (fun _ => hn) E (fun e he => ne_of_lt ((mem_filter.mp he).2))
  have hc : E.card = J.choose 2 := by
    simpa [E, Fintype.card_fin] using (Fintype.card_product_filter_lt (α := Fin J))
  have hR' : (∑ a ∈ T.filter (fun a => ∃ i j, i < j ∧ a i = a j), f a) ≤
      ((J.choose 2 : ℕ) : R) * (∑ x ∈ S, (w x)^2) := by
    simpa only [hev, T, f, inter_self, ← pow_two, sum_const, nsmul_eq_mul, hc] using hR
  have hF' : (∑ a ∈ T.filter (fun a => ∃ i, a i ∈ F), f a) ≤
      (J : R) * ∑ x ∈ F, w x := by
    have h := forbidden_mass_le (fun _ : Fin J => S) (fun _ => w)
        (fun _ p => hw p) (fun _ => hn) (fun _ => F) (fun _ => hF)
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
    convert h using 2
    ext a
    simp only [T, mem_filter]
  apply (sum_filter_or_le T f _ _ (fun z _ => prod_nonneg (fun i _ => hw (z i)))).trans
  exact add_le_add hR' hF'




theorem pad_failure_all_bands_le {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (s F : ι → Finset α) (hF : ∀ i, F i ⊆ s i)
    (w : ι → α → R) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ x ∈ s i, w i x = 1) :
    (∑ z ∈ (piFinset (fun i => piFinset (fun _ : Fin J => s i))).filter
      (fun z => ∃ i, (∃ j k, j < k ∧ z i j = z i k) ∨ (∃ j, z i j ∈ F i)),
      ∏ i, ∏ j, w i (z i j)) ≤
    ∑ i, (((J.choose 2 : ℕ) : R) * (∑ p ∈ s i, (w i p)^2) +
      (J : R) * ∑ p ∈ F i, w i p) := by
  classical
  let row (i : ι) : Finset (Fin J → α) := piFinset fun _ => s i
  let rw (i : ι) (a : Fin J → α) : R := listWeight (fun _ => w i) a
  let bad (i : ι) (a : Fin J → α) : Prop :=
    (∃ j k, j < k ∧ a j = a k) ∨ (∃ j, a j ∈ F i)
  let badRow (i : ι) : Finset (Fin J → α) := (row i).filter (bad i)
  let all := piFinset row
  have hrn (i) : ∑ a ∈ row i, rw i a = 1 := by
    simp only [row, rw, listWeight, ← prod_univ_sum, hn, prod_const_one]
  have hrw (i a) : 0 ≤ rw i a := prod_nonneg (fun _ _ => hw i _)
  have hsub :
      all.filter (fun z => ∃ i, bad i (z i)) ⊆
        all.filter (fun z => ∃ i, z i ∈ badRow i) := by
    intro z hz
    obtain ⟨ha, i, hbi⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ha, ⟨i, mem_filter.mpr ⟨mem_piFinset.mp ha i, hbi⟩⟩⟩
  change (∑ z ∈ all.filter (fun z => ∃ i, bad i (z i)), listWeight rw z) ≤ _
  calc
    _ ≤ ∑ z ∈ all.filter (fun z => ∃ i, z i ∈ badRow i), listWeight rw z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => prod_nonneg (fun i _ => hrw i _))
    _ ≤ ∑ i, ∑ a ∈ badRow i, rw i a :=
      forbidden_mass_le row rw hrw hrn badRow (fun i => filter_subset _ _)
    _ ≤ _ := sum_le_sum fun i _ => pad_failure_mass_le (s i) (F i) (hF i) (w i) (hw i) (hn i)

end Padding

section PrimeBands
variable {ι : Type*} [DecidableEq ι] [Fintype ι]



theorem not_coprime_prod_iff_common_slot (s : ι → Finset ℕ)
    (hp : ∀ i p, p ∈ s i → p.Prime)
    (hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j)
    {a b : ι → ℕ} (ha : a ∈ piFinset s) (hb : b ∈ piFinset s) :
    ¬ (∏ i, a i).Coprime (∏ i, b i) ↔ ∃ i, a i = b i := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hprime, hpa, hpb⟩
    obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff a).mp hpa
    obtain ⟨j, _, hj⟩ := (hprime.prime.dvd_finsetProd_iff b).mp hpb
    have h1 : p = a i := (Nat.dvd_prime (hp i _ (mem_piFinset.mp ha i))).mp hi
      |>.resolve_left hprime.ne_one
    have h2 : p = b j := (Nat.dvd_prime (hp j _ (mem_piFinset.mp hb j))).mp hj
      |>.resolve_left hprime.ne_one
    have hij : i = j := hd i j p (by simpa only [h1] using (mem_piFinset.mp ha i))
      (by simpa only [h2] using (mem_piFinset.mp hb j))
    exact ⟨i, h1.symm.trans (by simpa only [hij] using h2)⟩
  · rintro ⟨i, h⟩
    refine ⟨a i, hp i _ (mem_piFinset.mp ha i), dvd_prod_of_mem a (mem_univ i), ?_⟩
    rw [h]
    exact dvd_prod_of_mem b (mem_univ i)

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]






theorem boxed_noncoprime_count_le
    (s : ι → Finset ℕ) (w : ι → ℕ → R) (c : ι → R)
    (hp : ∀ i p, p ∈ s i → p.Prime)
    (hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j)
    (hw : ∀ i p, 0 ≤ w i p) (hn : ∀ i, ∑ p ∈ s i, w i p = 1)
    (hC : ∀ i p, p ∈ s i → (p : R) * w i p = c i)
    (M B : R) (hB0 : 0 ≤ B) (hM : ∀ i p, p ∈ s i → w i p ≤ M)
    (T : Finset ((ι → ℕ) × (ι → ℕ))) (hT : T ⊆ piFinset s ×ˢ piFinset s)
    (hB : ∀ z ∈ T, (((∏ i, z.1 i) : ℕ) : R) ≤ B ∧
      (((∏ i, z.2 i) : ℕ) : R) ≤ B) :
    (((T.filter (fun z => ¬ (∏ i, z.1 i).Coprime (∏ i, z.2 i))).card : ℕ) : R) *
      (∏ i, c i)^2 ≤ B^2 * ((Fintype.card ι : R) * M) := by
  classical
  let S := T.filter (fun z => ¬ (∏ i, z.1 i).Coprime (∏ i, z.2 i))
  have hs : S = T.filter (fun z => ∃ i, z.1 i = z.2 i) := by
    ext z
    simp only [S, mem_filter]
    refine and_congr_right (fun hz => ?_)
    obtain ⟨h1,h2⟩ := mem_product.mp (hT hz)
    exact not_coprime_prod_iff_common_slot s hp hd h1 h2
  have hrow (a : ι → ℕ) (ha : a ∈ piFinset s) :
      (((∏ i, a i) : ℕ) : R) * listWeight w a = ∏ i, c i := by
    rw [Nat.cast_prod, listWeight, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => hC i _ (mem_piFinset.mp ha i))
  calc
    _ ≤ B^2 * ∑ z ∈ S, listWeight w z.1 * listWeight w z.2 :=
      boxed_count_le_mass S (fun a => (((∏ i, a i) : ℕ) : R))
        (listWeight w) (∏ i, c i) B
        (fun z hz => ⟨Nat.cast_nonneg _, (hB z (mem_filter.mp hz).1).1,
          Nat.cast_nonneg _, (hB z (mem_filter.mp hz).1).2⟩)
        (fun z _ => ⟨prod_nonneg (fun i _ => hw i _), prod_nonneg (fun i _ => hw i _)⟩)
        (fun z hz => have H := mem_product.mp (hT (mem_filter.mp hz).1)
          ⟨hrow _ H.1, hrow _ H.2⟩)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by rw [pow_two]; exact mul_nonneg hB0 hB0)
      rw [hs]
      exact (collision_mass_le s w hw hn T hT).trans
        (sum_sq_weights_le_card_mul_max s w M hw hn hM)

end PrimeBands


end SmoothPred.D1
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.D1





theorem noncoprime_box_fiber_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset ℕ) (μ : ι → ℕ → ℝ) (c : ι → ℝ)
    (hp : ∀ i p, p ∈ s i → p.Prime)
    (hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j)
    (hμ : ∀ i p, 0 ≤ μ i p) (hn : ∀ i, ∑ p ∈ s i, μ i p = 1)
    (hc : ∀ i p, p ∈ s i → (p : ℝ) * μ i p = c i)
    {M : ℝ} (hM : ∀ i p, p ∈ s i → μ i p ≤ M)
    (T : Finset ((ι → ℕ) × (ι → ℕ))) (hT : T ⊆ Fintype.piFinset s ×ˢ Fintype.piFinset s)
    {B H D N : ℕ} (hB : ∀ z ∈ T, (∏ i, z.1 i) ≤ B ∧ (∏ i, z.2 i) ≤ B)
    (hN : B*H+1 ≤ N) (hND : N^3 ≤ D^4) (hDH : D ≤ H)
    (S₁ S₂ : Finset (ℕ × ℕ))
    (f g : (ι → ℕ) → ℕ → (ℕ × ℕ) → ℝ) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ a h uv, 0 ≤ f a h uv ∧ f a h uv ≤ C₁)
    (hg : ∀ a h uv, 0 ≤ g a h uv ∧ g a h uv ≤ C₂) :
    (∑ z ∈ T.filter (fun z => ¬ (∏ i, z.1 i).Coprime (∏ i, z.2 i)),
      ∑ h ∈ Icc 1 H,
        (∑ uv ∈ S₁.filter (fun uv => uv.1*uv.2 = (∏ i, z.1 i)*h+1), f z.1 h uv) *
        (∑ uv ∈ S₂.filter (fun uv => uv.1*uv.2 = (∏ i, z.2 i)*h+1), g z.2 h uv)) *
      (∏ i, c i)^2 ≤
    ((C₁*C₂) * (8 * (H : ℝ) * (∑ d ∈ Icc 1 D, 1 / (d : ℝ))^3)) *
      ((B : ℝ)^2 * ((Fintype.card ι : ℝ) * M)) := by
  classical
  let K : ℝ := (C₁*C₂) * (8 * (H : ℝ) * (∑ d ∈ Icc 1 D, 1 / (d : ℝ))^3)
  have hK : 0 ≤ K := by
    unfold K
    exact mul_nonneg (mul_nonneg hC₁ hC₂)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg H))
        (pow_nonneg (sum_nonneg (fun _ _ => Nat.one_div_cast_nonneg _)) 3))
  let bad := T.filter (fun z => ¬ (∏ i, z.1 i).Coprime (∏ i, z.2 i))
  have hcD : (bad.card : ℝ) * (∏ i, c i)^2 ≤
      (B : ℝ)^2 * ((Fintype.card ι : ℝ) * M) :=
    boxed_noncoprime_count_le s μ c hp hd hμ hn hc M B (Nat.cast_nonneg _) hM T hT
      (fun z hz => ⟨by exact_mod_cast (hB z hz).1, by exact_mod_cast (hB z hz).2⟩)
  have hb (z : (ι → ℕ) × (ι → ℕ)) (hz : z ∈ bad) :
      (∑ h ∈ Icc 1 H,
        (∑ uv ∈ S₁.filter (fun uv => uv.1*uv.2 = (∏ i, z.1 i)*h+1), f z.1 h uv) *
        (∑ uv ∈ S₂.filter (fun uv => uv.1*uv.2 = (∏ i, z.2 i)*h+1), g z.2 h uv)) ≤ K := by
    obtain ⟨h1,h2⟩ := hB z (mem_filter.mp hz).1
    exact progression_weighted_factor_fibers
      ((Nat.succ_le_succ (Nat.mul_le_mul_right H h1)).trans hN)
      ((Nat.succ_le_succ (Nat.mul_le_mul_right H h2)).trans hN)
      hND hDH S₁ S₂ (f z.1) (g z.2) hC₁ hC₂ (hf z.1) (hg z.2)
  calc
    _ ≤ (∑ _z ∈ bad, K) * (∏ i, c i)^2 :=
      mul_le_mul_of_nonneg_right (sum_le_sum hb) (sq_nonneg _)
    _ = K * ((bad.card : ℝ) * (∏ i, c i)^2) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcD hK

end SmoothPred.D1
end


section
namespace SmoothPred
namespace D1



theorem exists_shared_quotient_iff {a b u v : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) (hu : 1 < u) (hv : 1 < v) :
    (∃ h : ℕ, 0 < h ∧ u = a*h+1 ∧ v = b*h+1) ↔
      b*(u-1) = a*(v-1) := by
  constructor
  · rintro ⟨h,_,rfl,rfl⟩
    simp only [Nat.add_sub_cancel]
    ring
  · intro he
    have hadvd : a ∣ u-1 :=
      hab.dvd_of_dvd_mul_left (he ▸ dvd_mul_right a (v-1))
    obtain ⟨h, hh⟩ := hadvd
    have hpos : 0 < h := by
      by_contra! h0
      have hh0 : h = 0 := by omega
      rw [hh0, mul_zero] at hh
      omega
    have hV : v-1 = b*h := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        _ = b*(u-1) := he.symm
        _ = _ := by rw [hh]; ring
    exact ⟨h,hpos,by omega,by omega⟩


theorem lifted_determinant {D a b m n r s h : ℕ}
    (hm : m*n = a*h+1) (hr : r*s = b*h+1) :
    ((D*b*m : ℕ) : ℤ)*(n : ℤ) - ((D*a*r : ℕ) : ℤ)*(s : ℤ) =
      (D : ℤ)*((b : ℤ) - (a : ℤ)) := by
  have hm' : (m : ℤ)*(n : ℤ) = (a : ℤ)*(h : ℤ)+1 := by exact_mod_cast hm
  have hr' : (r : ℤ)*(s : ℤ) = (b : ℤ)*(h : ℤ)+1 := by exact_mod_cast hr
  push_cast
  calc
    _ = (D : ℤ)*((b : ℤ)*((m : ℤ)*(n : ℤ))-(a : ℤ)*((r : ℤ)*(s : ℤ))) := by ring
    _ = _ := by rw [hm',hr']; ring

private theorem first_lift_primitive {D a b m n r s h : ℕ}
    (hab : a ≠ b) (hm : m*n = a*h+1) (hr : r*s = b*h+1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → a < p ∧ b < p ∧ ¬ p ∣ D*b) :
    (D*b*m).Coprime s := by
  change (D*b*m).gcd s = 1
  by_contra hg
  obtain ⟨p,hpp,hp⟩ := Nat.exists_prime_and_dvd hg
  have hpm := hp.trans (Nat.gcd_dvd_left (D*b*m) s)
  have hps := hp.trans (Nat.gcd_dvd_right (D*b*m) s)
  obtain ⟨ha,hb,hnd⟩ := hs p hpp hps
  have hnm : D*b*m*n ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpm n)
  have hns : D*a*r*s ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hps _)
  have he : D*a*r*s + D*b = D*b*m*n + D*a := by
    calc
      _ = (D*a)*(r*s)+D*b := by ring
      _ = (D*b)*(m*n)+D*a := by rw [hm,hr]; ring
      _ = _ := by ring
  have hmod : D*b ≡ D*a [MOD p] := by
    calc
      D*b ≡ D*a*r*s+D*b [MOD p] := by simpa using (hns.add (Nat.ModEq.refl (D*b))).symm
      _ ≡ D*b*m*n+D*a [MOD p] := by rw [he]
      _ ≡ D*a [MOD p] := by simpa using hnm.add (Nat.ModEq.refl (D*a))
  have hgD : p.gcd D = 1 :=
    (hpp.coprime_iff_not_dvd.mpr (fun hd => hnd (dvd_mul_of_dvd_left hd b))).gcd_eq_one
  exact hab ((Nat.ModEq.cancel_left_of_coprime hgD hmod).eq_of_lt_of_lt hb ha).symm




theorem lifted_endpoints_primitive {D a b m n r s h : ℕ}
    (hab : a ≠ b) (hm : m*n = a*h+1) (hr : r*s = b*h+1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → a < p ∧ b < p ∧ ¬ p ∣ D*b)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → a < p ∧ b < p ∧ ¬ p ∣ D*a) :
    (D*b*m).Coprime s ∧ (D*a*r).Coprime n := by
  refine ⟨first_lift_primitive hab hm hr hs, first_lift_primitive hab.symm hr hm ?_⟩
  intro p hp hdiv
  obtain ⟨ha,hb,hd⟩ := hn p hp hdiv
  exact ⟨hb,ha,hd⟩

end D1
end SmoothPred
end

end
