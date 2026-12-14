import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P019
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P021
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P007
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P022
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Galois
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Adelic
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Mobile.Costs
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x

lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)

lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)

def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)

lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)

structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen

lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩

namespace Machine

structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)

lemma Small.mono (h : m.Small a b) {d} (ha : a ≤ c) (hb : b ≤ d) : m.Small c d :=
  ⟨fun _ => (h.eta _).mono ha, h.ctl.mono ha, fun _ _ => (h.move _ _).mono hb⟩

def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)

lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)

lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)

end Machine

lemma shift_sub {x y : e.B → K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : VecSmall a x) (hxy : VecSmall (-b) (y - x)) :
    MatSmall (e.deg * (a+3) - b) (shiftMat x - shiftMat y) := by
  have hy : VecSmall (a+1) y := by
    simpa [max_eq_right (show -b ≤ a by linarith)] using hxy.add hx
  have hB := Real.one_le_exp (show 0 ≤ a+2 by linarith)
  have aux {z : e.B → K} (hz : VecSmall (a+1) z) (i : e.JointIdx) :
      (∑ j, ‖(1 : Matrix e.JointIdx e.JointIdx K) i j‖) +
        ‖Sum.elim z (0 : e.Memory → K) i‖ ≤ exp (a+2) := by
    apply le_trans (add_le_add le_rfl (small_elim hz .zero i))
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg (a+1))
    rw [← Real.exp_add, add_assoc] at h
    norm_num at h
    linarith [Real.one_le_exp (show 0 ≤ a+1 by linarith)]

  intro i j
  rw [Matrix.sub_apply, norm_sub_rev, shiftMat, shiftMat]
  refine le_trans (norm_affMat_sub_le_of_sum hB (Real.exp_nonneg (-b)) (aux hy)
    (aux (hx.mono (by linarith))) ?_ i j) ?_
  · rintro (k|k)
    · simpa using hxy k
    · simpa using Real.exp_nonneg (-b)
  · rw [show (e.deg:ℝ) * (a+3) - b = (e.deg + e.deg * (a+2)) + -b by ring,
      Real.exp_add _ (-b), Real.exp_add (e.deg:ℝ), Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp (e.deg:ℝ)]
    · omega

namespace Machine

def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)

variable {r p r' p' : ℝ}

lemma Approx.symm (h : Approx r p m m') : Approx r p m' m :=
  fun i => (h i).symm

lemma Approx.mono (h : Approx r p m m') (hr : r ≤ r') (hp : p' ≤ p) :
    Approx r' p' m m' :=
  fun i => (h i).mono hr (neg_le_neg hp)

lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)

end Machine

def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

lemma approx
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hx : ∀ s, VecSmall a (m.η s)) (he : ∀ s, VecSmall (-b) (m'.η s - m.η s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcst : p + e.deg * (a+3) ≤ b) :
    Approx e.dust p m m' := by
  refine approx_of_shift hl hh hr hc hm fun s v =>
    (shift_sub ha hb ((hx s).signed v) ?_).mono (by linarith)
  have h : signed v (-m.η s) = - signed v (m.η s) := by cases v <;> rfl
  simpa [sub_eq_add_neg, signed_add, h] using (he s).signed v

end Machine

lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- Mobile.Trail
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits

def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)

lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity

lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith

lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl

lemma near_undress {A B : e.FullMat K} {g h : e.Gauge K}
    (hn : Near r (-p) (twist g h A) B) (hg : g.Tame a) (hh : h.Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : Near r (-p') A (twist g⁻¹ h⁻¹ B) := by
  rw [← twist_cancel g h A]
  refine ((hn.mul_left (hg.inv.small ha)).mul_right (hh.inv.inv.small ha)).mono le_rfl ?_
  unfold dye bits volume at hp
  linarith

variable [CharZero K]

def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod

lemma Down.trail_after (h : Down G t R m'.full) (hn : Machine.Approx r p m m') :
    Trail G t R r p m :=
  ⟨m'.op, hn, h⟩

namespace Trail

lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩

lemma close (h : Trail G t R r p m) (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : r' + e.recipe.length*r ≤ R) (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    CloseDown G t r' p' m.full := by
  obtain ⟨ops,hn,hd⟩ := h
  exact hd.near (near_full hm ha hn hpr hp).symm hr

lemma approx (h : Trail G t R r p m') {d q} (hn : Machine.Approx d q m m')
    (hr : d + r ≤ r') (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    Trail G t R r' p' m := by
  obtain ⟨ops,h',hd⟩ := h
  refine ⟨ops, fun i => ((hn i).trans (h' i)).mono hr ?_, hd⟩
  rw [← max_add_add_right]; apply max_le <;> linarith

lemma wear (h : Trail G t R r p m') {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r + d ≤ r') (hp : p' + e.dye a ≤ p) :
    Trail G t R r' p' m := by
  obtain ⟨ops,hn,hd⟩ := h
  refine ⟨worn g⁻¹ ops, fun i => ?_, ?_⟩
  · have he' := (he i).neg
    rw [neg_sub] at he'
    exact near_undress (((hn i).symm.trans_lowRank he').symm.mono hr le_rfl) (hg _) (hg _) ha hp
  · rw [← walk_recipe.twist_prod]
    exact hd.wear _ _

lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp

end Trail

lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)

lemma CloseDown.rank {A B : e.FullMat K} (h : CloseDown G t r p A)
    {d} (he : LowRank d (A - B)) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨_, hc.add_rank he.neg hr, by rwa [show B - (C + -(A-B)) = A-C by abel]⟩

lemma CloseDown.push (h : CloseDown G t r p m.full) {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r' + e.recipe.length*d ≤ r) (hp : p' + e.dye a ≤ p) :
    CloseDown G t r' p' m'.full := by
  refine (h.wear (hg false) (hg false) ha hp).rank ?_ hr
  rw [twist_full]
  exact LowRank.list_prod_sub (fun i _ => he i)

lemma CloseDown.mix {A B : e.FullMat ℂ} (h : CloseDown G t r p A)
    {L R} (hl : MatSmall a L) (hr : MatSmall a R)
    (he : LowRows (mixer L * A * mixer R) B)
    (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' B := by
  refine (h.sides ?_ ?_ (mixer_bound hl) (mixer_bound hr) hp).transfer he.formatted
  · exact slides_sector _
  · exact slides_sector _

lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z

variable {w : e.WorldData} {u : w.Param → ℂ}

lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩

lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)

lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _

structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points

namespace Tray

variable (v : e.Tray)

def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩

def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)

def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move

def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move

lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩

lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf

lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩

def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩

lemma localized_nudge (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr

def clean (P M : GL e.B ℂ) (X : e.Points) : e.Tray :=
  ⟨0, fun i => (P * M⁻¹) • X i⟩

lemma clean_slices (P M : GL e.B ℂ) (f : Net w R) (ctl) :
    Slices 2 (fun X => ((clean P M X).localized f ctl).full) :=
  Machine.slices (m := (clean P M 0).localized f ctl) (f := f) (P * M⁻¹).val ((clean P M 0).localized_local f ctl).step

def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i

lemma Realizes.mono {v : e.Tray} {P M X} (h : v.Realizes P M X a) {b} (ha : a ≤ b) :
    v.Realizes P M X b :=
  let ⟨x,h1,h2,h3⟩ := h
  ⟨x,h1,fun i => (h2 i).mono ha,h3⟩

lemma clean_realizes (P M : GL e.B ℂ) (X : e.Points) (a) :
    (clean P M X).Realizes P M.val X a := by
  refine ⟨fun _ => 0, fun i => reduce_zero _, fun i => ?_, fun i => ?_⟩
  · rw [frac_zero]; exact VecSmall.zero
  · simp [clean, ← gsmul, sumPoint_def, frac_zero, mul_smul]

lemma Realizes.clean {v : e.Tray} {P M : GL e.B ℂ} {X} (h : v.Realizes P M.val X a) :
    ∃ d, (∀ i, VecSmall a (frac e.n (d i))) ∧ v.nudge P d = Tray.clean P M X := by
  obtain ⟨x,hx,hb,he⟩ := h
  refine ⟨fun i => -x i, fun i => by rw [frac_neg]; exact (hb i).neg, ?_⟩
  unfold nudge Tray.clean
  congr 1
  · funext i
    rw [reduce_neg, hx, add_neg_cancel]
    rfl
  · funext i
    rw [frac_neg, ← he]
    simp [← gsmul, sumPoint_def, mul_smul, smul_add]

lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- Arith.Adelic.Often
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory

open scoped Often

namespace Emb

lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩

lemma exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))

lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)

variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)

private theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩

def descend : qbar →+* closureAt p := (exists_desc p κ).choose

def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩

@[simp] lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl

lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec

lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)

lemma galois_onto (σ : qbar →+* closureAt p) :
    ∃ g, galois p κ g = ⟨p, σ⟩ := by
  obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
  exact ⟨g, rfl⟩

lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]

lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)

lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => ite_eq_right h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl

end Emb

lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)

end OAI.NumberTheory.Transcendence.Arith
end
end
