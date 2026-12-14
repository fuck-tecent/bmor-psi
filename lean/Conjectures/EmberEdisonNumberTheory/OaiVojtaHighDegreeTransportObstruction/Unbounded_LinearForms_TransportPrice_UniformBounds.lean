import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_StackTensor
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportDecodability.Unbounded_LinearForms_TransportPrice_Decodability
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part079StackBoundApply
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part030Tensor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC

private lemma transportMirror (s : OAI.NumberTheory.ABC.Cost.Scene) :
    OAI.NumberTheory.ABC.Cost.StackBound.Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

private lemma transportBalancedPi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : OAI.NumberTheory.ABC.Cost.StackBound.Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

private lemma transportDropDec {K : Type} [Field K] {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    OAI.NumberTheory.ABC.Cost.StackBound.HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

set_option maxRecDepth 5000 in
private lemma transportLoss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : OAI.NumberTheory.ABC.Cost.Scene) (hs : s = OAI.NumberTheory.ABC.Cost.Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (OAI.NumberTheory.ABC.Cost.StackBound.fee s.A s.L s.M s.T α D δ - OAI.NumberTheory.ABC.Cost.StackBound.fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * S ^ 120 := by
  have ht : s.t = 1 / S ^ 40 := hs ▸ rfl
  have hg : s.g = S ^ 20 := hs ▸ rfl
  have hscale : s.t ^ 2 * (n * S ^ 200) = n * S ^ 120 := by rw [ht]; field_simp
  have hpos : 0 ≤ n * S ^ 200 := mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (S ^ 20 * S ^ 200)) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * S ^ 200) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ S ^ 120 / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ S ^ 20 + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ S ^ 21 / 2 := by
        linarith only [one_le_pow₀ (n := 20) hS1,
          mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
            (show 0 ≤ S ^ 20 by positivity)]
      _ ≤ S ^ 120 / 2 := by gcongr; norm_num
  rw [OAI.NumberTheory.ABC.Cost.StackBound.fee, OAI.NumberTheory.ABC.Cost.StackBound.fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma transportLogCard {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

set_option maxRecDepth 5000 in
private lemma transportBenchEq (d : OAI.NumberTheory.ABC.Cost.Data K σ) :
    OAI.NumberTheory.ABC.Cost.StackBound.benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [OAI.NumberTheory.ABC.Cost.StackBound.benchmark, OAI.NumberTheory.ABC.Cost.StackBound.fee, OAI.NumberTheory.ABC.Cost.Data.P, Nat.card_eq_fintype_card]

set_option maxRecDepth 5000 in
private lemma transportFeeLoss (d : OAI.NumberTheory.ABC.Cost.Data K σ) :
    let g A L M T := OAI.NumberTheory.ABC.Cost.StackBound.fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * σ.S ^ 120 := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  refine transportLoss σ.hS hS1 σ.scene rfl d.MinusN d.DN d.PlusN
    (l := Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col)) (n := σ.n)
    (by positivity) ?_ ?_ ?_
  · simpa only [Scale.B_eq] using transportLogCard d.size_minus
  · simpa only [Scale.B_eq, Scale.cmask] using transportLogCard d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

 
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)

private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)

private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    OAI.NumberTheory.ABC.Cost.StackBound.Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := transportBalancedPi d.even_minus
  bal_out := transportBalancedPi d.even_plus
  card_eq := rfl
  full_transport := transportDropDec (transport_inv d i)
  full_probe := transportDropDec hp

private lemma copied (d : Data K σ) (z : d.Blocks) :
    OAI.NumberTheory.ABC.Cost.StackBound.Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  unfold OAI.NumberTheory.ABC.Cost.StackBound.Copied
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  have stack_bounds : OAI.NumberTheory.ABC.Cost.StackBound.Spec := @OAI.NumberTheory.ABC.Cost.StackBound.stackBound
  unfold OAI.NumberTheory.ABC.Cost.StackBound.Spec at stack_bounds
  obtain ⟨up, lo⟩ := stack_bounds (α := d.MinusN) (D := d.DN) (V := d.MLeg)
    (δ := d.PlusN) (R := d.Row) H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  have lower : (↑(OAI.NumberTheory.ABC.Cost.StackBound.benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row -
      2 * (OAI.NumberTheory.ABC.Cost.StackBound.fee σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN -
        OAI.NumberTheory.ABC.Cost.StackBound.fee σ.scene.A σ.scene.L0 σ.scene.M0 σ.scene.T d.MinusN d.DN d.PlusN +
        dist σ.scene.M σ.scene.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col)))) :
      WithBot ℝ) ≤ H.val d.layout (algebraMap (𝓞 K) K ∘ d.stack z) := by
    exact @lo d.DN d.Col inferInstance inferInstance inferInstance
      (fun y => d.plus ∘ y) (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) σ.scene.flip.L σ.scene.flip.M σ.scene.L0 σ.scene.M0
      (transportMirror σ.scene) (block d z i l hp)
  clear lo
  have value :
      OAI.NumberTheory.ABC.Cost.StackBound.benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    transportBenchEq d.skeleton
  rw [value] at up lower
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lower
    exact (WithBot.not_coe_le_bot _) lower
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lower
  exact ⟨hne, le_trans (sub_le_sub_left (transportFeeLoss d.skeleton) _) lower, up⟩

 

theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
