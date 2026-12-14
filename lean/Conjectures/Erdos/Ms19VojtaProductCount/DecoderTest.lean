import Conjectures.Erdos.Ms19VojtaProductCount.CertifiedProbes
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part079StackBoundApply
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part020Restrictions
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Transport Costs

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Transport Filter
open Real (log exp)
open Fintype (card)

section
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type} [CommRing k]
  {n : ℕ} {L R D B V M : Type}
  [Fintype R] [DecidableEq D] [Fintype V]

def CanDecode (β : ℝ) (S : L → Bool → Matrix R D k) (target : L)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ mask : Fin n → M,
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        dec * (piKronecker P ⊗ₖ (S i false - S i true)) = 0 ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i false)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end

structure Stage (P : ProbeParameters) (T : ℕ) extends Probes P T where

  D : Type

  Minus : Type

  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : EvenFibers minus
  even_plus : EvenFibers plus
  size_minus : log (card Minus) ≤ P.σ.B
  size_plus : log (card Plus) ≤ P.σ.cmask * P.σ.B

  R : Fin P.σ.N → Fin P.σ.n → Matrix D D ℤ
  det_ne (j) : (R P.star j).det ≠ 0
  small_R (j y x) : |(R P.star j y x : ℝ)| ≤ exp (P.σ.zeta * (T * P.H) / 4 / P.σ.n)
  tiny_R (i) (hi : i ≠ P.star) (j y x) :
    |(R i j y x : ℝ)| ≤ exp (exp (-160 * P.X) * (T * P.H) / P.σ.n)
  sim_R (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (R i j) =
      red (P.prime i ^ P.prec T) (R P.star j)

namespace Stage

instance projectTransportCostsfinD : (fun {α : Sort _} (_ : α) => α) @finD := @finD
instance projectTransportCostsdecD : (fun {α : Sort _} (_ : α) => α) @decD := @decD
instance projectTransportCostsinhD : (fun {α : Sort _} (_ : α) => α) @inhD := @inhD
instance projectTransportCostsfinMinus : (fun {α : Sort _} (_ : α) => α) @finMinus := @finMinus
instance projectTransportCostsdecMinus : (fun {α : Sort _} (_ : α) => α) @decMinus := @decMinus
instance projectTransportCostsinhMinus : (fun {α : Sort _} (_ : α) => α) @inhMinus := @inhMinus
instance projectTransportCostsfinPlus : (fun {α : Sort _} (_ : α) => α) @finPlus := @finPlus
instance projectTransportCostsdecPlus : (fun {α : Sort _} (_ : α) => α) @decPlus := @decPlus
instance projectTransportCostsinhPlus : (fun {α : Sort _} (_ : α) => α) @inhPlus := @inhPlus

variable {P : ProbeParameters} {T : ℕ}

structure Residue (d : Stage P T) (p : ℕ) [Fact p.Prime] where

  V : Type

  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ P.σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin P.σ.N → Fin P.σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B (fun i j =>
    discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus) (red p (d.R i j)))
  decode : CanDecode P.σ.beta (fun i a => red p (d.probe i a)) P.star π Fplus

instance projectTransportCostsResidue_finV : (fun {α : Sort _} (_ : α) => α) @Residue.finV := @Residue.finV
instance projectTransportCostsResidue_finB : (fun {α : Sort _} (_ : α) => α) @Residue.finB := @Residue.finB
instance projectTransportCostsResidue_decV : (fun {α : Sort _} (_ : α) => α) @Residue.decV := @Residue.decV
instance projectTransportCostsResidue_decB : (fun {α : Sort _} (_ : α) => α) @Residue.decB := @Residue.decB
instance projectTransportCostsResidue_inhV : (fun {α : Sort _} (_ : α) => α) @Residue.inhV := @Residue.inhV
instance projectTransportCostsResidue_inhB : (fun {α : Sort _} (_ : α) => α) @Residue.inhB := @Residue.inhB

def Decodable (d : Stage P T) : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

end Stage

def EventuallyUndecodable : Prop :=
  ∀ (P : ProbeParameters) (u v : ℕ), ∀ᶠ T : ℕ in atTop, ∀ d : Stage P T,
    card d.Row ≤ T ^ u → card d.Col ≤ T ^ u → card d.D ≤ T ^ v →
      ¬ d.Decodable

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

end
end
end

-- Helper And Target Stacks

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

abbrev MinusN := Fin P.σ.n → d.Minus
abbrev PlusN := Fin P.σ.n → d.Plus
abbrev DN := Fin P.σ.n → d.D

abbrev MLeg := Fin P.σ.N × Unit × d.DN × d.Col

abbrev Index := StackBound.Shape d.MinusN d.DN d.MLeg d.PlusN d.Row

def layout : Layout Plane d.Index :=
  StackBound.layout P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T ..

def referencePrice : ℝ :=
  StackBound.benchmark P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T
    d.MinusN d.DN d.PlusN d.Row

lemma layout_supp : d.layout.supp ⊆ P.σ.scene.sites := by
  unfold layout StackBound.layout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

abbrev Blocks := Fin P.σ.N → Matrix d.Row d.Col ℤ

def coeff (i : Fin P.σ.N) (y x : d.DN) : ℤ :=
  ∏ j, d.R i j (y j) (x j)

def stack (z : d.Blocks) : d.Index → ℤ :=
  fun ((a, x, (i, _, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0

lemma stack_apply (z : d.Blocks) (a x i u y c b r) :
    d.stack z ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0 := rfl

lemma cast_stack_apply {k : Type} [CommRing k]
    (z : d.Blocks) (a x i u y c b r) :
    (Int.castRingHom k ∘ d.stack z) ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : k)) * (z i r c : k)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, Int.coe_castRingHom,
    apply_ite Int.cast, coeff, Int.cast_mul, Int.cast_prod, Int.cast_zero]

def diff : d.Blocks :=
  fun i => d.probe i false - d.probe i true

def helpers : d.Blocks :=
  fun i => if i = P.star then 0 else d.diff i

def spike (z : Matrix d.Row d.Col ℤ) : d.Blocks :=
  fun i => if i = P.star then z else 0

def U : d.Index → ℤ :=
  d.stack d.helpers

def B : d.Index → ℤ :=
  d.stack (d.spike (d.diff P.star))

def C : d.Index → ℤ :=
  d.stack (d.spike (d.probe P.star false))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

end
end
end

-- Stack Bounds

section

section

noncomputable section

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.Cost.StackBound

private lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

set_option maxRecDepth 5000 in
private lemma loss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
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
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

variable {K : Type} [Field K]
private lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

private lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost StackBound OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

private lemma copied_stack (z : d.Blocks) :
    Copied ((Int.castRingHom K) ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, u, y, c⟩ b r
  rw [cast_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

theorem U_upper (H : ColdPrice K) :
    H.val d.layout ((Int.castRingHom K) ∘ d.U) ≤ ↑d.referencePrice :=
  (stackBound H.toPrice P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack d.helpers)).1

variable [CharZero K]

private lemma probe_inv (hd : d.Decodable) :
    HasLeftInv ((d.probe P.star false).map (Int.castRingHom K)) := by
  obtain ⟨_, hf⟩ := hd
  obtain ⟨p, hp, r, -⟩ := hf.exists

  obtain ⟨m⟩ := (inferInstance : Nonempty d.PlusN)
  obtain ⟨D, hD⟩ := r.decode m
  have hsmall : ((∅ : Finset (Fin P.σ.n)).card : ℝ) ≤ P.σ.beta * P.σ.n := by
    simpa using mul_nonneg P.σ.beta_pos.le (Nat.cast_nonneg P.σ.n)
  have h := (hD P.star (fun j => r.Fplus P.star j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  obtain ⟨_, hinv⟩ := leftInverse_of_kronecker h

  exact drop_dec (leftInverse_detect
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Int.cast_injective hinv)

private lemma target_block (hd : d.Decodable) :
    Block ((Int.castRingHom K) ∘ d.C)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (piKronecker (fun j => (d.R P.star j).map (Int.castRingHom K)))
      ((d.probe P.star false).map (Int.castRingHom K))
      (fun y c => (P.star, (), y, c)) where
  entry _ _ _ _ _ _ := by
    rw [C, cast_stack_apply, spike, ite_eq_left rfl]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := by
    refine drop_dec (IsUnit.exists_left_inv (isUnit_piKronecker fun j => ?_))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (((Int.castRingHom K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (d.det_ne j)
  full_probe := d.probe_inv hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in

theorem C_lower (H : ColdPrice K) (hd : d.Decodable) :
    ↑(d.referencePrice - 3 * P.σ.n * P.σ.S ^ 120 : ℝ) ≤ H.val d.layout ((Int.castRingHom K) ∘ d.C) := by
  refine le_trans ?_ ((stackBound H.toPrice
    P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack (d.spike (d.probe P.star false)))).2
      (mirror P.σ.scene) (d.target_block hd))
  refine WithBot.coe_le_coe.mpr (sub_le_sub_left ?_ _)
  apply loss P.σ.hS P.σ.S_gt_one.le P.σ.scene rfl
  · positivity
  · exact log_card (by rw [← Scale.B_eq]; exact d.size_minus)
  · apply log_card
    have h := d.size_plus
    rw [Scale.cmask, Scale.B_eq] at h
    exact h
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

end

-- Stack Remainder Bound

section

noncomputable section

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

variable (σ : Scale)

private def thresh := σ.beta * σ.n / 2

private def labelCost := 1001 * σ.n * σ.B

private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  rw [Scale.B_eq]; unfold thresh Scale.beta Scale.lam
  field_simp

private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa; simp only [Scale.B_eq]
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]

private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]

private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.cmask; simp only [Scale.B_eq]
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]

private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]

end OAI.NumberTheory.ABC.Cost

end
end

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log exp)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev errorStack :=
  tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (hcut (errorStack r)).rank ≤
      exp (adjust P.σ + (log (card d.DN) + log (card (Fin P.σ.n → r.B)))) := by
  have hlabels : card (Fin P.σ.N) * exp (thresh P.σ * (-P.σ.kappa * P.σ.B)) ≤
      exp (thresh P.σ * (-P.σ.lam * P.σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin P.σ.N) : ℝ) ≤ exp (labelCost P.σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels P.σ)
  have hlam : -P.σ.lam * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.lam_pos.le) P.σ.B_pos.le
  have hkappa : -P.σ.kappa * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.kappa_pos.le) P.σ.B_pos.le
  have hthresh : 2 * thresh P.σ ≤ P.σ.beta * P.σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail P.σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [errorStack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (vcut (errorStack r)).rank ≤ exp (vertical P.σ) := by
  unfold errorStack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

theorem aspect_multi :
    log (card (Fin P.σ.n → r.V)) ≤ P.σ.n * P.σ.S ^ 5 + log (card (Fin P.σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

theorem tail_bound (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom P.σ.scene.A _).prod
        ((Layout.atom P.σ.scene.L _).prod
          ((Layout.atom P.σ.scene.M _).prod (.atom P.σ.scene.T _))))
      (tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist P.σ.scene.L P.σ.scene.M * log (card d.DN) +
        dist P.σ.scene.A P.σ.scene.T * log (card (Fin P.σ.n → r.B)) - P.σ.n * P.σ.S ^ 180) := by
  have ht : 0 ≤ P.σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg P.σ.S_pos.le _)
  have hN : P.σ.N ≤ exp (labelCost P.σ) := Real.le_exp_of_log_le P.σ.log_N_le
  exact (R.cheap_rectangle P.σ.scene ht mid hw hn
    (horizontal_rank r hN) (vertical_rank r hN)).mono
    (budget P.σ _ (aspect_multi r))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

end
end

-- Decoder Test

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost Restore OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Transport (red)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

open scoped Kronecker in
private lemma restore (e : d.PlusN) :
    ∃ D : Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p),
      (∀ i, Robust P.σ.beta D r.π (fun t => r.Fplus i t (e t)) (red p (d.diff i)) 0) ∧
      Robust P.σ.beta D r.π (fun t => r.Fplus P.star t (e t))
        (red p (d.probe P.star false)) (red p (d.probe P.star false)) := by
  obtain ⟨dec, hd⟩ := r.decode e
  refine ⟨(1 ⊗ₖ red p (d.probe P.star false)) * dec, ?_, ?_⟩
  · intro i g J hJ hg
    have : red p (d.diff i) = red p (d.probe i false) - red p (d.probe i true) :=
      Matrix.map_sub (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p))).map_sub _ _
    rw [this, Matrix.mul_assoc, (hd i g J hJ hg).1, Matrix.mul_zero, Matrix.kronecker_zero]
  · intro g J hJ hg
    rw [Matrix.mul_assoc, (hd P.star g J hJ hg).2 rfl, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

private lemma isStack (p : ℕ) [Fact p.Prime] (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => red p (d.R i t))
      (fun i _ => red p (z i)) (Int.castRingHom (ZMod p) ∘ d.stack z) := by
  intro a x i j y k e h
  rw [cast_stack_apply]
  split_ifs <;> rfl

private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n)
    {S Q : Fin P.σ.N → Unit → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.Index → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => red p (d.R i t)) S U)
    (hU' : IsStack d.minus d.plus (fun i t => red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust P.σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (S i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin P.σ.n → r.B) (ZMod p)))
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  have hβ : 0 ≤ P.σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := r.tail_bound R mid hw hn
  have ht1 := R.tmul' ht (R.wire P.σ.scene.A P.σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire P.σ.scene.M P.σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire P.σ.scene.M P.σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, referencePrice, StackBound.benchmark, StackBound.fee]
  exact le_of_eq (by abel)

theorem test (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    HasTest R P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B) (Fin P.σ.n → r.V) d.layout
      ((Int.castRingHom (ZMod p)) ∘ d.U) ((Int.castRingHom (ZMod p)) ∘ d.C)
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  choose D hD using restore r
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩

  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]

  · have z : tmul (0 : d.Index → ZMod p) (wire (Fin P.σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error r R mid hw hn (isStack p d.helpers)
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold helpers
    split
    · rw [red, Matrix.map_zero (h := ((Int.castRingHom (ZMod p))).map_zero)]
      exact Robust.zero _ _
    · exact (hD e).1 i

  · have hc := isStack p (d.spike (d.probe P.star false))
    refine cheap_error r R mid hw hn hc hc D ?_
    intro e i j
    unfold spike
    split
    · next h => rw [h]; exact (hD e).2
    · rw [red, Matrix.map_zero (h := ((Int.castRingHom (ZMod p))).map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

end
