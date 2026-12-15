import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.B009
import Conjectures.Goldbach.BealFourBox.B010
import Conjectures.Goldbach.BealFourBox.G002
import Conjectures.Goldbach.BealFourBox.G003
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.T001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGauge2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGeometry
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.WindowProtocol.Quote
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith
variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))
private lemma scaledRigBid [Costs] {Y S B : Type} [Field B] [Finite Y] [Nonempty Y]
    {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
    (R : PowerPrice.Rig F Y ι) (a₀ : Arena F B) (p : PriceAt B)
    (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    R.bid (a₀.scale g) (p.scale hg) w =
        g⁻¹ * (R.scale g).bid a₀ p (g • w) := by
  unfold PowerPrice.Rig.bid
  rw [Trial.price_scale, PowerPrice.smul_extend, PowerPrice.Rig.trial_scale]
set_option maxHeartbeats 600000 in
lemma bid_scale [Costs] {g : ℝ} (hg : 0 < g) (b : L.I → ℝ) (T : ℝ) :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ (inv_pos.mpr hg)).bid (g*h) δ β live e L a b T := by
  unfold bid
  rw [← Asymptotic.mk_const_mul]
  apply congrArg (Asymptotic.mk L.u)
  funext i
  have hwt : g • PowerPrice.wt (P.score h T δ β) (g * L.b i) =
      PowerPrice.wt ((P.scale g g⁻¹ (inv_pos.mpr hg)).score (g*h) T δ β) (L.b i) := by
    funext s t
    have he := P.score_scale g g⁻¹ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp only [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne']
  have hr := P.rig_scale e g g⁻¹ (inv_pos.mpr hg) h T live (b i)
  refine (scaledRigBid (P.rig e h T live (b i)) a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (g * L.b i)) hg).trans ?_
  exact congrArg₂ (fun R W => g⁻¹ * PowerPrice.Rig.bid R a (L.lab i).toPriceAt W)
    hr.symm hwt
end
variable {e : K →+* F} {S : Gauss.GHZSystem e} (Z : Zoom S)
def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)
def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z
lemma frozen_eq (hs : S.Valid) (v : FinPlace K) :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena (fun i => Z.b i) :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v
lemma warm_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.warm h δ β live Z z =
      P.bid h δ β live e (Z.thermalLab hk z) S.arena (fun i => Z.b i) := rfl
lemma warm_le (hs : S.Valid) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    P.warm h δ β live Z z T ≤ P.frozen h δ β live Z T :=
  PowerPrice.warm_le _ _ _ hs hk z
lemma frozen_scale (hs : S.Valid) {g : ℝ} (hg : 0 < g) (T : ℝ) :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  have he : (P.scale g 1 one_pos).score (g*h) T (g • δ) (g • β) = g • P.score h T δ β := by
    funext s t
    change _ = g * P.score h T δ β s t
    simpa only [mul_one] using P.score_scale g 1 one_pos h T δ β s t
  simp only [frozen, rig_scale, he]
  exact PowerPrice.frozen_scale _ _ _ hs hg
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.Near
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Asymptotic
open Filter
variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}
def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε
lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h)
lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  rw [map_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans h
lemma Near.sub (h : Near x r (ε/2)) (h' : Near y s (ε/2)) :
    Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by rw [← map_add, add_halves]))
lemma Near.diff (h : Near (x-b) r (ε/2)) (h' : Near (y-b) s (ε/2)) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'
lemma Near.smul {g : ℝ} (hg : 0 < g) (h : Near x r (ε/g)) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U (ε/g) by rw [← const_mul, mul_div_cancel₀ _ hg.ne'],
    ← smul_neg]
  exact ⟨smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le⟩
def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε
namespace Tracks
variable {f g c : ℝ → Asymptotic U}
lemma diff (h : Tracks (fun t => f t - c t) r) (h' : Tracks (fun t => g t - c t) s) :
    Tracks (fun t => f t - g t) (r-s) := by
  intro ε hε
  exact ((h _ (half_pos hε)).and (h' _ (half_pos hε))).mono fun _ p => p.1.diff p.2
lemma smul {a : ℝ} (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) (a*r) :=
  fun _ hε => (h _ (div_pos hε ha)).mono fun _ => Near.smul ha
lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((h _ (half_pos hε)).and (h' _ (half_pos hε))).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp (ht.lower.trans ((hle t).trans ht'.upper))
lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) (h'.le h fun t => (he t).ge)
end Tracks
end OAI.NumberTheory.Beal.Asymptotic
end
end
end

-- OAI.NumberTheory.Beal.ScaledModel.Rate
section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real
theorem ScaledModel.rate {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    Degree.Rate L.u L.lab L.b := by
  have ht := L.tendsto_bt.mul_const (-log (v.abv v.resPrime.val))
  obtain ⟨C,hC⟩ := exists_gt (κ * (-log (v.abv v.resPrime.val)))
  have hp : 0 < v.abv v.resPrime.val :=
    v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)
  refine ⟨L.tendsto_b, C, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hC)] with i hi
  rw [← map_natCast L.emb, L.av_emb, log_rpow hp, ← mul_neg, ← mul_assoc]
  exact hi
end OAI.NumberTheory.Beal
end

-- OAI.NumberTheory.Beal.PowerPrice.Loss
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real
variable {S : Type} [Fintype S]
private lemma telescope {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    (P : (Ω → S → Y) → Asymptotic U) (f : Ω → S → Y) (g : S → Asymptotic U)
    (h : ∀ (s : S) (a b : Ω → S → Y), (∀ j, a j s = 0) → (∀ j, b j s = f j s) →
      (∀ j t, t ≠ s → b j t = a j t) → P a ≤ P b + g s) :
    P 0 - P f ≤ ∑ s, g s := by
  classical
  suffices ∀ T : Finset S, P 0 ≤ P (fun j => (T : Set S).indicator (f j)) + ∑ s ∈ T, g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | insert s T hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans (add_le_add (h _ _ _ ?_ ?_ ?_) le_rfl)
    · simp [hs]
    · simp
    · intro j t ht
      simp [Set.indicator, ht]
variable {A B : Type} [Field A] [Field B] {ι : S → Type} [∀ s, Fintype (ι s)]
namespace Rig
variable {X : Type} [Finite X] (R : Rig A X ι)
  (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B)
  (s : S) (a b : S → ℕ → ℝ)
private lemma absorb (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le
variable [DecidableEq S]
private def rest : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))
private lemma sep_rest : (R.rest p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _
private lemma restore (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    R.rest p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [rest, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]
end Rig
variable [PenaltyTheory]
private lemma loss [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Degree.Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (charges m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate α) := by
  classical
  rw [mul_sum, map_sum]
  refine telescope (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => charges m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => (R j).rest (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => charges m α (b j) ε s)
    (fun x => ε * G (m s * exp (-2*α)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨Rig.sep_rest ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       charges_zero .., charges_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (hgf j) (htop' j) (hg j), (R j).absorb]
    rfl
variable {K : Type} [Field K] [NumberField K]
variable {e : K →+* A} {P : Gauss.GHZSystem e} (Z : Zoom P)
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)
omit [PenaltyTheory] in
private lemma price_charge (v : FinPlace K) (h : P.Valid) (f : ℕ → S → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice (R (Z.b j)).trial
      (extend _ (wt Q (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (vars (X (Z.b j)) P.arena (wt Q (Z.b j))) (f (Z.b j)) := by
  simp_rw [← Rig.price_eq _ (P.generic_lab _) _ (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) (f n)))
theorem payable [CharZero A] [IsAlgClosed A] (v : FinPlace K) (h : P.Valid)
    (I : S → Sector) (ht : ∀ n, (R n).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (hQ : ∀ s i, a s < Q s i) :
    Payable Z R Q m := by
  intro α ε hε
  rw [show (fun j => (R (Z.b j)).drop P _ _) =
          (fun j => P.coldPrice _ (extend _ (wt Q (Z.b j)) 0) - P.coldPrice _ _)
        from rfl,
      mk_sub,
      price_charge Z R Q v h (fun _ => 0) (fun _ _ => rfl),
      price_charge Z R Q v h (fun n => charges m α n ε) (fun _ _ => charges_zero ..)]
  refine loss Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) I (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => vars (X (Z.b j)) P.arena (wt Q (Z.b j))) ?_ α hε
  intro j s i
  change (P.lab (Z.cold v j)).av _ < _
  erw [av_vars (P.generic_lab _), exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hQ ..) (Z.b_pos_real j)
end OAI.NumberTheory.Beal.PowerPrice
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.Transmit
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Topology Asymptotic
open scoped BigOperators
variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.GHZSystem e} (Z : Zoom S)
variable [Degree.PenaltyTheory]
private lemma eventually_payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, PowerPrice.Payable Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'
variable [Costs]
private lemma passage (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)}
    {κ : ℝ} (hk : 0 < κ) (α : ℝ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z) ε)
    (a : (K →+* ℂ) → ℝ)
    (ha : ∀ σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, a σ) + κ * ∑ i, P.weight i * PowerPrice.rate α := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, a σ) + ε + κ * ∑ i, P.weight i * PowerPrice.rate α) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T, hp, hv, hσ⟩ := ((P.eventually_payable Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and
      (eventually_all.mpr (fun σ => ha σ ε hε)))).exists
  let (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := PowerPrice.pf Z _ _ hs P.weight_pos hp
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    (fun _ => P.rms_rig e 1 T) V hk α (fun v z => g v z - ε)
    (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (fun σ => a σ + ε) (fun σ => by rw [P.shift]; exact (hσ σ).upper)
  simpa only [Mean.sub, Mean.const, Finset.expect_add_distrib, Fintype.expect_const] using h
theorem transmit (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z + P.dues κ v) ε)
    (a : ℝ)
    (ha : ∀ α σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a - P.offset κ α σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ a + κ * P.fee := by
  refine P.payable hc hk fun α => ?_
  simpa only [Mean.add, Mean.const] using
    P.passage Z v₀ hs hk α (fun v z => g v z + P.dues κ v)
      (fun v h => (hb v h).add (.const _)) hg _ (ha α)
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.Main
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.GHZSystem e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ}
variable (hf : SensorFormula)
include hf
private lemma near_bid (e : K →+* F) (v : FinPlace K) (κ : ℝ) (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool) (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid h δ β live e L a b T - P.baseline h T L b)
          ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh δ β hε] with T ht
  intro live L b hb a he ha
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
  exact ht live L b hb e a.emb he
    (fun k => PowerPrice.vars (P.Assign (b k)) a (PowerPrice.wt (P.score h T δ β) (L.b k)))
    (fun k => PowerPrice.av_vars (ha k) _)
private lemma net (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (b : L.I → ℝ) (hb : ∃ g > 0, ∀ k, L.b k = g * b k)
    (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.bid h δ 0 true e L a b T - P.bid h δ 0 false e L a b T)
      (P.cost L δ) := by
  intro ε hε
  filter_upwards [near_bid P hf e v κ hh δ 0 (half_pos hε)] with T ht
  simpa only [sub_sub_sub_cancel_right, ↓reduceIte, Bool.false_eq_true, sub_zero]
    using (ht true L b hb a he ha).diff (ht false L b hb a he ha)
private lemma covary [Costs] (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost (L.scale g hg) δ = g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost L δ := by
  refine (net P hf e (L.scale g hg) (a.scale g) he (fun k => (ha k).scale hg)
    L.b ⟨g, hg, fun _ => rfl⟩ one_pos δ).eq
    ((net (P.scale g g⁻¹ (inv_pos.mpr hg)) hf e L a he ha
      L.b ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (mul_pos hg one_pos) δ).smul
        (inv_pos.mpr hg)) ?_
  intro T
  rw [Mux.bid_scale, Mux.bid_scale, smul_sub]
  rfl
variable (hs : S.Valid)
include hs
private lemma ice_net (v : FinPlace K) (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.frozen h δ 0 true Z T - P.frozen h δ 0 false Z T)
      (P.cost (Z.coldLab v) δ) := by
  rw [P.frozen_eq _ _ _ _ _ hs v, P.frozen_eq _ _ _ _ _ hs v]
  exact net P hf e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
    (fun k => Z.b k) ⟨1, one_pos, fun _ => (one_mul _).symm⟩ hh δ
private lemma homogeneous (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ := by
  refine (ice_net Z _ hf hs v (mul_pos hg one_pos) (g • δ)).eq
    ((ice_net Z P hf hs v one_pos δ).smul hg) ?_
  intro T
  rw [smul_sub, ← P.frozen_scale _ _ _ _ _ hs hg, ← P.frozen_scale _ _ _ _ _ hs hg,
    smul_zero]
private def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)
private lemma ice (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 δ β true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [near_bid P hf e v 0 one_pos δ β hε] with T ht
  exact ht true (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))
private lemma ice₀ (v : FinPlace K) (δ : D → ℝ) :
    Tracks (fun T => P.frozen 1 δ 0 true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ) := by
  simpa [Mux.correction] using ice Z P hf hs v δ 0
variable [UnivBose]
set_option maxHeartbeats 3000000 in
omit hf [Finite X] [Nonempty X] in
private lemma bench_warm (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
  exact congrArg (fun μ : Sector → ℝ → MeasureTheory.Measure ℝ =>
    P.baseCost 1 T (Z.b k) (fun I => μ I (Z.b k))) he
private lemma melt (v₀ v : FinPlace K) (hk : 0 < κ) (δ : D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε := by
  filter_upwards [near_bid P hf e v κ one_pos δ 0 hε] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, bench_warm Z P hs v₀ hk z, P.warm_eq _ _ _ _ _ hk z]
  exact ht true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))
private lemma dominance (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
    (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ := by
  have ht : Tracks (fun T => P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
      (P.cost (Z.thermalLab hk z) δ - P.dues κ v) :=
    fun _ hε => (melt Z P hf hs v₀ v hk δ hε).mono fun _ h => h z
  rw [show P.dues κ v = 0 by simp [Mux.dues, hd], sub_zero] at ht
  exact ht.le (ice₀ Z P hf hs v₀ δ)
    (fun T => sub_le_sub (P.warm_le _ _ _ _ _ hs hk z T) le_rfl)
variable [Costs] [Degree.PenaltyTheory]
private theorem page : Z.Page P where
  bounded := (hf P).2
  equal v v' δ :=
    (ice_net Z P hf hs v one_pos δ).eq (ice_net Z P hf hs v' one_pos δ) (fun _ => rfl)
  dom v₀ hd _ _ hk := dominance Z P hf hs v₀ hd hk
  hom := homogeneous Z P hf hs
  cold_scale v := covary P hf e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  thermal_scale hk z :=
    covary P hf e (Z.thermalLab hk z) S.arena rfl (fun k => S.generic_lab (Z.pr z k))
  pf v₀ {V} hc {κ} hk := by
    let C (δ) := P.cost (Z.coldLab v₀) δ
    suffices ∑ v ∈ V, v.place.weight * Z.mean v κ
        (fun z => C 0 - P.cost (Z.thermalLab hk z) 0) ≤ C (P.discount κ) - C 0 + κ * P.fee by
      simpa only [Mean.sub, Mean.const] using this
    refine P.transmit Z v₀ hs hc hk _ ?_ ?_ _ ?_
    · intro v _
      obtain ⟨M,h⟩ := (hf P).2 v κ 0
      exact (Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩
    · intro v _ ε hε
      filter_upwards [ice₀ Z P hf hs v₀ 0 _ (half_pos hε),
        melt Z P hf hs v₀ v hk 0 (half_pos hε)] with T hc hw
      intro z
      rw [sub_add]
      exact hc.diff (hw z)
    · intro α σ
      have he : P.correction v₀ 0 (P.beta κ α σ) = P.offset κ α σ := by
        simp [Mux.correction, Mux.offset]
      rw [sub_right_comm, ← he]
      exact (ice Z P hf hs v₀ (P.discount κ) (P.beta κ α σ)).diff (ice₀ Z P hf hs v₀ 0)
omit hs hf in
theorem sheet (hs : S.Valid) (hf : SensorFormula) : Z.WindowProtocol :=
  fun P => page Z P hf hs
end OAI.NumberTheory.Beal.Gauss.Zoom
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology
def denominators (I D : Band) : Finset Nat.Primes :=
  PrimeEstimate.primes (log (D.lo / I.lo)) \ PrimeEstimate.primes (log (D.hi / I.hi))
def denLog (I D : Band) : ℝ :=
  ∑ p ∈ denominators I D, log p.val
variable {I D : Band} {p : Nat.Primes}
lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_one_lt p)
lemma prime_log_pos (p : Nat.Primes) : 0 < log p.val := log_pos (prime_one_lt p)
lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]
lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩
lemma denominators_anti (I : Band) : Antitone (denominators I) := by
  intro D D' h p hp
  exact mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩
lemma denominators_large (I : Band) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨A * I.hi, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩
variable (h : PrimeEstimate.Result)
include h
private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), log p.val) / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'
omit h in
def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨exp t, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) (one_lt_exp_iff.mpr hg)⟩
omit h in
@[simp] lemma logBand_lo {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).lo = exp t := rfl
omit h in
@[simp] lemma logBand_hi {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).hi = exp g * exp t := rfl
private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (a * exp t)), log p.val) / exp t)
      atTop (𝓝 a) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  rw [one_mul] at hh
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp
lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop (𝓝 (1 / I.lo - exp g / I.hi)) := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denLog, denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))
lemma denominators_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ denominators I D, log p.val / p.val) ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((theta_limit h).eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, ?_⟩
  intro D hD
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    _ ≤ ∑ p ∈ denominators I D, log p.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos p)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ => (prime_log_pos p).le)).trans h'
    _ = _ := by field_simp
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Periods
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology
private def Close (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ
private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩
private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩
private lemma tune {d δ L y t x D : ℝ} {n : ℕ}
    (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]
private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity), add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune (hxy i) (hq' i) hδ hn'
private lemma dense_period (hpnt : PrimeEstimate.Result) (R : ℝ) {N : ℕ} (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y : ℝ, ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R N hε
  by_contra! hbad
  choose B y hy using (fun i => hbad _ (hP i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and ht)
  obtain ⟨x, hx, hxy⟩ := hc (fun i => y i - f i - t)
  obtain ⟨⟨i, hi⟩, hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  exact ⟨k, by rw [show t+x+f i-y i = x - (y i - f i - t) by ring]; exact hk⟩
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i
lemma Covers.scale {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : Covers p D) {c : ℝ} (hc : 0 < c) :
    Covers p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩
lemma covering (hpnt : PrimeEstimate.Result) {N : ℕ} (f : Fin N → ℝ)
    {g : ℝ} (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p (fun i => logBand hg (t i)) := by
  let d := g / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max R 1) f A h hd
  let L := log p.val
  have hL : 1 ≤ L := le_trans (le_max_right ..) hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht ha ht' using (fun i : Fin m => hc B ((i.val : ℝ) * d - g/2))
  refine ⟨t, fun i => ⟨ht i, ha i⟩, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j, hj⟩ := ht' i
  refine ⟨i, k + j, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) (k+j)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_add]
  rw [abs_le, show i.val = n from rfl] at hj
  rw [abs_le] at hn'
  dsimp [d, L] at hj hn'
  constructor <;> linarith
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)
abbrev Row (R : Type*) := Fin 2 → R
private theorem small {g : Place K → Row K → ℝ} (hg : Good g)
    {E} (hE : Rounds g E) :
    ∃ x ≠ 0, x ∈ ball g (cost g / 2 + (loss 2 E + fieldLoss K + mean E)) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨x, -, hx, hx'⟩ := hg.discrete.exists_eq (i := 0) (by rw [hn]; decide)
  obtain ⟨c, hc, hx''⟩ := hg.represent hE x
  exact ⟨c • x, smul_ne_zero hc hx, ball_mono (by rw [hx']; linarith) hx''⟩
structure Box (K : Type) where
  b : Fin 2 → Row K
  w : Fin 2 → ℝ
namespace Box
omit [NumberField K] in
def std : Box K := ⟨Pi.basisFun K _, 0⟩
variable (B : Box K) (v : FinPlace K)
omit [NumberField K] in
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0
omit [Field K] [NumberField K] in
def vol : ℝ := ∑ i, B.w i
def UnitDet : Prop := v.abv B.det = 1
def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)
def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i
omit [NumberField K] in
private lemma det_eq : (Pi.basisFun K _).det B.b = B.det := by
  simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, det, mul_comm]
@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]
omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]
@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩
lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) :
    v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i
private lemma gauge (hd : B.UnitDet v) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g (Pi.basisFun K (Fin 2)) ≤ -B.vol ∧
      (B.Exact v → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (B = std → g = Gauge.sup v.place) ∧ ∀ x, g x ≤ 1 → B.Contains v x := by
  rw [UnitDet, ← det_eq] at hd
  obtain ⟨b, hb⟩ := exists_basis_det (Pi.basisFun K (Fin 2)) (x := B.b) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : Row K) := ⨆ i, exp (-B.w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => Set.finite_range _ |>.bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (B.w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _ |>.bddAbove) i
  obtain ⟨c, hc⟩ := exists_exp_upper (exp ∘ B.w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · have hd' : abv v.place (((Pi.basisFun K (Fin 2))).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change (Pi.basisFun K (Fin 2)) b
    rw [hd', log_one, add_zero] at h
    rw [← h, vol, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · rintro rfl
    have hb' : b = (Pi.basisFun K (Fin 2)) := DFunLike.coe_injective hb
    funext x
    simp [g, hb', std, Gauge.sup]
  · intro x hx
    exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
      by rw [← hb, b.sum_repr]⟩
lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).gauge v (hd v)
  let G : Place K → Row K → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono hc'
  have hcst : cost G ≤ -m := by
    refine (hG.hasMean_logDet (Pi.basisFun K (Fin 2))).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  have heG := hE G hG.nonneg (by
    rintro (v | v) hv hi
    · simp at hi
    · exact he' v (he v fun h => hv ⟨v, h, rfl⟩))
  obtain ⟨x, hx, hx'⟩ := small hG heG
  refine ⟨x, hx, fun v => hbox v x ?_, fun v i => ?_⟩
  · simpa [arch] using hx' (.fin v)
  · refine (Gauge.le_sup (.inf v : Place K) x i).trans <|
      (hx' (.inf v)).trans <| exp_le_exp.mpr ?_
    rw [arch_eq (by simp)]
    linarith
end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
section mean
def finitePart (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0
lemma finitePart_mean (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) :
    HasMean (finitePart S f) (∑ v ∈ S, v.place.weight * f v) := by
  have hl : Light (finitePart S f) := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  refine ⟨hl, ?_⟩
  have hs : Function.HasFiniteSupport (fun v => v.weight * finitePart S f v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp only [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v hv
    by_contra h
    change v ∉ S at h
    exact hv (by simp [h])
def primePart (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0
variable (K) in
lemma primePart_mean (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    HasMean (primePart (K := K) P f) (∑ p ∈ P, f p) := by
  let g : Option Nat.Primes → ℝ
    | none => 0
    | some p => if p ∈ P then f p else 0
  have hs : Function.support g ⊆ ↑(P.image some) := by
    rintro (_|p) h
    · exact (h rfl).elim
    · by_cases hp : p ∈ P
      · exact Finset.mem_image_of_mem _ hp
      · exact (h (ite_eq_right hp)).elim
  have hf : Function.HasFiniteSupport g := Finset.finite_toSet _ |>.subset hs
  rw [show primePart P f = (fun v : Place K => g v.base) by funext v; cases v <;> rfl]
  refine ⟨Place.hasFiniteSupport_base hf, ?_⟩
  rw [mean_place, Place.weighted_base K hf, finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_image (Option.some_injective _).injOn]
  exact Finset.sum_congr rfl fun _ hp => ite_eq_left hp
lemma finite_primes (P : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ P}.Finite :=
  P.finite_toSet.preimage' (fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h)
lemma denominators_eventually (I : Band) {Q : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v, v.resPrime ∈ denominators I D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp h).image
    (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := denominators_large I (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))
end mean
def flagRate (F : Flag) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)
def flagBox (F : Flag) (D : Band) : Box K :=
  ⟨fun i j => (F.mat i j : K), flagRate F D⟩
omit [NumberField K] in
lemma flagBox_det (F : Flag) (D : Band) :
    (flagBox (K := K) F D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast (R := K)) F.det
lemma flagBox_unit (F : Flag) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]
omit [NumberField K] in
lemma flagBox_vol (F : Flag) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]
lemma flagBox_mono {F : Flag} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) :
    (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr
lemma flagBox_bound {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))
lemma flagBox_cross {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) :
    v.abv (F.cross x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.cross x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1
variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))
def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.L (s.slot (φ v)) i + b i
lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) :
    Loose s φ v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩
lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Input K} {φ}
    (hx : Loose s φ v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos _).le)
lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s φ v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ, v.abv (s.L (s.slot τ) i) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one (by rw [s.slot_eq]; exact (map_ne_zero _).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => (s.L (s.slot (φ v)) j : K), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (φ v)
  · intro j
    fin_cases j
    · refine ⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩
      simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
    · exact ⟨1, by simp [B]⟩
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]
variable (S : Finset (FinPlace K)) (D : Band)
structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ denominators s.band D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s φ v x
structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x
variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (denominators_anti _ hD he))
    loose := (h.fin v).loose }
def denRate : Place K → ℝ :=
  primePart (denominators s.band D) (fun p => 2 * log p.val)
lemma denRate_mean : HasMean (denRate s D) (2 * denLog s.band D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _
lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos _).le
  · exact le_rfl
variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · rw [exp_zero]
    exact h.integral hv ‹_› _
def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)
def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)
lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _
lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog s.band D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.band (hns.and (eventually_loose_box s φ))
  refine ⟨C, B, ?_⟩
  intro D hD d hd
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ denominators s.band D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ denominators s.band D
    · obtain ⟨hn, F, hu, he, hv, hl⟩ := hB D hD v hp
      change v ∉ S at hn
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox (s.flag v) D, flagBox_unit .., by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ _ hi⟩
  choose F hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC F
    ((hns.and ((finite_primes _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, hx, fun v i => (hi v i).trans (exp_le_exp.mpr hd), fun v => hl v _ (hf v)⟩
open scoped Topology
lemma admits_one (hpnt : PrimeEstimate.Result) {d : ℝ} (hd : d < s.band.width) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * (1 / s.band.lo - exp g / s.band.hi) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp [Band.width] at hd ⊢
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.band.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit hpnt s.band hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  rw [logBand_lo, logBand_hi]
  field_simp at ht ⊢
  linarith
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Coercive
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology
def rowHeight (x : Row K) : ℝ := height (Gauge.sup (P := Place K)) x
lemma rowHeight_nonneg (x : Row K) : 0 ≤ rowHeight x := height_sup_nonneg x
variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {D : Band} {x : Row K}
lemma Admits.height_estimate (hx : Admits s φ S d D x)
    (f : FinPlace K → ℝ) (hf : ∀ v ∈ S, log (Gauge.sup v.place x) ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.band D + ∑ v ∈ S, v.place.weight * f v := by
  refine (good_sup.hasMean_height x).le
    (((hasMean_arch _).add (denRate_mean s D)).add (finitePart_mean S f)) ?_
  rintro (v | v)
  · simp only [arch, isArch_place, denRate, primePart, finitePart,
      Place.isInf_inf, ↓reduceIte, add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le (hx.small v))
  · rw [arch_eq_zero (by simp), zero_add, finitePart]
    split
    · exact (hf _ ‹_›).trans (le_add_of_nonneg_left (denRate_nonneg s D v))
    · rw [add_zero]
      exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
        (sup_le (exp_pos _).le ((hx.fin v).bound ‹_›))
lemma Admits.flag_sup (hx : Admits s φ S d D x) (v) (hv : v ∈ S) :
    log (Gauge.sup v.place x) ≤ D.lo * ((s.flag v).w / 2) :=
  (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
    (sup_le (exp_pos _).le (flagBox_bound ((hx.fin v).flag hv)))
lemma Admits.rowHeight_upper (hx : Admits s φ S d D x) (hd : 0 ≤ d)
    (hden : denLog s.band D ≤ D.lo * s.band.width) :
    rowHeight x ≤ D.lo * (2 * s.band.width + flagTotal s S) := by
  refine (hx.height_estimate _ hx.flag_sup).trans ?_
  rw [mul_add, flagTotal, Finset.mul_sum]
  apply add_le_add
  · linarith [mul_nonneg D.hi_pos.le hd]
  · exact Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le
lemma height_controls_cross (F : Flag) (v : FinPlace K) :
    ∃ C ≥ 0, ∀ x : Row K, F.cross x ≠ 0 →
      log (Gauge.sup v.place x) ≤
        log (v.abv (F.cross x)) + (rowHeight x + C) / v.place.weight := by
  let f : Row K →ₗ[K] K :=
    (F.α 0 : K) • LinearMap.proj 1 - (F.α 1 : K) • LinearMap.proj 0
  obtain ⟨E, hE, hf⟩ := good_sup.lower (P := Place K) f
  let C := mean E - v.place.weight * E v.place
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  let g (w : Place K) :=
    log (Gauge.sup w x) + E w - log (w.abv (F.cross x))
  have hg : HasMean g (rowHeight x + mean E - 0) :=
    ((good_sup.hasMean_height x).add hE.hasMean).sub (hasMean_log _)
  have h : v.place.weight * g v.place ≤ rowHeight x + mean E - 0 := by
    rw [← hg.eq, mean_place]
    refine single_le_finsum _ (hg.light.hasFiniteSupport.mul_right _) fun w =>
      mul_nonneg w.weight_pos.le (sub_nonneg.mpr ?_)
    exact log_le_of_le_exp_mul (w.abv.pos hx) (hf w x)
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  have hc := le_max_left C 0
  change v.place.weight * (log (Gauge.sup v.place x) + _ - log (v.abv (F.cross x))) ≤ _ at h
  dsimp [C] at hc ⊢
  linarith
private def signed (F : Flag) (x : Row K) : ℝ :=
  if F.cross x = 0 then -F.w/2 else F.w/2
variable (s φ S)
lemma rowHeight_lower (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∃ ρ > s.band.width, ∃ C : ℝ, ∀ {d : ℝ} {D : Band} {x}, Admits s φ S d D x →
      0 ≤ d → denLog s.band D ≤ D.lo * s.band.width →
      D.lo * (ρ + d - 2 * s.band.width) ≤ S.card * rowHeight x + C := by
  obtain ⟨ρ, hr, hr'⟩ := s.stable
  choose C hc hc' using (fun v => height_controls_cross (s.flag v) v)
  refine ⟨ρ, hr, ∑ v ∈ S, C v, ?_⟩
  intro d D x hx hd hden
  have hrx : ρ ≤ ∑ v ∈ S, v.place.weight * signed (s.flag v) x := by
    refine (hr' x hx.ne).trans ?_
    refine (finsum_eq_sum_of_support_subset (fun v => v.place.weight * signed (s.flag v) x)
      ?_).le
    intro v hv
    by_contra h
    exact hv (by simp [signed, hS v h])
  let f (v : FinPlace K) :=
    -D.lo * signed (s.flag v) x + (rowHeight x + C v) / v.place.weight
  have hn := rowHeight_nonneg x
  have hh := hx.height_estimate f (by
    intro v hv
    dsimp only [f, signed]
    split
    · refine (hx.flag_sup v hv).trans (le_add_of_le_of_nonneg (by linarith) ?_)
      exact div_nonneg (add_nonneg hn (hc v)) v.place.weight_pos.le
    · rename_i hne
      refine (hc' v x hne).trans (add_le_add_left ?_ _)
      refine ((log_le_iff_le_exp (v.abv.pos hne)).mpr
        (flagBox_cross ((hx.fin v).flag hv))).trans ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le)
        (div_nonneg (s.flag v).w_nonneg zero_le_two))
  have hfv (v : FinPlace K) :
      v.place.weight * f v =
        -D.lo * (v.place.weight * signed (s.flag v) x) + (rowHeight x + C v) := by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ v.place.weight_pos.ne', mul_left_comm]
  simp only [hfv, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hrx D.pos.le, mul_le_mul_of_nonneg_right D.lt.le hd]
def HasBasis (d : ℝ) (D : Band) : Prop :=
  ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, Admits s φ S d D (b i)
variable {s φ S} in
lemma hasBasis_of_ne {y : Row K} (hx : Admits s φ S d D x) (hy : Admits s φ S d D y)
    (hne : rowHeight x ≠ rowHeight y) : HasBasis s φ S d D := by
  have h : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact hne (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [Row]), fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hx
  · exact hy
variable {s φ S} in
private lemma overlap {y : Row K} (hd : 0 ≤ d) {g : ℝ} (hg : 0 < g) {b : ℝ} (hb : 0 < b)
    (hbg : g + g = b) {t : ℝ}
    (hx : Admits s φ S d (logBand hb t) x)
    (hy : Admits s φ S d (logBand hb (t+g)) y)
    (hne : rowHeight x ≠ rowHeight y) :
    HasBasis s φ S d (logBand hg (t+g)) := by
  apply hasBasis_of_ne (hx.restrict hd _) (hy.restrict hd _) hne
  all_goals
    simp only [Band.le_iff, logBand_lo, logBand_hi, ← exp_add, exp_le_exp]
    constructor <;> linarith
lemma hasBasis_often (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ (g : ℝ) (hg : 0 < g), ∃ (N : ℕ) (offset : Fin N → ℝ),
        ∀ᶠ t in atTop, ∃ i, HasBasis s φ S d (logBand hg (t + offset i)) := by
  obtain ⟨ρ, hr, C, hL⟩ := rowHeight_lower s φ S hS
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show 2 * s.band.width - ρ < s.band.width by linarith))]
    with d hd hd₀ hd'
  change 0 < d at hd₀
  change 2 * s.band.width - ρ < d at hd'
  let a := ρ + d - 2 * s.band.width
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨b, hb, hb', had⟩ : ∃ b : ℝ, ∃ hb : 0 < b, b < s.band.len ∧
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hb t) x := by
    obtain ⟨b, hb, hb'⟩ := ((admits_one s φ S hpnt hd).and
      (show ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Set.Ioo 0 s.band.len from
        Ioo_mem_nhdsGT s.band.len_pos)).exists
    exact ⟨b, hb'.1, hb'.2, hb _⟩
  let g := b / 2
  have hg : 0 < g := half_pos hb
  have hden : ∀ᶠ t in atTop,
      denLog s.band (logBand hb t) ≤ (logBand hb t).lo * s.band.width := by
    have hlt : 1 / s.band.lo - exp b / s.band.hi < s.band.width := by
      simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
      exact one_lt_exp_iff.mpr hb
    filter_upwards [(denLog_limit hpnt s.band hb hb').eventually_le_const hlt] with t ht
    exact (div_le_iff₀' (exp_pos _)).mp ht
  let U := S.card * (2 * s.band.width + flagTotal s S) + |C|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U < exp (N * g) * a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop U)).exists
  refine ⟨g, hg, N, fun i => i.val * g + g, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (had.and hden)
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht ht'
  let t' (n : ℕ) := t + n * g
  have ht₁ n := ht₀ (t' n) (ht.trans (le_add_of_nonneg_right (by positivity)))
  choose x hx using (fun n => (ht₁ n).1)
  by_contra! hbad
  have heq (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (by omega)).trans
      by_contra hne
      have hn' : t' (n+1) = t' n + g := by simp [t', add_mul, add_assoc]
      have hy := hx (n+1)
      rw [hn'] at hy
      apply hbad ⟨n, hn⟩
      simpa only [t', add_assoc] using overlap hd₀.le hg hb (add_halves _) (hx n) hy hne
  have hlo := hL (hx N) hd₀.le (ht₁ N).2
  have hhi := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
  apply (mul_lt_mul_of_pos_left hN (exp_pos t)).not_ge
  calc
    _ = (logBand hb (t' N)).lo * a := by rw [← mul_assoc, ← exp_add]; rfl
    _ ≤ S.card * rowHeight (x N) + C := hlo
    _ ≤ S.card * ((logBand hb (t' 0)).lo * (2 * s.band.width + flagTotal s S)) +
        exp t * |C| := by
      rw [← heq N le_rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity))
        ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht')))
    _ = exp t * U := by simp [U, t']; ring
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open Spectral
open scoped Topology
variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))
structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Fin m → Band
  cover : Covers p D
  χ : Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ i j, Admits s φ S d (D i) (χ i j)
theorem auxiliary (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width, ∃ z : ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s φ S d p m,
          (∀ i, B ≤ (a.D i).lo) ∧ (∀ i, (a.D i).lo / (a.D i).hi = z) := by
  filter_upwards [hasBasis_often s φ S hpnt hS] with d hd
  obtain ⟨g, hg, N, f, hf⟩ := hd
  obtain ⟨C, hC, h⟩ := covering hpnt f hg (fun t => HasBasis s φ S d (logBand hg t)) hf
  refine ⟨(exp g)⁻¹, C, hC, fun R => ?_⟩
  obtain ⟨p, hp, m, hm, h'⟩ := h R
  refine ⟨p, hp, m, hm, fun B => ?_⟩
  obtain ⟨t, ht, hc⟩ := h' B
  choose χ hχ using (fun i => (ht i).2)
  refine ⟨⟨_, hc, χ, hχ⟩, fun i => (ht i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)), fun i => ?_⟩
  change exp _ / (exp g * exp (t i)) = _
  field_simp
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Star
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open Cone WindowPrice Spectral
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row (𝓞 K)
  eqn (i) : (num i : K) = d * x i
lemma cleared_nonempty (x : Row K) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩
def clearRow (x : Row K) : Cleared x := Classical.choice (cleared_nonempty x)
namespace Signals
variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)
def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) :
    Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ
lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne
lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : Fin 2), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, ?_⟩
  intro j σ χ τ hτ hχ
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  calc
    _ ≤ exp (-τ) * f (j, a, σ, v) := by
      apply (norm_sum_le _ _).trans
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)
    _ ≤ exp (-τ) * C :=
      mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (exp_pos _).le
variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}
def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ i k) ((a.D i).hi * d) (mul_nonneg (a.D i).hi_pos.le hd)
variable [Fintype J]
def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)
lemma star_discount (hκ : 0 < κ) :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j - d) := by
  have h (i : Fin m) : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d := by
    have := (a.D i).hi_pos
    field_simp
  simp [star, Test.win, auxWin, rowWin, h]
variable (s φ S p m)
open scoped Topology
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s φ S d p m, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits i k).small)
  have hw : (a.D i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha i
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by ring
end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}
private lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]
lemma tapped_conj (σ : Gal(K/ℚ)) {y : W.Val (fun _ => 𝓞 K)} {t : ℝ}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map (fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩)
def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Row K)
    (y : Fin 2 → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clearRow χ).d)))
    (fun j ω => ∑ i, (clearRow χ).num i * y i j ω)
variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K}
variable [L.WindowLaws]
lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)
lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) :
    RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..) (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (χ i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))
lemma RealizesRow.of_flag {F : Flag} (hk : 0 < κ) (σ : Gal(K/ℚ))
    (hy : ∀ i : Fin 2,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω))
    (h : (flagBox F D).Contains v χ) :
    RealizesRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRow.of_linearCombination _ a _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _) ?_ ?_
  · intro j ω
    have e (z : ℤ) : σ • (z : 𝓞 K) = z := by
      apply RingOfIntegers.ext
      change σ ((z : 𝓞 K) : K) = _
      simp
    simp [flagBox, Fin.sum_univ_two, e]
    ring!
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp only [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split
  · next hi =>
      rw [ite_eq_left hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  · next hi =>
      rw [ite_eq_right hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis (Fin 2) K (Row K))
    (hy : ∀ i, RealizesRow W c D t (b i) y) (k : Fin 2) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => a i / (clearRow (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l : Fin 2, (Pi.single k 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : Row K) l := by
        simpa using congrFun (b.sum_repr (Pi.single k 1)) l
      rw [← ha, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ((clearRow (b i)).d : K) ≠ 0 := by exact_mod_cast (clearRow (b i)).ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Cooling
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
open Spectral Gauge
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  (2 / (I.lo * δ)) * (log p.val / p.val)
variable {I D : Band} {δ : ℝ} {p : Nat.Primes}
lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos _) (prime_pos _))
lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by unfold cooling; field_simp
private lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (cooling_pos hδ).le
        · exact le_rfl
  · unfold cooling
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h D hD) ha.le
structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M
lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v i hi
    exact ⟨hA (D i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    calc
      _ ≤ ∑ v ∈ V, v.place.weight *
          (∑ i, if v.resPrime ∈ denominators I (D i) then cooling I δ v.resPrime else 0) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
        have hpos i : 0 ≤ if v.resPrime ∈ denominators I (D i)
            then cooling I δ v.resPrime else 0 :=
          ite_nonneg (cooling_pos hδ).le le_rfl
        split
        · rename_i hv
          obtain ⟨i, hi⟩ := hv
          exact le_trans (by rw [ite_eq_left hi])
            (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => hpos i
      _ ≤ ∑ _i : Fin m, C := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hB (D i) (le_trans (le_max_left ..) (hD i)) V
      _ = m * C := by simp
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.DenominatorCost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : Input K} {D : Band}
private lemma two_layer [IsGalois ℚ K] [JetAPI K]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {I : Band} (hp : v.resPrime ∈ denominators I D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hp0 := prime_pos v.resPrime
  have hlow := mul_pos hk (mul_pos zero_lt_two (prime_log_pos v.resPrime))
  refine JetAPI.feeds_frob hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)), add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ hp0]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      exact le_trans (by field_simp; exact le_rfl) (cooling_budget hδ hp hm)
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)
lemma RealizesRow.of_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hp : v.resPrime ∈ denominators s.band D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y : Fin 2 → W.Val (fun _ => 𝓞 K)}
    (hy : ∀ k, W.HasTapMod c (a*t) 0 (y k))
    (hx : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (a*(t + δ))
      (fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω))
    {χ : Row K} (h : Loose s frob v χ) :
    RealizesRow W c (D.scale κ hk) (a*t) χ (σ • y) := by
  let x : W.Val (fun _ => 𝓞 K) :=
    fun j ω => ∑ i, s.L (s.slot (frob v)) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val))
  have hwin : L.RealizesProfile W c g x := by
    let τ := σ⁻¹ * frob v
    have e : frob v * τ⁻¹ = σ := by simp [τ]
    have el (i) : σ • s.L (s.slot τ) i = s.L (s.slot (frob v)) i := by
      apply RingOfIntegers.ext
      change σ (s.L (s.slot τ) i) = _
      rw [s.slot_eq, s.slot_eq]
      simp [τ]
    have hgot := two_layer hk hu hp hδ ht ha (hx τ)
      (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
    rw [← mul_smul, e] at hgot
    exact hgot.congr (.of_forall (fun j => funext (fun ω => by simp [x, el])))
  obtain ⟨b, e, hb, he, heq⟩ := h
  refine RealizesRow.of_linearCombination (ι := Option (Fin 2))
    (fun i => i.elim x (σ • y)) (fun i => i.elim b e)
    (fun i => i.elim g (fun _ => (D.scale κ hk).up 0 (a*t))) ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · exact Band.window_lid ..
    · exact Band.window_up ..
  · rintro (_ | i)
    · exact hwin
    · exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _
  · intro j ω
    rw [Fintype.sum_option]
    simp [x, heq]
    ring!
  · rintro (_ | i) hi r hr
    · change _ + κ * log (v.abv b) ≤ g r * r
      have hr0 := (D.scale κ hk).pos.trans_le hr.1
      dsimp [g]
      rw [Band.lid_of_mem _ _ _ _ hr]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
      rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos hi)).mpr hb) hk.le)
    · simp only [Option.elim, Band.up_of_mem _ _ _ hr]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (log_nonpos (v.abv.nonneg _) (he i)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hr.1; exact le_max_right ..)
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end
