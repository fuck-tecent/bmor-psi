import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer019
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer024
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer025
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer027
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer030
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer032
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer033

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src310

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j n q : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ μ X U B H W : ℝ}

def shrink (d X H : ℝ) := exp (-d*X)*H

structure Horizon (Gm : Geometry σ s) (a κ B U μ X : ℝ) : Prop where
  x : 1 ≤ X
  xlarge : 2*(s:ℝ) ≤ X
  pos : 0 < μ
  small : μ ≤ 1
  floor : exp (-X) ≤ headroom s U
  near : exp (-X) ≤ μ
  height : (2*feeRate Gm U + 2*fillCost Gm + extraCost Gm*stepsCoeff s*X) * exp (-X) ≤ μ
  loss : (2*rimCoeff Gm + 2*fillLoss Gm a + extraLoss Gm a*stepsCoeff s*X) * exp (-X) ≤
    exp (-κ*B)/8

theorem horizon (Gm : Geometry σ s) (a κ B U : ℝ) (hp : 0 < μ) (hu : μ ≤ 1) :
    ∀ᶠ X : ℝ in atTop, Horizon Gm a κ B U μ X := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(s:ℝ)),
    tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (show 0 < headroom s U from exp_pos _),
    tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hp,
    slow_fade (2*feeRate Gm U+2*fillCost Gm) (extraCost Gm*stepsCoeff s) hp,
    slow_fade (2*rimCoeff Gm+2*fillLoss Gm a) (extraLoss Gm a*stepsCoeff s)
      (show 0 < exp (-κ*B)/8 from by positivity)] with X h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,h₁,hp,hu,h₂.le,h₃.le,h₄,h₅⟩

theorem shrink_pos (d X : ℝ) (h : 0 < H) : 0 < shrink d X H := mul_pos (exp_pos _) h
theorem shrink_le {d d' : ℝ} (hx : 0 ≤ X) (h : 0 ≤ H) (hd : d' ≤ d) :
    shrink d X H ≤ shrink d' X H :=
  mul_le_mul_of_nonneg_right (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg hd) hx)) h

theorem shrink_le_self {d : ℝ} (hx : 0 ≤ X) (h : 0 ≤ H) (hd : 0 ≤ d) :
    shrink d X H ≤ H :=
  mul_le_of_le_one_left h (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hx))

theorem narrow {d d' : ℝ} (hx : 0 < X) (hd : d' < d) : exp (-d*X) < exp (-d'*X) :=
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hd) hx)

namespace Horizon
variable (d : Horizon Gm a κ B U μ X)
include d

theorem x_pos : 0 < X := zero_lt_one.trans_le d.x

theorem gap (hH : 0 < H) : 2*shrink 388 X H ≤ shrink 300 X H := by
  have he : (2:ℝ) ≤ exp (88*X) := by linarith only [d.x,add_one_le_exp (88*X)]
  rw [shrink,shrink,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hH.le
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,show 88*X + -388*X = -300*X by ring]

theorem start (hH : 0 < H) : shrink 388 X H ≤ μ*H :=
  mul_le_mul_of_nonneg_right
    ((exp_monotone (show -388*X ≤ -X by linarith only [d.x])).trans d.near) hH.le

theorem modulus : (↑(2*s-1:ℕ):ℝ) * exp (-399*X) < exp (-380*X) := by
  have hs : (↑(2*s-1:ℕ):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) 1
  rw [← lt_div_iff₀ (exp_pos _),← exp_sub]
  linarith only [hs,d.x,d.xlarge,add_one_le_exp (-380*X - -399*X)]

theorem room_cost (hH : 0 < H) (q : ℕ) :
    baseCost q (shrink 350 X H) X ≤ exp (-X)*(exp (-200*X)*q*H) := by
  have h : exp (-350*X) / exp (-X) ≤ exp (-X) * exp (-200*X) := by
    rw [← exp_sub, ← exp_add]
    exact exp_monotone (by linarith only [d.x])
  have h₀ := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Nat.cast_nonneg q) hH.le)
  unfold baseCost shrink
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [h₀]

theorem common_cost (hH : 0 < H) (hw : W ≤ 2*shrink 300 X H) (q : ℕ) :
    feeRate Gm U * q * W ≤ 2*feeRate Gm U * exp (-X)*(exp (-200*X)*q*H) := by
  have h : exp (-300*X) ≤ exp (-X) * exp (-200*X) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [d.x])
  have h' := hw.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h hH.le) (show (0:ℝ) ≤ 2 by norm_num))
  have h₀ := mul_le_mul_of_nonneg_left h'
    (mul_nonneg (feeRate_nonneg Gm U) (Nat.cast_nonneg q))
  linarith only [h₀]

theorem total_cost (hH : 0 < H) (hW : W ≤ 2*shrink 300 X H) (hn : (n:ℝ) ≤ stepsCoeff s * X)
    {c : ℝ} (hc : c ≤ fillCost Gm * baseCost q (shrink 350 X H) X) :
    feeRate Gm U * q * W + (c + n * (extraCost Gm * baseCost q (shrink 350 X H) X) + c) ≤
      μ * (exp (-200*X)*q*H) := by
  have h₀ := d.room_cost hH q
  have h₁ := d.common_cost hH hW q
  have h₂ := hc.trans (mul_le_mul_of_nonneg_left h₀ (fillCost_nonneg Gm))
  have h₃ := mul_le_mul hn (mul_le_mul_of_nonneg_left h₀ (extraCost_nonneg Gm))
    (mul_nonneg (extraCost_nonneg Gm) (baseCost_nonneg q X (shrink_pos _ X hH).le))
    (mul_nonneg (steps_pos s).le d.x_pos.le)
  have h₄ := mul_le_mul_of_nonneg_right d.height
    (mul_nonneg (mul_nonneg (exp_pos (-200*X)).le (Nat.cast_nonneg q)) hH.le)
  linarith only [h₁,h₂,h₃,h₄]

theorem total_loss (ha : 0 < a) (hn : (n:ℝ) ≤ stepsCoeff s*X)
    {c r t : ℝ} (hc : c ≤ fillLoss Gm a * exp (-X))
    (hr : r ≤ rimCoeff Gm * exp (-X)) (ht : t ≤ rimCoeff Gm * exp (-X)) :
    r + c + extraLoss Gm a * (n*exp (-X)) + (t+c) ≤ exp (-κ*B)/8 := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (exp_pos (-X)).le)
    (extraLoss_nonneg Gm ha)
  linarith only [hc,hr,ht,h₁,d.loss]

theorem storage :
    ∀ᶠ H : ℝ in atTop, ∀ (W : ℝ), shrink 300 X H ≤ W →
      ∀ (I : Type) (ℓ : I → ℕ), (∀ i, 0 < ℓ i) → (∀ i, (ℓ i).Coprime Gm.c₀) →
        (∀ i, log (ℓ i) ≤ shrink 399 X H) →
        Storage Gm ℓ X W (shrink 350 X H) (radius (shrink 370 X H)) (radius (shrink 380 X H)) := by
  let μ₀ := (↑(2*s-1:ℕ):ℝ) * exp (-399*X)
  have hμ : 0 < μ₀ := by
    have : 0 < 2*s-1 := by have := NeZero.pos s; omega
    unfold μ₀; positivity
  have h₁ := narrow d.x_pos (show (300:ℝ) < 370 by norm_num)
  have h₂ := narrow d.x_pos (show (350:ℝ) < 370 by norm_num)
  have h₃ := narrow d.x_pos (show (370:ℝ) < 380 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    scale_ge (2*(nodesLog s+2*X)) (exp_pos (-300*X)),
    scale_ge (nodesLog s+2*X) (exp_pos (-350*X)),
    scale_ge (nodesLog s+2*X) hμ,
    radius_reserve (gain σ s*((gain σ s+1)*Gm.Ar)) (exp_pos _).le h₁,
    radius_gain Gm.Ar (exp_pos _).le h₂,
    exp_gain 2 d.modulus,
    radius_reserve ((gain σ s+1)*(Gm.c₀+1)) (exp_pos _).le h₃]
    with H hp ha ht hm hh he hf hg
  intro W hw I ℓ hl hcop hlog
  have hW : nodesLog s+2*X ≤ W/2 := by unfold shrink at hw; linarith only [ha,hw]
  have hT : 1 ≤ shrink 350 X H := by
    unfold shrink; linarith only [d.x,ht,nodesLog_nonneg s]
  have hk (i : I) : (Window.modulus s (ℓ i) : ℝ) + exp (nodesLog s + 2*X) ≤
      radius (shrink 380 X H) := by
    have hl' : (0:ℝ) < ℓ i := by exact_mod_cast hl i
    have hm' : (Window.modulus s (ℓ i) : ℝ) ≤ exp (μ₀*H) := by
      rw [Window.modulus,Nat.cast_pow,← exp_log hl',← exp_nat_mul]
      apply exp_monotone
      unfold μ₀; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlog i) (Nat.cast_nonneg _)
    have hi : exp (nodesLog s + 2*X) ≤ exp (μ₀*H) := exp_monotone hm
    have hx : 2*exp (μ₀*H) ≤ exp (shrink 380 X H) := hf
    exact (by linarith only [hm',hi] : _ ≤ 2*exp (μ₀*H)).trans (hx.trans (exp_le_radius _))
  refine ⟨d.x,hT,hW,ht,radius_pos _,?_,he,hl,hcop,?_,hk,?_⟩
  · simpa only [mul_assoc,shrink] using hh.trans (radius_mono hw)
  · exact fun i => (hlog i).trans (shrink_le d.x_pos.le hp.le (by norm_num))
  · intro i
    have h₀ : Window.modulus s (ℓ i) ≤ radius (shrink 380 X H) := by
      exact_mod_cast (le_add_of_nonneg_right (exp_pos _).le).trans (hk i)
    have he : Gm.c₀*Window.modulus s (ℓ i) + radius (shrink 380 X H) ≤
        (Gm.c₀+1)*radius (shrink 380 X H) := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h₀) _
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← mul_assoc]
    exact hg

end Horizon
end Singmaster.Transport.Schedule
end

end Src310

section Src311

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter

variable {σ I : Type} [Fintype σ] [DecidableEq σ] {s j n b : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {ℓ : I → ℕ}
  {a κ μ X U B H W Z Aq : ℝ}

def facility (Gm : Geometry σ s) (U : ℝ) := 1+2*feeRate Gm U
def digits (σ : Type) [Fintype σ] (s : ℕ) (Aq : ℝ) :=
  6*cardRate σ s + 4*Aq + 2*cardCoeff σ s

theorem facility_pos (Gm : Geometry σ s) (U : ℝ) : 0 < facility Gm U := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (feeRate_nonneg _ _))

theorem digits_pos (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] {Aq : ℝ} (ha : 1 ≤ Aq) :
    0 < digits σ s Aq := by
  unfold digits
  linarith only [ha,cardCoeff_nonneg σ s,cardRate_nonneg σ s]

def charge (Gm : Geometry σ s) (q n : ℕ) (X H : ℝ) :=
  n * (extraCost Gm * baseCost q (shrink 350 X H) X)
def balance (Gm : Geometry σ s) (q n : ℕ) (U X H Z : ℝ) : ℝ × ℝ :=
  (feeRate Gm U * q * Z + charge Gm q n X H,charge Gm q n X H)

structure Position (Gm : Geometry σ s) (P : Profile σ s) (κ μ X B Aq H W Z : ℝ)
    (j n : ℕ) : Prop where
  plan : Policy Gm P.a κ j B
  hor : Horizon Gm P.a κ B (hi σ s j B) μ X
  pos : 0 < H
  aq : (P.q:ℝ) ≤ Aq*H
  hi_small : hi σ s j B ≤ H
  early : feeRate Gm (lo σ s B) * hi σ s j B ≤ shrink 200 X H
  buffer : shrink 300 X H ≤ W
  buffer' : W ≤ 2*shrink 300 X H
  late : μ*H ≤ Z
  late' : Z ≤ 2*(μ*H)
  cutoff : X ≤ μ*H/2
  layers : (n:ℝ) ≤ stepsCoeff s*X

namespace Position
variable (d : Position Gm P κ μ X B Aq H W Z j n)

include d

theorem start : shrink 388 X H ≤ W :=
  (shrink_le d.hor.x_pos.le d.pos.le (by norm_num : (300:ℝ) ≤ 388)).trans d.buffer

theorem insert : μ*H/2 ≤ Z := (half_le_self (mul_nonneg d.hor.pos.le d.pos.le)).trans d.late

theorem small_w : W ≤ 2*H := d.buffer'.trans (mul_le_mul_of_nonneg_left
  (shrink_le_self d.hor.x_pos.le d.pos.le (by norm_num)) (by norm_num))

theorem small_z : Z ≤ 2*H := d.late'.trans (mul_le_mul_of_nonneg_left
  (mul_le_of_le_one_left d.pos.le d.hor.small) (by norm_num))

theorem prefix_cost :
    feeRate Gm (lo σ s B) * P.q * hi σ s j B ≤ exp (-200*X)*P.q*H := by
  have ht := mul_le_mul_of_nonneg_right d.early (Nat.cast_nonneg P.q)
  unfold shrink at ht
  linarith only [ht]

theorem digits_bound :
    (cardRate σ s * hi σ s j B + P.q) + (cardRate σ s * W + P.q) +
        (cardRate σ s * Z + P.q) + (cardCoeff σ s * W + log P.q) ≤ digits σ s Aq * H := by
  have h₀ := cardRate_nonneg σ s
  have h₁ := mul_le_mul_of_nonneg_left d.hi_small h₀
  have h₂ := mul_le_mul_of_nonneg_left d.small_w h₀
  have h₃ := mul_le_mul_of_nonneg_left d.small_z h₀
  have h₄ := mul_le_mul_of_nonneg_left d.small_w (cardCoeff_nonneg σ s)
  have h₅ := log_le_sub_one_of_pos (show (0:ℝ) < P.q by exact_mod_cast q_ge P)
  unfold digits
  linarith only [h₁,h₂,h₃,h₄,h₅,d.aq,mul_nonneg h₀ d.pos.le]

variable (v : Storage Gm ℓ X W (shrink 350 X H)
  (radius (shrink 370 X H)) (radius (shrink 380 X H)))
  (f : Thin P (exp (-X))) (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)

theorem price :
    ((v.window f hb hb')).price (feeRate Gm (hi σ s j B) * P.q * W) (balance Gm P.q n (hi σ s j B) X H Z) ≤
      (facility Gm (hi σ s j B) * μ * P.q * H, exp (-200*X)*P.q*H) := by
  have hc := d.hor.total_cost d.pos d.buffer' d.layers (v.reserve f hb hb').fee
  have hq := (Nat.cast_nonneg P.q : (0:ℝ) ≤ P.q)
  have hd := mul_le_mul_of_nonneg_left d.late' (mul_nonneg (feeRate_nonneg Gm (hi σ s j B)) hq)
  have he₀ : exp (-200*X) ≤ 1 := exp_le_one_iff.mpr (by linarith only [d.hor.x])
  have he₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he₀ (mul_nonneg hq d.pos.le)) d.hor.pos.le
  have he₂ := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (exp_pos (-200*X)).le hq) d.pos.le) d.hor.small
  constructor
  · simp only [Window.price,Window.arm,Window.mouth,zero_add,Prod.fst_add,balance,charge,facility]
    linarith only [hc,hd,he₁]
  · simp only [Window.price,Window.arm,Window.mouth,zero_add,Prod.snd_add,balance,charge]
    exact hc.trans he₂

theorem leakage (m : ℕ) :
    ((v.window f hb hb')).leak (lossCoeff Gm P.a * packet s (hi σ s j B) 0 m) (shrink 388 X H) (μ*H/2) Z
      (extraLoss Gm P.a * packet s (hi σ s j B) (exp (-X)) n) ≤ exp (-κ*B)/4 := by
  have hr : ((v.window f hb hb')).rim (shrink 388 X H) W ≤ rimCoeff Gm * exp (-X) := by
    have h₀ : shrink 388 X H - W ≤ -X := by
      linarith only [d.hor.gap d.pos, d.buffer, v.ample, nodesLog_nonneg s,v.x]
    exact mul_le_mul_of_nonneg_left (exp_monotone h₀) (rimCoeff_nonneg Gm)
  have ht : ((v.window f hb hb')).rim (μ*H/2) Z ≤ rimCoeff Gm * exp (-X) :=
    mul_le_mul_of_nonneg_left (exp_monotone (by linarith only [d.late,d.cutoff]))
      (rimCoeff_nonneg Gm)
  have hl := d.hor.total_loss P.pos d.layers (v.reserve f hb hb').leak hr ht
  change lossCoeff Gm P.a * packet s (hi σ s j B) 0 m +
    (((v.window f hb hb')).rim (shrink 388 X H) W + ((v.window f hb hb')).err +
      extraLoss Gm P.a * packet s (hi σ s j B) (exp (-X)) n + (((v.window f hb hb')).rim (μ*H/2) Z + ((v.window f hb hb')).err)) ≤ _
  simp only [packet,mul_zero,add_zero]
  linarith only [hl,d.plan.usual,d.plan.special]

end Position

theorem commit {m : ℕ}
    (d : Position Gm P κ μ X B Aq H (level s (hi σ s j B) m)
      (level s (shrink 388 X H) n) j n)
    (v : Storage Gm ℓ X (level s (hi σ s j B) m) (shrink 350 X H)
      (radius (shrink 370 X H)) (radius (shrink 380 X H)))
    (f : Thin P (exp (-X))) (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)
    (h₀ : Account Gm P (lo σ s B) (lo σ s B) 0 j)
    (h₁ : Account Gm P (hi σ s j B) (hi σ s j B) 0 m)
    (h₂ : Account Gm P (hi σ s j B) (shrink 388 X H) (exp (-X)) n)
    (R D : Type) [CommRing R] [IsDomain R] [CharZero R] [Fintype D] [Nonempty D] :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ digits σ s Aq * H + log (Fintype.card D) ∧
      Nonempty (Frame R P D U ℓ b (lo σ s B) (hi σ s j B)
        (μ * H / 2) (radius (exp (-380 * X) * H))
        (exp (-200*X) * P.q * H) (exp (-lambda σ s * B))
        (facility Gm (hi σ s j B) * μ * P.q * H, exp (-200*X) * P.q * H) (exp (-κ*B)/4)) := by
  have c := v.reserve f hb hb'
  obtain ⟨_,hd₀,p₀⟩ := h₀.ordinary (R:=R)
  obtain ⟨_,hd₁,p₁⟩ := h₁.ordinary (R:=R)
  obtain ⟨_,hd₂,p₂⟩ := c.folded (R:=R) h₂
  have hs : radius (shrink 388 X H) ≤ radius (shrink 370 X H) :=
    radius_mono (shrink_le d.hor.x_pos.le d.pos.le (by norm_num))
  have hu := (add_le_add (add_le_add (add_le_add hd₀ hd₁) hd₂)
    (v.log_pad f hb hb')).trans d.digits_bound
  exact Window.budget D c.room (shrink_pos _ _ d.pos).le d.start hs
    (half_pos (mul_pos d.hor.pos d.pos)).le d.insert p₀ p₁ p₂ hu d.prefix_cost d.plan.shared
    (d.price v f hb hb') (d.leakage v f hb hb' m)

end Singmaster.Transport.Schedule
end

end Src311

section Src312

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ μ X B Aq : ℝ}

theorem eventual_q (hA : 1 ≤ Aq) {C : ℝ} (hc : 0 < C) (M : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ q : ℕ, H/Aq ≤ q → M ≤ C*q := by
  have hp := zero_lt_one.trans_le hA
  filter_upwards [scale_ge M (div_pos hc hp)] with H h
  intro q hq
  apply h.trans
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hq hc.le

theorem available (p : Policy Gm a κ j B) (d : Horizon Gm a κ B (hi σ s j B) μ X)
    (hA : 1 ≤ Aq) :
    ∀ᶠ H : ℝ in atTop, Available Gm a κ j B (facility Gm (hi σ s j B)) μ X Aq
      (digits σ s Aq) H := by
  have hAq : 0 < Aq := zero_lt_one.trans_le hA
  let U := hi σ s j B
  let S := lo σ s B
  have hu : 0 < U := zero_lt_one.trans_le p.high.one
  have h₀ : 0 < headroom s S ^ 2 := pow_pos (exp_pos _) _
  have h₁ : 0 < headroom s U ^ 2 := pow_pos (exp_pos _) _
  let need := (2*Aq)*(2*(W₀ σ s:ℝ))^2
  filter_upwards [eventually_gt_atTop (0:ℝ),
    scale_ge U (exp_pos (-388*X)),
    scale_ge (feeRate Gm S * U) (exp_pos (-200*X)),
    scale_ge (2*X) d.pos,
    eventual_q hA h₀ need,
    eventual_q hA h₁ need,
    eventual_q hA (exp_pos (-X)) (2*W₀ σ s),
    d.storage]
    with H hH hsmall hearly hcut hq₀ hq₁ hq₂ hs
  have hw : U ≤ shrink 300 X H := hsmall.trans
    (shrink_le d.x_pos.le hH.le (by norm_num : (300:ℝ) ≤ 388))
  obtain ⟨m,hm,hm'⟩ := exists_level s hu hw
  obtain ⟨n,hn,hn'⟩ := exists_level s (shrink_pos 388 X hH) (d.start hH)
  have hW := hm'.trans (mul_le_mul_of_nonneg_right (ratio_le s) (shrink_pos 300 X hH).le)
  have hZ := hn'.trans (mul_le_mul_of_nonneg_right (ratio_le s) (mul_pos d.pos hH).le)
  have hZ' := hZ.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hH.le d.small) (by norm_num))
  have hU : U ≤ H := hw.trans (shrink_le_self d.x_pos.le hH.le (by norm_num))
  intro P ha hq hq' b hb hb' R D I _ _ _ _ _ ℓ hl hcop hlog
  have pp : Policy Gm P.a κ j B := ha ▸ p
  have dd : Horizon Gm P.a κ B U μ X := ha ▸ d
  have pos : Position Gm P κ μ X B Aq H (level s U m)
      (level s (shrink 388 X H) n) j n :=
    ⟨pp,dd,hH,hq',hU,hearly,hm,hW,hn,hZ,by linarith only [hcut],tail_steps d.x hH hZ'⟩
  have hmesh : Thin P (exp (-X)) := by
    have hn' : exp (-X) ≤ 3 * headroom s U := by linarith only [d.floor,exp_pos (-X)]
    exact ⟨exp_pos _,hn'.trans pp.high.small,
      (mul_le_mul_of_nonneg_left hn' (by positivity)).trans pp.high.thin,hq₂ P.q hq⟩
  have cq : 2*H ≤ 2*Aq*P.q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hAq).mp hq) (by norm_num)
  have c₀ : level s S j ≤ 2*Aq*P.q :=
    (hU.trans (show H ≤ 2*H by linarith only [hH])).trans cq
  have c₁ : level s U m ≤ 2*Aq*P.q :=
    (hW.trans (mul_le_mul_of_nonneg_left
      (shrink_le_self d.x_pos.le hH.le (by norm_num)) (by norm_num))).trans cq
  have hc : 0 < 2*Aq := by positivity
  exact commit pos (hs _ hm I ℓ hl hcop hlog) hmesh hb hb'
    (Account.make pp.room le_rfl le_rfl (exp_pos _).le hc c₀ (hq₀ _ hq))
    (Account.make pp.high le_rfl le_rfl (exp_pos _).le hc c₁ (hq₁ _ hq))
    (Account.make pp.high hsmall (exp_pos _).le d.floor hc (hZ'.trans cq) (hq₁ _ hq))
    R D

theorem ready (Gm : Geometry σ s) {a κ : ℝ} {j : ℕ} (ha : 0 < a) (_ha' : a ≤ 1/4)
    (hk : 0 < κ) (hj : 2*(κ+1) ≤ ratio s ^ j * lambda σ s) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ Ready Gm a κ j B C := by
  filter_upwards [policy Gm ha hk hj] with B hB
  refine ⟨facility Gm (hi σ s j B),facility_pos _ _,?_⟩
  intro μ hp hu
  filter_upwards [horizon Gm a κ B (hi σ s j B) hp hu] with X hx
  intro Aq hA
  exact ⟨digits σ s Aq,digits_pos σ s hA,available hB hx hA⟩

end Singmaster.Transport.Schedule
end

end Src312

section Src313

noncomputable section
namespace Singmaster.Roots.Timing
open Filter Real Graph Transport Probes

variable {s q t j : ℕ} {ρ γ a κ B τ C : ℝ} [NeZero s]

def rangeG (s j : ℕ) : ℝ := 2*Schedule.ratio s^j
def gain (s : ℕ) (a : ℝ) : ℝ := a/cap s * Schedule.lambda (Fin 4) s / 4
def breadth (s j : ℕ) (τ : ℝ) : ℝ :=
  OAI.NumberTheory.Transcendence.Tensor.Flat.width (Price.sites (1/100) (rangeG s j) τ)
def surcharge (s q t j : ℕ) (τ : ℝ) : ℝ := 1+300*(breadth s j τ+1)/(zeta q t/2)

structure First (s q t j : ℕ) (ρ γ a κ B τ C : ℝ) [NeZero s]
    (Gm : Geometry (Fin 4) s) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hρ : 0 < ρ
  small : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1
  cal : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a
  hB : 0 < B
  hκ : 0 < κ
  hτ : 0 < τ
  hC : 0 < C
  hW : 2*(W₀ (Fin 4) s:ℝ) ≤ B
  ready : Schedule.Ready Gm a κ j B C
  loss : ∀ n : ℕ, 0 < n → Cuts.Loss n (a/cap s)
    (Schedule.lambda (Fin 4) s*B) (κ*B) (volume n B) (gain s a)
  scales : ∀ n : ℕ, 0 < n → Price.Scales (1/100) (rangeG s j) τ n (volume n B)
    (gain s a) (surcharge s q t j τ) (log (dimCap (Fin 4) s a))

theorem rangeG_pos (s j : ℕ) [NeZero s] : 0 < rangeG s j :=
  mul_pos (by norm_num) (pow_pos (zero_lt_one.trans (Schedule.ratio_gt s)) _)

theorem breadth_pos (s j : ℕ) [NeZero s] (hτ : 0 < τ) : 0 < breadth s j τ :=
  Price.width_sites_pos (by norm_num) (rangeG_pos s j).le hτ.le

theorem surcharge_one (s q t j : ℕ) [NeZero s] (hτ : 0 < τ) :
    1 ≤ surcharge s q t j τ := by
  have := breadth_pos s j hτ
  have := zeta_pos q t
  unfold surcharge
  exact le_add_of_nonneg_right (by positivity)

theorem gain_pos (s : ℕ) [NeZero s] (ha : 0 < a) : 0 < gain s a :=
  div_pos (mul_pos (div_pos ha (cap_pos s)) (Schedule.lambda_pos _ _)) (by norm_num)

theorem dimCap_log (s : ℕ) [NeZero s] (ha : 0 < a) (ha' : a ≤ 1/4) :
    0 ≤ log (dimCap (Fin 4) s a) := by
  apply log_nonneg
  exact one_le_pow₀ ((one_le_div ha).mpr (by linarith only [cap_pos s,ha']))

theorem lambda_slack (s : ℕ) [NeZero s] (ha : 0 < a) (ha' : a ≤ 1/4) :
    a/cap s * Schedule.lambda (Fin 4) s ≤ 4 := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s)
  have hW : (1:ℝ) ≤ W₀ (Fin 4) s := by
    exact_mod_cast (slot_card_pos : 1 ≤ W₀ (Fin 4) s)
  have hc : 1 ≤ cap s := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs)
  have hl : Schedule.lambda (Fin 4) s ≤ 1 := by
    unfold Schedule.lambda
    exact div_le_self (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hs) hW)
  exact (mul_le_of_le_one_right (div_pos ha (cap_pos s)).le hl).trans
    ((div_le_self ha.le hc).trans (by linarith only [ha']))

theorem slope_choice (s : ℕ) [NeZero s] (ha : 0 < a) :
    ∃ (κ : ℝ) (j : ℕ), 0 < κ ∧ 10000 ≤ a/cap s*κ ∧
      2*(κ+1) ≤ Schedule.ratio s ^ j * Schedule.lambda (Fin 4) s := by
  let κ := (10000:ℝ)/(a/cap s)
  have h := div_pos ha (cap_pos s)
  have hk : 0 < κ := div_pos (by norm_num) h
  have hl := Schedule.lambda_pos (Fin 4) s
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*(κ+1)/Schedule.lambda (Fin 4) s)
    (Schedule.ratio_gt s)
  exact ⟨κ,j,hk,(div_le_iff₀' h).mp le_rfl,((div_lt_iff₀ hl).mp hj).le⟩

theorem first_of_scale
    (h : WittScale s q) (ht : 2*(200*q) ≤ t)
    (hl : 2*cost (wElimCost s q) < t)
    (hρ : 0 < ρ) (hr : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1)
    (hc : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a)
    (Gm : Geometry (Fin 4) s) :
    ∃ j κ B τ C, First s q t j ρ γ a κ B τ C Gm := by
  have ha := hc.aperture_pos
  have ha' := hc.aperture_le
  obtain ⟨κ,j,hκ,hβ,hj⟩ := slope_choice s ha
  have hg := gain_pos s ha
  obtain ⟨τ,hτ,hτ'⟩ := Price.pick_scales (by norm_num : (0:ℝ)<1/100) (by norm_num)
    (rangeG_pos s j) hg (dimCap_log s ha ha')
  have htransport := Schedule.ready Gm ha ha' hκ hj
  have hprice := hτ' _ (surcharge_one s q t j hτ)
  have hwin := (eventually_ge_atTop (2*(W₀ (Fin 4) s:ℝ))).and
    ((eventually_ge_atTop (3/gain s a)).and (eventually_gt_atTop 0))
  obtain ⟨B,⟨C,hC,hrdy⟩,hp,hW,hB',hB⟩ := (htransport.and (hprice.and hwin)).exists
  refine ⟨j,κ,B,τ,C,h,ht,hl,hρ,hr,hc,hB,hκ,hτ,hC,hW,hrdy,?_,hp⟩
  intro n _
  exact Cuts.loss (div_pos ha (cap_pos s)) (Schedule.lambda_pos _ _) (lambda_slack s ha ha')
    hβ hB.le (Nat.cast_nonneg _) ((div_le_iff₀' hg).mp hB')

theorem calibrated_small (U : ℝ) (hu : 0 ≤ U) :
    ∃ ρ γ a, 0 < ρ ∧ 40*ρ*U ≤ 1 ∧ Calibration U ρ γ a := by
  let ρ := 1/(40*(U+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,_,_,hρ,?_,calibrated hu hρ⟩
  rw [mul_comm 40,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (by linarith : 40*U ≤ 40*(U+1)) hρ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))

theorem first : ∃ s q t j ρ γ a κ B τ C, ∃ (_ : NeZero s) (Gm : Geometry (Fin 4) s),
    First s q t j ρ γ a κ B τ C Gm := by
  obtain ⟨s,q,h⟩ := exists_witt_scale
  have hs := h q le_rfl
  let : NeZero s := ⟨by have := hs.hs;omega⟩
  let t := 2*(200*q)+2*cost (wElimCost s q)+1
  obtain ⟨Gm⟩ := exists_geometry (Fin 4) s
  obtain ⟨ρ,γ,a,hρ,hr,hc⟩ := calibrated_small (budget (D₀ q t) (wProbeCost s q t))
    (by unfold budget; positivity)
  obtain ⟨j,κ,B,τ,C,hf⟩ := first_of_scale (t:=t) hs (by unfold t;omega)
    (by unfold t;omega) hρ hr hc Gm
  exact ⟨s,q,t,j,ρ,γ,a,κ,B,τ,C,inferInstance,Gm,hf⟩

namespace First
variable {Gm : Geometry (Fin 4) s} (z : First s q t j ρ γ a κ B τ C Gm)
include z

theorem fixed {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) (hη' : η ≤ 1/4)
    (hηt : η*t ≤ 1/16) : Fixed s q t k Gm.c₀ η ρ γ a B :=
  ⟨z.scale,z.ht,z.large,hk,Gm.basis.pos,hη,hη',hηt,z.hρ,z.small,z.cal,z.hB⟩

theorem wide : 0 < breadth s j τ := breadth_pos s j z.hτ
theorem gain_pos : 0 < gain s a := Timing.gain_pos s z.cal.aperture_pos

end First
end Singmaster.Roots.Timing
end

end Src313

section Src314

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

structure Gear (s : ℕ) (a κ B : ℝ) where
  ω : ℝ
  ε : ℝ
  δ : ℝ
  M : ℕ
  C : ℕ
  a_pos : 0 < a
  a_small : a ≤ 1/4
  omega_pos : 0 < ω
  omega_le : ω ≤ 1
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  delta_pos : 0 < δ
  M_pos : 1 ≤ M
  C_pos : 0 < C
  thin : 4*W₀ (Fin 4) s*ω ≤ a
  wide : 8*((Newton.cost s:ℝ)+1)*s^2 ≤ ω^2*C
  bad : 3 ≤ δ*(M+1)
  good : Journey.bound s a ω ε δ ≤ exp (-κ*B)/2

namespace Gear

theorem exists_gear [NeZero s] (κ B : ℝ) (ha : 0 < a) (ha' : a ≤ 1/4) :
    Nonempty (Gear s a κ B) := by
  let V := (W₀ (Fin 4) s:ℝ)
  let L := Journey.bound s a 1 1 1
  have hV : 0 < V := Nat.cast_pos.mpr slot_card_pos
  have hL : 0 < L := by
    have := cap_pos s
    unfold L Journey.bound Grid.rate Graph.loss dimCap
    positivity
  let e := min 1 (min (a/(4*V)) ((exp (-κ*B)/2)/L))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := min_le_left _ _
  let R := 8*((Newton.cost s:ℝ)+1)*s^2
  refine ⟨⟨e,e,e,⌈3/e⌉₊,⌈R/e^2⌉₊+1,ha,ha',he,he',he,
    he',he,Nat.ceil_pos.mpr (by positivity),Nat.succ_pos _,?_,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 4*V by positivity)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm (e^2)]
    exact (div_le_iff₀ (by positivity : 0 < e^2)).mp
      ((Nat.le_ceil (R/e^2)).trans (by simp))
  · exact (div_le_iff₀' he).mp ((Nat.le_ceil _).trans (by simp))
  · have h : e ≤ (exp (-κ*B)/2)/L := (min_le_right _ _).trans (min_le_right _ _)
    refine le_trans ?_ ((le_div_iff₀ hL).mp h)
    unfold L Journey.bound Grid.rate Graph.loss
    exact le_of_eq (by ring)

variable (g : Gear s a κ B)

def spread (c₀ : ℕ) : ℝ := 5+2*(g.C:ℝ)+g.M+c₀
def steps (s : ℕ) : ℝ := 20*(Newton.cost s:ℝ)+4
def slope (Aq : ℝ) : ℝ := (1+2*(g.C:ℝ)^2)*((g.M:ℝ)+1)+4*((g.C:ℝ)+Aq)

theorem steps_pos (s : ℕ) : 0 < steps s := by unfold steps; positivity

theorem spread_pos (c₀ : ℕ) : 1 ≤ g.spread c₀ := by
  unfold spread
  linarith only [Nat.cast_nonneg (α:=ℝ) g.C,Nat.cast_nonneg (α:=ℝ) g.M,
    Nat.cast_nonneg (α:=ℝ) c₀]

theorem slope_pos (hAq : 1 ≤ Aq) : 0 < g.slope Aq := by
  unfold slope
  have h := zero_lt_one.trans_le hAq
  positivity

def m {ι : Type} (D : Plan ι k) (i : Fin 4) := g.C*width D i
def E {ι : Type} (s : ℕ) (D : Plan ι k) (i : Fin 4) := (Newton.cost s+1)*width D i
def ν (Q : ℕ) : ℕ := ⌊g.ω*(Q:ℝ)⌋₊
def Z (η H : ℝ) : ℝ := 4*η*H
def Z' (X H : ℝ) : ℝ := exp (-388*X)*H

structure Fits (k c₀ n : ℕ) (γ μ η Aq C' H : ℝ) : Prop where
  light : 1/(k:ℝ) ≤ μ/4
  thin : 4*steps s*η ≤ μ/4
  cheap : 3456*(g.C:ℝ)*η ≤ γ/1000
  phase : exp (-9*(volume n B)) ≤ g.ε*g.ω/2
  sim : low (volume n B) + (4/η)*((k:ℝ)+1)*(2*s-1:ℕ)*high (volume n B) ≤ exp (-388*(volume n B))
  residue : ((2*s-1:ℕ):ℝ)*high (volume n B) ≤ exp (-388*(volume n B))
  height : (2*(((Newton.cost s)):ℝ)+5)*(g.spread c₀+1)*low (volume n B) ≤ exp (-388*(volume n B))
  smaller : exp (-388*(volume n B)) ≤ η
  entry : steps s*exp (-388*(volume n B)) ≤ exp (-380*(volume n B))
  travel : 8*(3+108*(g.C:ℝ))*exp (-388*(volume n B)) ≤ exp (-200*(volume n B))
  digit : log (1+(k:ℝ)) ≤ low (volume n B)*H
  large : ∀ Q : ℕ, H/Aq ≤ Q → ((W₀ (Fin 4) s):ℝ) ≤ g.ω*Q ∧ 2 ≤ g.ε*g.ω*Q
  format : g.slope Aq ≤ C'

structure Ready [NeZero s] (Gm : Geometry (Fin 4) s)
    {n k : ℕ} (D : Plan (Fin (count (volume n B))) k) (γ μ η C' : ℝ) : Prop where
  nm : ∀ i, 0 < (g.m D) i
  pos : 0 < (g.ν (channels γ n (top D.L)))
  drive : Drive s (channels γ n (top D.L)) (E s D) (g.m D) (g.ν (channels γ n (top D.L))) g.M a g.ω g.ε g.δ
  eps : ((bits (volume n B) (top D.L)):ℝ) ≤ g.ε*(g.ν (channels γ n (top D.L)))
  limit : (bits (volume n B) (top D.L)) ≤ (g.ν (channels γ n (top D.L)))
  baseDegree : ∀ A, Plan.Signs A → ∀ i r, MvPolynomial.degreeOf r
      ((D.baseChannel A s).R i) ≤ (E s D) (axis i r)
  auxDegree : ∀ A, Plan.Signs A → ∀ j i r, MvPolynomial.degreeOf r
      ((D.auxChannel j A s).R i) ≤ (E s D) (axis i r)
  baseCeil : Ceiling D (g.m D) (g.ν (channels γ n (top D.L))) (Z η D.L)
  auxCeil : Ceiling D (g.m D) (g.ν (channels γ n (top D.L))) (Z' (volume n B) D.L)
  baseCap : ∀ i, D.trueCap i s ≤ exp (Z η D.L)
  auxCap : ∀ j i, D.auxCap j i s ≤ exp (Z' (volume n B) D.L)
  baseCost : expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z η D.L) 0 ≤ γ/1000*(channels γ n (top D.L))*D.L
  auxCost : ∀ j, expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z' (volume n B) D.L) (2*(Z' (volume n B) D.L)+(bits (volume n B) (top D.L))*log (D.ℓ j)) ≤ exp (-200*(volume n B))*(channels γ n (top D.L))*D.L
  masks : ∀ A, Plan.Signs A → Masks s D.ℓ
      (Relay.masks (m:=(g.m D)) (ν:=(g.ν (channels γ n (top D.L)))) (M:=g.M) s Gm.c₀ (D.baseChannel A s))
      (fun j => Relay.masks s Gm.c₀ (D.auxChannel j A s))
      (μ*D.L/2) (radius (exp (-380*(volume n B))*D.L))
  slots : log (Fintype.card (Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M)) ≤ C'*D.L

end Gear
end Singmaster.Roots.Timing
end

end Src314

section Src315

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

theorem sim_decay (s k : ℕ) (η : ℝ) :
    ∀ᶠ y : ℝ in atTop,
      low y+(4/η)*((k:ℝ)+1)*(2*s-1:ℕ)*high y ≤ exp (-388*y) := by
  let A := (4/η)*((k:ℝ)+1)*((2*s-1:ℕ):ℝ)
  filter_upwards [exp_absorb (by norm_num : (-399:ℝ) < -388) (1+A),
    eventually_gt_atTop 0] with y hy hy'
  refine LE.le.trans ?_ hy
  rw [add_mul,one_mul]
  exact add_le_add_left (low_lt_high hy').le _

theorem admits (c₀ : ℕ) (hB : 0 < B) (hγ : 0 < γ) (hμ : 0 < μ) :
    ∀ᶠ k : ℕ in atTop, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∀ᶠ n : ℕ in atTop, ∀ Aq : ℝ, 1 ≤ Aq → ∃ C' : ℝ, 0 < C' ∧
      ∀ᶠ H : ℝ in atTop, g.Fits k c₀ n γ μ η Aq C' H := by
  have hμ' := div_pos hμ (show (0:ℝ)<4 by norm_num)
  have hs := steps_pos s
  have hC : (0:ℝ)<g.C := Nat.cast_pos.mpr g.C_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(μ/4))),
    eventually_gt_atTop (0:ℕ)] with k hk hk'
  have hk₁ : 1/(k:ℝ) ≤ μ/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<k),mul_comm]
    exact (div_le_iff₀ hμ').mp hk
  refine ⟨min (μ/4/(4*steps s)) (γ/1000/(3456*g.C)),by positivity,?_⟩
  intro η hη hη'
  have ht := (le_div_iff₀' (by positivity : 0 < 4*steps s)).mp (le_min_iff.mp hη').1
  have hc := (le_div_iff₀' (by positivity : (0:ℝ) < 3456*g.C)).mp (le_min_iff.mp hη').2
  have hv := volume_atTop hB
  have hw := g.omega_pos
  have he := mul_pos g.eps_pos hw
  filter_upwards [
    hv.eventually (exp_shrinks (by norm_num : (-9:ℝ)<0) (div_pos he (by norm_num : (0:ℝ)<2)) 1),
    hv.eventually (sim_decay s k η),
    hv.eventually (exp_absorb (by norm_num : (-399:ℝ)< -388) (2*s-1:ℕ)),
    hv.eventually (exp_absorb (by norm_num : (-400:ℝ)< -388) ((2*(((Newton.cost s)):ℝ)+5)*(g.spread c₀+1))),
    hv.eventually (exp_shrinks (by norm_num : (-388:ℝ)<0) hη 1),
    hv.eventually (exp_absorb (by norm_num : (-388:ℝ)< -380) (steps s)),
    hv.eventually (exp_absorb (by norm_num : (-388:ℝ)< -200) (8*(3+108*(g.C:ℝ))))]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro Aq hAq
  have ha := zero_lt_one.trans_le hAq
  refine ⟨g.slope Aq,g.slope_pos hAq,?_⟩
  filter_upwards [eventually_ge_atTop (log (1+(k:ℝ))/low (volume n B)),
    eventually_ge_atTop ((W₀ (Fin 4) s)/g.ω*Aq),eventually_ge_atTop (2/(g.ε*g.ω)*Aq)] with H hd hn hp
  rw [one_mul] at h₁ h₅
  refine ⟨hk₁,ht,hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇,(div_le_iff₀' (low_pos _)).mp hd,?_,le_rfl⟩
  intro Q hQ
  exact ⟨(div_le_iff₀' hw).mp (((le_div_iff₀ ha).mpr hn).trans hQ),
    (div_le_iff₀' he).mp (((le_div_iff₀ ha).mpr hp).trans hQ)⟩

end Gear
end Singmaster.Roots.Timing
end

end Src315

section Src316

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

theorem m_pos (i : Fin 4) : 0 < (g.m D) i :=
  Nat.mul_pos g.C_pos (width_pos D i)

theorem E_pos (i : Fin 4) : 0 < (E s D) i :=
  Nat.mul_pos (Nat.succ_pos _) (width_pos D i)

theorem nu_le (Q : ℕ) : (g.ν Q:ℝ) ≤ g.ω*Q :=
  Nat.floor_le (mul_nonneg g.omega_pos.le (Nat.cast_nonneg _))

theorem nu_le_Q (Q : ℕ) : (g.ν Q:ℝ) ≤ Q :=
  (g.nu_le Q).trans (mul_le_of_le_one_left (by positivity) g.omega_le)

theorem mass (Q : ℕ) (i : Fin 4) :
    ((g.m D) i:ℝ)*g.ν Q ≤ g.C*(Q:ℝ)*width D i := by
  unfold m
  rw [Nat.cast_mul,mul_right_comm (g.C:ℝ) (Q:ℝ)]
  exact mul_le_mul_of_nonneg_left (g.nu_le_Q Q) (by positivity)

theorem throughput {Q : ℕ} (hQ : 2 ≤ g.ω*Q) (i : Fin 4) :
    (E s D) i*(degreeCap s Q:ℝ) ≤ g.ω*((g.m D) i*g.ν Q) := by
  have h₁ := floor_half hQ
  change g.ω*Q/2 ≤ (g.ν Q:ℝ) at h₁
  unfold E degreeCap m
  push_cast
  calc
    _ = (8*((Newton.cost s:ℝ)+1)*s^2)*(width D i*Q/2) := by ring
    _ ≤ (g.ω^2*g.C)*(width D i*Q/2) := mul_le_mul_of_nonneg_right g.wide (by positivity)
    _ = g.ω*(g.C*width D i*(g.ω*Q/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) g.omega_pos.le

include u h

theorem scale_lower : ((W₀ (Fin 4) s):ℝ) ≤ g.ω*(channels γ n (top D.L)) ∧ 2 ≤ g.ε*g.ω*(channels γ n (top D.L)) :=
  h.large _ u.clock.lower

theorem size_lower : 2 ≤ g.ω*(channels γ n (top D.L)) := by
  refine (g.scale_lower u h).2.trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg g.omega_pos.le (by positivity)) g.eps_le

theorem phase_width : 1 ≤ g.ε*(g.ν (channels γ n (top D.L))) := by
  have h₁ := mul_le_mul_of_nonneg_left (floor_half (g.size_lower u h)) g.eps_pos.le
  unfold ν
  linarith only [h₁,(g.scale_lower u h).2]

theorem precision_bound : ((bits (volume n B) (top D.L)):ℝ) ≤ g.ε*(g.ν (channels γ n (top D.L))) := by
  have h₁ := mul_le_mul_of_nonneg_left (floor_half (g.size_lower u h)) g.eps_pos.le
  refine u.clock.bmax.trans ?_
  unfold ν
  linarith only [h₁,mul_le_mul_of_nonneg_right h.phase (Nat.cast_nonneg (α:=ℝ) (channels γ n (top D.L)))]

theorem precision_le : (bits (volume n B) (top D.L)) ≤ (g.ν (channels γ n (top D.L))) := by
  exact_mod_cast (g.precision_bound u h).trans (mul_le_of_le_one_left (by positivity) g.eps_le)

theorem nu_pos : 0 < (g.ν (channels γ n (top D.L))) := u.clock.bpos.trans_le (g.precision_le u h)

theorem drive : Drive s (channels γ n (top D.L)) (E s D) (g.m D) (g.ν (channels γ n (top D.L))) g.M a g.ω g.ε g.δ :=
  ⟨fun i => ⟨E_pos i,g.a_pos,g.a_small,lt_of_lt_of_le (by decide) u.Qpos,
    g.omega_pos.le,g.thin,(g.scale_lower u h).1,g.nu_le _,g.throughput (g.size_lower u h) i⟩,
    u.clock.many,g.bad,g.phase_width u h⟩

end Gear
end Singmaster.Roots.Timing
end

end Src316

section Src317

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

def gap (c₀ : ℕ) (K : ℕ) := g.spread c₀ + log (2*K)

include u

theorem K_one : (1:ℝ) ≤ D.K := by
  have hK : 1200 ≤ D.K := u.window.shape.long.trans (u.window.shape.first 1)
  exact_mod_cast (show 1 ≤ D.K by omega)

theorem K_log : 1 ≤ log (2*D.K) := by
  have hK : 1200 ≤ D.K := u.window.shape.long.trans (u.window.shape.first 1)
  have hK' : (1200:ℝ) ≤ D.K := by exact_mod_cast hK
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2^2)
    (by linarith only [hK'] : (2:ℝ)^2 ≤ 2*D.K)
  rw [log_pow,Nat.cast_ofNat] at h₁
  linarith only [h₁,Real.log_two_gt_d9]

theorem K_le_low : (D.K:ℝ) ≤ low (volume n B) * D.L :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (K_log u)).trans u.window.small

theorem K_le_H : (D.K:ℝ) ≤ D.L :=
  (K_le_low u).trans (mul_le_of_le_one_left u.Hpos.le
    (u.bulk.eps.trans (u.bulk.fixed.hη'.trans (by norm_num))))

theorem U_le_K (i : Fin 2) : D.U i ≤ D.K := by
  refine (u.window.shape.extra_le i).trans ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact u.window.sorted.le
  · exact le_rfl

theorem width_le_K (i : Fin 4) : (width D i:ℝ) ≤ D.K := by
  revert i
  apply at_all
  · intro i; rw [width,pick_first];exact_mod_cast U_le_K u i
  · intro i; rw [width,pick_second,Nat.cast_one];exact K_one u

theorem gap_pos : 1 ≤ (g.gap c₀ D.K) :=
  (g.spread_pos _).trans (le_add_of_nonneg_right (zero_le_one.trans (K_log u)))

theorem gap_mul : (g.gap c₀ D.K) * D.K ≤ (g.spread c₀+1)*D.friction := by
  have h₁ : (D.K:ℝ) ≤ D.friction := le_mul_of_one_le_right (by positivity) (K_log u)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (g.spread_pos c₀))
  rw [gap,add_mul,add_mul,one_mul]
  rw [mul_comm (log _) _,← Plan.friction]
  exact add_le_add_left h₂ _

theorem size : Graph.Array.Size (g.m D) g.M c₀ (exp (g.gap c₀ D.K)) := by
  have hK := K_one u
  have hK' := zero_lt_one.trans_le hK
  have h : g.spread c₀ * D.K ≤ exp (g.gap c₀ D.K) := by
    rw [gap,exp_add,exp_log (by positivity)]
    exact mul_le_mul (by linarith only [add_one_le_exp (g.spread c₀)])
      (by linarith only [hK]) hK'.le (exp_pos _).le
  have h' := (le_mul_of_one_le_right (zero_le_one.trans (g.spread_pos c₀)) hK).trans h
  have hC := Nat.cast_nonneg (α:=ℝ) g.C
  have hM := Nat.cast_nonneg (α:=ℝ) g.M
  have hc := Nat.cast_nonneg (α:=ℝ) c₀
  unfold spread at h h'
  refine ⟨by linarith only [h',hC,hM,hc],by linarith only [h',hC,hM],
    by linarith only [h',hC,hc],?_⟩
  intro i
  rw [m,Nat.cast_mul]
  linarith only [h,hK,mul_le_mul_of_nonneg_left (width_le_K u i) hC,
    mul_nonneg hM hK'.le,mul_nonneg hc hK'.le]

include h

omit h in
theorem aux_thin : low (volume n B) * D.L ≤ (Z' (volume n B) D.L) := by
  have hX := u.bulk.hX
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hX])) u.Hpos.le

theorem aux_lt_base : (Z' (volume n B) D.L) ≤ (Z η D.L) :=
  mul_le_mul_of_nonneg_right
    (h.smaller.trans (by linarith only [u.bulk.fixed.hη])) u.Hpos.le

theorem gap_degree : (((2*((Newton.cost s))*D.K:ℕ):ℝ)+5)*(g.gap c₀ D.K) ≤ (Z' (volume n B) D.L) := by
  have hK := K_one u
  have hc := Nat.cast_nonneg (α:=ℝ) ((Newton.cost s))
  push_cast
  calc
    _ ≤ (2*(((Newton.cost s)):ℝ)+5)*((g.gap c₀ D.K)*D.K) := by
      linarith only [mul_le_mul_of_nonneg_right hK (zero_le_one.trans (g.gap_pos u))]
    _ ≤ (2*(((Newton.cost s)):ℝ)+5)*((g.spread c₀+1)*D.friction) :=
      mul_le_mul_of_nonneg_left (g.gap_mul u) (by positivity)
    _ ≤ (2*(((Newton.cost s)):ℝ)+5)*((g.spread c₀+1)*(low (volume n B)*D.L)) := by
      have := g.spread_pos c₀
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left u.window.small (by linarith)) (by positivity)
    _ ≤ (Z' (volume n B) D.L) := by unfold Z'; linarith only [mul_le_mul_of_nonneg_right h.height u.Hpos.le]

theorem gap_width (i : Fin 4) : (g.gap c₀ D.K) * width D i ≤ 17 * (Z' (volume n B) D.L) := by
  have hK := width_le_K u i
  have hp := (zero_le_one.trans (g.spread_pos c₀))
  have h₁ := (mul_le_mul_of_nonneg_left hK (zero_le_one.trans (g.gap_pos u))).trans
    ((g.gap_mul u).trans (mul_le_mul_of_nonneg_left u.window.small (by positivity)))
  have h₂ : (g.spread c₀+1)*low (volume n B) ≤ exp (-388*(volume n B)) := by
    refine LE.le.trans ?_ h.height
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (low_pos _).le)
      (by linarith [Nat.cast_nonneg (α:=ℝ) ((Newton.cost s))])
  unfold Z'
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ u.Hpos.le,
    mul_nonneg (exp_pos (-388*(volume n B))).le u.Hpos.le]

theorem ceil {Y : ℝ} (hy : (Z' (volume n B) D.L) ≤ Y) : Ceiling D (g.m D) (g.ν (channels γ n (top D.L))) Y := by
  have h₀ := (mul_pos (exp_pos (-388*(volume n B))) u.Hpos).le
  apply ceiling_of_max D (g.nu_pos u h) (h₀.trans hy) (L:=(g.gap c₀ D.K))
  · intro i
    linarith only [(g.size u).slots i,Nat.cast_nonneg (α:=ℝ) ((g.m D) i)]
  · intro i
    exact (g.gap_width u h i).trans (mul_le_mul_of_nonneg_left hy (by norm_num))

omit h in
theorem truth_cap (i : Fin 2) : D.trueCap i s ≤ exp (Z η D.L) := by
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le (D.true_size i s).scale.one)]
  exact (u.window.truth i).trans (mul_le_mul_of_nonneg_right
    (by linarith only [u.bulk.eps]) u.Hpos.le)

theorem auxiliary_cap (j : Fin (count (volume n B))) (i : Fin 2) :
    D.auxCap j i s ≤ exp (Z' (volume n B) D.L) := by
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le (D.aux_size j i s).scale.one)]
  refine (u.window.auxiliary j i).trans ?_
  have hη := u.bulk.fixed.hη
  rw [u.window.precision]
  unfold Z'
  have hm := mul_le_mul_of_nonneg_left (u.window.interval j).2
    (by positivity : 0 ≤ (4/η)*((k:ℝ)+1)*(2*s-1:ℕ))
  linarith only [hm,mul_le_mul_of_nonneg_right h.sim u.Hpos.le]

omit h in
theorem fee {Y W : ℝ} (hy : (Z' (volume n B) D.L) ≤ Y) :
    expense D (g.m D) (g.ν (channels γ n (top D.L))) Y W ≤ 8*(W+108*(g.C*(channels γ n (top D.L)):ℝ)*Y) :=
  expense_le D (by positivity) ((mul_pos (exp_pos _) u.Hpos).le.trans hy)
    (g.mass _) (fun i => (width_le_K u i).trans ((K_le_low u).trans ((aux_thin u).trans hy)))

theorem base_cost : expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z η D.L) 0 ≤ γ/1000*(channels γ n (top D.L))*D.L := by
  apply (g.fee u (g.aux_lt_base u h)).trans
  unfold Z
  linarith only [mul_le_mul_of_nonneg_right h.cheap
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (channels γ n (top D.L))) u.Hpos.le)]

omit h in
theorem high_le : high (volume n B) ≤ exp (-388*(volume n B)) :=
  exp_le_exp.mpr (by linarith only [u.bulk.hX])

theorem extra_cost (j : Fin (count (volume n B))) :
    2*(Z' (volume n B) D.L)+(bits (volume n B) (top D.L))*log (D.ℓ j) ≤ 3*(channels γ n (top D.L))*(Z' (volume n B) D.L) := by
  have hz : 0 ≤ (Z' (volume n B) D.L) := (mul_pos (exp_pos (-388*(volume n B))) u.Hpos).le
  have hq : (1:ℝ) ≤ (channels γ n (top D.L)) := by exact_mod_cast le_trans (by decide) u.Qpos
  have hl : log (D.ℓ j) ≤ (Z' (volume n B) D.L) := (u.window.interval _).2.trans
    (mul_le_mul_of_nonneg_right (high_le u) u.Hpos.le)
  have hb : ((bits (volume n B) (top D.L)):ℝ) ≤ (channels γ n (top D.L)) := (Nat.cast_le.mpr (g.precision_le u h)).trans (g.nu_le_Q _)
  linarith only [mul_le_mul hb hl (log_natCast_nonneg _) (Nat.cast_nonneg _),
    le_mul_of_one_le_left hz hq]

theorem aux_cost (j : Fin (count (volume n B))) :
    expense D (g.m D) (g.ν (channels γ n (top D.L))) (Z' (volume n B) D.L) (2*(Z' (volume n B) D.L)+(bits (volume n B) (top D.L))*log (D.ℓ j)) ≤ exp (-200*(volume n B))*(channels γ n (top D.L))*D.L := by
  apply (g.fee u le_rfl).trans
  have he := g.extra_cost u h j
  unfold Z' at *
  linarith only [he,mul_le_mul_of_nonneg_right h.travel
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (channels γ n (top D.L))) u.Hpos.le)]

end Gear
end Singmaster.Roots.Timing
end

end Src317
