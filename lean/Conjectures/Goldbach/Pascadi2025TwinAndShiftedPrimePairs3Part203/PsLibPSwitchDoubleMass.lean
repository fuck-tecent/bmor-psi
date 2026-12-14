import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSwitchDoubleArithmetic
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSwitchSkewSource
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchAdditive
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDoubleMass
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of DoubleMass.
section PartDoubleParams

namespace DistributionSwitch.Double
open Finset DistributionSwitch.Additive
noncomputable section

structure Params (a : ℕ) (G L H P D T : ℝ) (V : Finset Triple) : Prop where
  a_pos : 0 < a
  g_pos : 0 < G
  long : 1 ≤ L
  short : 1 ≤ H
  p_pos : 0 < P
  d_one : 1 ≤ D
  t_one : 1 ≤ T
  a_small : 8*(a:ℝ) ≤ G*L
  height : (a:ℝ)*H ≤ G*L
  width : P ≤ 16*H*L
  d_bound : 10^8*(a:ℝ)*P/L ≤ D
  tau : ∀ n : ℕ, (n:ℝ) ≤ 2048*G^2*D^2*L^4+16*L*H → (n.divisors.card:ℝ) ≤ T
  box : ∀ t ∈ V, TripleBox G L t
  cop : ∀ t ∈ V, t.2.1.Coprime t.2.2

variable {a : ℕ} {G L H P D T : ℝ} {V : Finset Triple}

namespace Params
variable (b : Params a G L H P D T V)
include b

theorem a_one : (1:ℝ) ≤ a := by exact_mod_cast b.a_pos

theorem short_upper : H ≤ G*L :=
  (le_mul_of_one_le_left (zero_le_one.trans b.short) b.a_one).trans b.height

theorem tau_left (n : ℕ) (hn : (n:ℝ) ≤ 16*L*H) : (n.divisors.card:ℝ) ≤ T :=
  b.tau n (hn.trans (le_add_of_nonneg_left (by positivity)))

theorem tau_right {t : Triple} (ht : t ∈ V) {d : ℕ} (hd : (d:ℝ) ≤ D)
    (n : ℕ) (hn : (n:ℝ) ≤ 512*((t.1*d:ℕ):ℝ)^2*L^4) :
    (n.divisors.card:ℝ) ≤ T := by
  apply b.tau
  have hL := b.long
  have hH := b.short
  refine hn.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  rw [Nat.cast_mul]
  calc
    _ ≤ 512*((2*G)*D)^2*L^4 := by
      have hG := b.g_pos
      have hD := b.d_one
      gcongr
      exact (b.box t ht).g₂
    _ = _ := by ring

theorem tau_a : (a.divisors.card:ℝ) ≤ T := by
  have hL := b.long
  have hH := b.short
  have hD := b.d_one
  have hG := b.g_pos
  apply b.tau
  have hGL : (a:ℝ) ≤ G*L := by linarith [b.a_small]
  calc
    _ ≤ (a:ℝ)^2 := by nlinarith [b.a_one]
    _ ≤ (G*L)^2 := by gcongr
    _ = G^2*1*L^2 := by ring
    _ ≤ 2048*G^2*D^2*L^4 := by
      have h₂ : G^2 ≤ 2048*G^2 := by nlinarith [sq_nonneg G]
      have h₃ : 1 ≤ D^2 := one_le_pow₀ hD
      have h₄ : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      exact mul_le_mul (mul_le_mul h₂ h₃ zero_le_one (by positivity)) h₄
        (by positivity) (by positivity)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem admissible {t : Triple} (ht : t ∈ V) {d : ℕ} (hd : 0 < d) :
    Admissible a (t.1*d) L (denom t d) t.2 := by
  have h := b.box t ht
  have hg := b.g_pos.trans_le h.g₁
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL := b.long
  have lo (i : ℕ) (hi : L ≤ 4*i) : a < t.1*d*i := by
    have hle : G*L ≤ 4*((t.1*d*i:ℕ):ℝ) := by
      push_cast
      calc
        _ ≤ ((t.1:ℝ)*d)*(4*i) := mul_le_mul
          (h.g₁.trans (le_mul_of_one_le_right hg.le hd')) hi (by positivity) (by positivity)
        _ = _ := by ring
    have hlt : (a:ℝ) < ((t.1*d*i:ℕ):ℝ) := by linarith [b.a_small,b.a_one]
    exact_mod_cast hlt
  exact ⟨rfl,b.cop _ ht,lo _ h.u₁,lo _ h.v₁,h.u₂,h.v₂⟩

theorem to_box_scale {t : Triple} (ht : t ∈ V) (hact : L ≤ 10^8*P) :
    BoxScale t.2.1 t.2.2 L H P := by
  have h := b.box t ht
  exact ⟨b.long,b.short,b.p_pos,b.width,h.u₁,h.u₂,h.v₂,by linarith [h.u₂,b.p_pos]⟩

theorem modulus_pos {t : Triple} (ht : t ∈ V) : 0 < t.1*t.2.1*t.2.2 := by
  have h := (b.admissible ht (d:=1) Nat.one_pos).ne
  simpa [denom] using Nat.pos_of_ne_zero h

theorem height_cap {t : Triple} (ht : t ∈ V) :
    (a:ℝ)*P / ((t.1*t.2.1*t.2.2:ℕ):ℝ) ≤ 256 := by
  have hm := b.modulus_pos ht
  have h := (b.box _ ht).den_lower b.long 1
  simp only [denom,mul_one,Nat.cast_one] at h
  have hL := b.long
  have hg := (b.box _ ht).g₁
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  calc
    _ ≤ (a:ℝ)*(16*H*L) := mul_le_mul_of_nonneg_left b.width (by positivity)
    _ = 16*((a:ℝ)*H)*L := by ring
    _ ≤ 16*(t.1*L)*L := by
      have hgl := b.height.trans (mul_le_mul_of_nonneg_right hg (by positivity))
      gcongr
    _ ≤ _ := by linarith

end Params
end
end DistributionSwitch.Double

end PartDoubleParams

section PartDoubleSupport

namespace DistributionSwitch.Double
open DistributionSwitch.Additive Finset
noncomputable section

def level (p : Triple) := p.1*p.2.1*p.2.2
def dsAt (a : ℕ) (P Y : ℝ) (p : Triple) := divisorsAt (level p) (a*P) Y

theorem denom_eq (p : Triple) (d : ℕ) : denom p d = level p*d := by
  unfold denom level
  ring

private theorem bound_pi_exp : 16*(8*Real.pi*Real.exp 10) ≤ 10^8 := by
  have he := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
  norm_num [Real.exp_one_pow] at he
  calc
    _ ≤ (16:ℝ)*(8*4*59049) := by have := Real.pi_lt_four.le; gcongr
    _ ≤ _ := by norm_num

namespace Params
variable {a : ℕ} {G L H P D T Y : ℝ} {V : Finset Triple} (b : Params a G L H P D T V)
include b

theorem guv {p : Triple} (ht : p ∈ V) : G*L^2 ≤ 16*(level p:ℝ) := by
  have h := (b.box _ ht).den_lower b.long 1
  rw [denom_eq,mul_one,Nat.cast_one,mul_one] at h
  exact (mul_le_mul_of_nonneg_right (b.box _ ht).g₁ (sq_nonneg _)).trans h

private theorem support_cap {k : ℝ} (hk : 0 ≤ k) (hy : (a:ℝ)*Y ≤ k*(G*L))
    {p : Triple} (ht : p ∈ V) {d : ℕ} (hd : d ∈ dsAt a P Y p) :
    0 < d ∧ (d:ℝ) ≤ 10^8*k*P/L := by
  have hL := b.long
  have hG := b.g_pos
  have hP := b.p_pos
  have hq : 0 < (level p : ℝ) := Nat.cast_pos.mpr (b.modulus_pos ht)
  obtain ⟨hd₁,hd₂⟩ := mem_divisorsAt.mp hd
  refine ⟨hd₁,hd₂.trans ?_⟩
  apply (div_le_div_iff₀ hq (by positivity : 0 < L)).mpr
  calc
    _ = (8*Real.pi*Real.exp 10)*P*((a:ℝ)*Y)*L := by ring
    _ ≤ (8*Real.pi*Real.exp 10)*P*(k*(G*L))*L := by gcongr
    _ = (8*Real.pi*Real.exp 10)*P*k*(G*L^2) := by ring
    _ ≤ (8*Real.pi*Real.exp 10)*P*k*(16*level p) :=
      mul_le_mul_of_nonneg_left (b.guv ht) (by positivity)
    _ = (16*(8*Real.pi*Real.exp 10))*k*P*level p := by ring
    _ ≤ _ := by gcongr; exact bound_pi_exp

theorem support_single (hy : (a:ℝ)*Y ≤ G*L)
    (p : Triple) (ht : p ∈ V) (d : ℕ) (hd : d ∈ dsAt a P Y p) :
    0 < d ∧ (d:ℝ) ≤ D ∧ (d:ℝ) ≤ 10^8*P/L := by
  have h := b.support_cap (k:=1) (by norm_num) (by simpa using hy) ht hd
  rw [mul_one] at h
  have hP := b.p_pos
  have hL := b.long
  have hh : 10^8*P/L ≤ 10^8*(a:ℝ)*P/L := by
    have h₀ : (10:ℝ)^8 ≤ 10^8*a := le_mul_of_one_le_right (by norm_num) b.a_one
    gcongr
  exact ⟨h.1,h.2.trans (hh.trans b.d_bound),h.2⟩

theorem support_double (hy : Y ≤ G*L)
    (p : Triple) (ht : p ∈ V) (d : ℕ) (hd : d ∈ dsAt a P Y p) :
    0 < d ∧ (d:ℝ) ≤ D ∧ (d:ℝ) ≤ 10^8*a*P/L := by
  have h := b.support_cap (k:=(a:ℝ)) (by positivity)
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)) ht hd
  exact ⟨h.1,h.2.trans b.d_bound,h.2⟩

theorem active_single (hy : (a:ℝ)*Y ≤ G*L)
    {p : Triple} (ht : p ∈ V) {d : ℕ} (hd : d ∈ dsAt a P Y p) :
    BoxScale p.2.1 p.2.2 L H P := by
  obtain ⟨hd₁,_,hd₂⟩ := b.support_single hy p ht d hd
  have hpos : (1:ℝ) ≤ d := by exact_mod_cast hd₁
  apply b.to_box_scale ht
  have hh := (le_div_iff₀ (zero_lt_one.trans_le b.long)).mp (hpos.trans hd₂)
  rwa [one_mul] at hh

end Params
end
end DistributionSwitch.Double

end PartDoubleSupport

section PartDoublePacket

open Finset

namespace DistributionSwitch.Double

private def packetSupport (s t : Finset ℤ) (u v : ℕ) (ℓ : ℤ) : Finset (ℤ × ℤ) :=
  (s ×ˢ t.erase 0).filter fun p => Additive.step u v p.1 p.2 = ℓ

private theorem mem_packetSupport {s t : Finset ℤ} {u v : ℕ} {ℓ : ℤ} {p : ℤ × ℤ} :
    p ∈ packetSupport s t u v ℓ ↔
      p.1 ∈ s ∧ p.2 ≠ 0 ∧ p.2 ∈ t ∧ (u : ℤ)*p.1 - (v : ℤ)*p.2 = ℓ := by
  unfold packetSupport
  rw [mem_filter, mem_product, mem_erase]
  simp only [Additive.step, and_assoc]

private theorem packet_norm_le {s t : Finset ℤ} {u v : ℕ} {H B : ℝ}
    {φ ψ : ℝ → ℂ} (α β : ℝ) (ℓ : ℤ) (hB : 0 ≤ B)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    ‖Additive.packet s t u v H α β φ ψ ℓ‖ ≤ (packetSupport s t u v ℓ).card * B^2 := by
  let f (p : ℤ × ℤ) :=
    (φ (p.1/H) * Additive.phase (p.1*α)) * (ψ (p.2/H) * Additive.phase (p.2*β))
  have he : Additive.packet s t u v H α β φ ψ ℓ =
      ∑ p ∈ packetSupport s t u v ℓ, f p := by
    simp only [Additive.packet, packetSupport, Finset.sum_filter, Finset.sum_product]
    apply sum_congr rfl
    intro h _
    by_cases h0 : (0 : ℤ) ∈ t
    · simpa only [f, Int.cast_zero, zero_div, hzero, zero_mul, mul_zero, ite_self, add_zero] using
        (sum_erase_add t
          (fun k => if Additive.step u v h k = ℓ then f (h,k) else 0) h0).symm
    · rw [Finset.erase_eq_of_notMem h0]
  rw [he]
  calc
    _ ≤ ∑ p ∈ packetSupport s t u v ℓ, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ packetSupport s t u v ℓ, B^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hh, _, hk, _⟩ := mem_packetSupport.mp hp
      simp only [f, norm_mul, Additive.norm_phase, mul_one, pow_two]
      exact mul_le_mul (hφ _ hh) (hψ _ hk) (norm_nonneg _) hB
    _ = _ := by simp

private theorem packetSupport_card {s t : Finset ℤ} {u v : ℕ} {H L : ℝ} {ℓ : ℤ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hv : L ≤ 4*(v : ℝ)) (hc : u.Coprime v)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) :
    ((packetSupport s t u v ℓ).card : ℝ) ≤ 96*(1+H/L) := by
  let S := packetSupport s t u v ℓ
  have hvpos : 0 < v := Nat.pos_of_ne_zero fun he => by simp only [he, Nat.cast_zero, mul_zero] at hv; linarith
  have hvne : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hvpos.ne'
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hS
    let f (p : ℤ × ℤ) := p.1 - p₀.1
    have hinj : Set.InjOn f S := by
      intro p hp q hq he
      change p.1 - p₀.1 = q.1 - p₀.1 at he
      have hh : p.1 = q.1 := sub_left_inj.mp he
      have hp' := (mem_packetSupport.mp hp).2.2.2
      have hq' := (mem_packetSupport.mp hq).2.2.2
      rw [hh] at hp'
      exact Prod.ext hh (mul_left_cancel₀ hvne (sub_right_inj.mp (hp'.trans hq'.symm)))
    have hd (p : ℤ × ℤ) (hp : p ∈ S) : (v : ℤ) ∣ f p := by
      have hz : (v : ℤ) ∣ (u : ℤ)*f p := by
        have h := (mem_packetSupport.mp hp).2.2.2
        have h₀ := (mem_packetSupport.mp hp₀).2.2.2
        refine ⟨p.2-p₀.2, ?_⟩
        dsimp only [f]
        linear_combination h - h₀
      have hz' := Int.natAbs_dvd_natAbs.mpr hz
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hz'
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_natCast] using hc.symm.dvd_mul_left.mp hz'
    have hvH : 8*H ≤ (v : ℝ)*(1+32*H/L) := by
      have HH : 0 < H := by positivity
      have HL : 0 < L := by positivity
      have haux : 8*H ≤ (v : ℝ)*(32*H/L) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ HL).2
        nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*H by positivity)]
      linarith only [haux, Nat.cast_nonneg (α := ℝ) v]
    have hsize (p : ℤ × ℤ) (hp : p ∈ S) : |(f p : ℝ)| ≤ (v : ℝ)*(1+32*H/L) := by
      rw [show (f p : ℝ) = (p.1 : ℝ) - (p₀.1 : ℝ) by simp [f]]
      have ht : |(p.1 : ℝ) - (p₀.1 : ℝ)| ≤ |(p.1 : ℝ)| + |(p₀.1 : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (p.1 : ℝ) (p₀.1 : ℝ)
      exact (show _ ≤ 8*H by
        linarith only [ht, hs _ (mem_packetSupport.mp hp).1, hs _ (mem_packetSupport.mp hp₀).1]).trans hvH
    have hcard := card_steps f hvpos (B := 1+32*H/L)
      (le_add_of_nonneg_right (by positivity)) hd hsize
    rw [card_image_of_injOn hinj] at hcard
    calc
      _ ≤ 3*(1+32*H/L) := hcard
      _ = 3+96*(H/L) := by ring
      _ ≤ 96+96*(H/L) := by gcongr; norm_num
      _ = _ := by ring
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

private theorem card_image_frequency {ι : Type*} (S : Finset ι) (f : ι → ℤ) {H : ℝ}
    (hH : 1 ≤ H) (hf : ∀ i ∈ S, |(f i : ℝ)| ≤ 4*H) : ((S.image f).card : ℝ) ≤ 9*H := by
  let J := S.filter fun i => f i ≠ 0
  have hsub : S.image f ⊆ insert 0 (J.image f) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    by_cases h : f i = 0
    · simp [h]
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩))
  have hcard : ((S.image f).card : ℝ) ≤ ((J.image f).card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  have hj := card_signed_bound (s := J) f (B := 4*H) (by positivity)
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hf i (mem_filter.mp hi).1)
  linarith only [hcard, hj, hH]

private theorem packetSupport_total {G L H T : ℝ} {V : Finset Triple} {s t : Finset ℤ}
    (ℓ : ℤ) (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (tau : ∀ n : ℕ, (n : ℝ) ≤ 16*L*H → (n.divisors.card : ℝ) ≤ T)
    (hb : ∀ p ∈ V, TripleBox G L p)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H) :
    (∑ p ∈ V, ((packetSupport s t p.2.1 p.2.2 ℓ).card : ℝ)) ≤ 72*G*H*L*T := by
  let I := V.sigma fun p => packetSupport s t p.2.1 p.2.2 ℓ
  let g (i : Σ _ : Triple, ℤ × ℤ) := i.1.1
  let u (i : Σ _ : Triple, ℤ × ℤ) := i.1.2.1
  let v (i : Σ _ : Triple, ℤ × ℤ) := i.1.2.2
  let h (i : Σ _ : Triple, ℤ × ℤ) := i.2.1
  let k (i : Σ _ : Triple, ℤ × ℤ) := i.2.2
  have hdata (i) (hi : i ∈ I) := mem_packetSupport.mp (mem_sigma.mp hi).2
  have hbox (i) (hi : i ∈ I) := hb i.1 (mem_sigma.mp hi).1
  have hgpos (i) (hi : i ∈ I) : 0 < g i := Nat.cast_pos.mp (hG.trans_le (hbox i hi).g₁)
  have hupos (i) (hi : i ∈ I) : 0 < u i := Nat.pos_of_ne_zero fun he => by
    have hu := (hbox i hi).u₁
    change i.1.2.1 = 0 at he
    simp only [he, Nat.cast_zero, mul_zero] at hu
    linarith
  have hvpos (i) (hi : i ∈ I) : 0 < v i := Nat.pos_of_ne_zero fun he => by
    have hv := (hbox i hi).v₁
    change i.1.2.2 = 0 at he
    simp only [he, Nat.cast_zero, mul_zero] at hv
    linarith
  calc
    _ = ∑ _i ∈ I, (1 : ℝ) := by simp [I]
    _ ≤ (2*G)*((4*L)*((9*H)*T)) := by
      apply by_image g _ (card_positive g (by positivity)
        (fun i hi => ⟨hgpos i hi, (hbox i hi).g₂⟩)) (by positivity)
      intro J hJI g₀ hg
      apply by_image u _ (card_positive u (by positivity)
        (fun i hi => ⟨hupos i (hJI hi), (hbox i (hJI hi)).u₂⟩)) (by positivity)
      intro K hKJ u₀ hu
      apply by_image h _ (card_image_frequency K h hH
        (fun i hi => hs _ (hdata i (hJI (hKJ hi))).1)) (by positivity)
      intro S hSK h₀ hh
      let D := (u₀ : ℤ)*h₀ - ℓ
      have hprod (i) (hi : i ∈ S) : D = (v i : ℤ)*k i := by
        have he := (hdata i (hJI (hKJ (hSK hi)))).2.2.2
        change (u i : ℤ)*h i - (v i : ℤ)*k i = ℓ at he
        rw [hu i (hSK hi), hh i hi] at he
        dsimp only [D]
        linarith only [he]
      have hCard : S.card = (S.image v).card := by
        symm
        apply card_image_of_injOn
        intro i hi j hj hv
        have hgi := (hg i (hKJ (hSK hi))).trans (hg j (hKJ (hSK hj))).symm
        have hui := (hu i (hSK hi)).trans (hu j (hSK hj)).symm
        have hhi := (hh i hi).trans (hh j hj).symm
        have hk : k i = k j := by
          have he := (hprod i hi).symm.trans (hprod j hj)
          rw [← hv] at he
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hvpos i (hJI (hKJ (hSK hi)))).ne') he
        change i.1.1 = j.1.1 at hgi
        change i.1.2.1 = j.1.2.1 at hui
        change i.1.2.2 = j.1.2.2 at hv
        change i.2.1 = j.2.1 at hhi
        change i.2.2 = j.2.2 at hk
        exact Sigma.ext (Prod.ext hgi (Prod.ext hui hv)) (heq_of_eq (Prod.ext hhi hk))
      simp only [sum_const, nsmul_eq_mul, mul_one, hCard]
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi⟩ := hS
        have hiI := hJI (hKJ (hSK hi))
        have hD : D ≠ 0 := (hprod i hi) ▸ mul_ne_zero
          (Nat.cast_ne_zero.mpr (hvpos i hiI).ne') (hdata i hiI).2.1
        apply (card_factors (s := S) v hD (fun j hj => ⟨k j, hprod j hj⟩)).trans
        apply tau
        rw [natAbs_cast, hprod i hi, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        calc
          _ ≤ (4*L)*(4*H) := mul_le_mul (hbox i hiI).v₂ (ht _ (hdata i hiI).2.2.1)
            (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [not_nonempty_iff_eq_empty.mp hS, image_empty, card_empty, Nat.cast_zero]
        positivity
    _ = _ := by ring

 
theorem packet_square {G L H B T : ℝ} {V : Finset Triple} {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (α β : ℝ) (ℓ : ℤ) (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (tau : ∀ n : ℕ, (n : ℝ) ≤ 16*L*H → (n.divisors.card : ℝ) ≤ T)
    (hb : ∀ p ∈ V, TripleBox G L p) (hc : ∀ p ∈ V, p.2.1.Coprime p.2.2)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    (∑ p ∈ V, ‖Additive.packet s t p.2.1 p.2.2 H α β φ ψ ℓ‖^2) ≤
      100000*T*B^4*(G*H*L*(1+H/L)) := by
  let n (p : Triple) : ℝ := (packetSupport s t p.2.1 p.2.2 ℓ).card
  have hn (p : Triple) (hp : p ∈ V) : n p ≤ 96*(1+H/L) :=
    packetSupport_card hL hH (hb p hp).v₁ (hc p hp) hs
  have htot : (∑ p ∈ V, n p) ≤ 72*G*H*L*T := packetSupport_total ℓ hG hL hH hT tau hb hs ht
  calc
    _ ≤ ∑ p ∈ V, n p * (96*(1+H/L)*B^4) := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ (n p * B^2)^2 := pow_le_pow_left₀ (norm_nonneg _) (packet_norm_le α β ℓ hB hφ hψ hzero) _
        _ = (n p)^2 * B^4 := by ring
        _ = n p * n p * B^4 := by rw [pow_two]
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact hn p hp
    _ = (∑ p ∈ V, n p) * (96*(1+H/L)*B^4) := by rw [Finset.sum_mul]
    _ ≤ (72*G*H*L*T) * (96*(1+H/L)*B^4) := mul_le_mul_of_nonneg_right htot (by positivity)
    _ = 6912*T*B^4*(G*H*L*(1+H/L)) := by ring
    _ ≤ _ := by gcongr; norm_num

end DistributionSwitch.Double

end PartDoublePacket

section PartDoubleOrdinary

open Finset Erdos287.DIMellin

namespace DistributionSwitch.Double

open DistributionSwitch.Additive

noncomputable def ordinaryBudget (G L H P B T : ℝ) : ℝ :=
  200000*T*B^4*(G*P*H*L*(1+H/L))

 
theorem ordinary_bound {a : ℕ} {G L H P D T B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (α β : ℝ) (b : Params a G L H P D T V) (hB : 0 ≤ B)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    (∑ p ∈ V, ∑ n ∈ frequencyWindow (a*P),
      ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2) ≤ ordinaryBudget G L H P B T := by
  let Q := (frequencyWindow ((a : ℝ)*P)).filter fun n => a ∣ n
  let F (p : Triple) (n : ℕ) :=
    ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2
  let C := 100000*T*B^4*(G*H*L*(1+H/L))
  have hP := b.p_pos
  have ha : 0 < (a : ℝ) := Nat.cast_pos.mpr b.a_pos
  have hL := b.long
  have hT := b.t_one
  have hH := b.short
  have hG := b.g_pos
  have hQ : (Q.card : ℝ) ≤ 2*P := by
    have hinj : Set.InjOn (fun n : ℕ => n/a) Q := by
      intro n hn n' hn' he
      change n/a = n'/a at he
      have hd := Nat.mul_div_cancel' (mem_filter.mp hn).2
      have hd' := Nat.mul_div_cancel' (mem_filter.mp hn').2
      rw [← hd, ← hd', he]
    rw [← card_image_of_injOn hinj]
    apply card_positive (fun n => n/a) (by positivity)
    intro n hn
    obtain ⟨hw, hd⟩ := mem_filter.mp hn
    have hn' := frequencyWindow_pos hw
    refine ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) b.a_pos, ?_⟩
    have hm : (a : ℝ)*((n/a : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = (n : ℝ) := hm
      _ ≤ 2*((a : ℝ)*P) := (frequencyWindow_bounds (by positivity) hw).2
      _ = _ := by ring
  have hsingle (n : ℕ) (hn : n ∈ Q) : (∑ p ∈ V, F p n) ≤ C := by
    have hd : a ∣ n := (mem_filter.mp hn).2
    calc
      _ ≤ ∑ p ∈ V, ‖packet s t p.2.1 p.2.2 H α β φ ψ ((n/a : ℕ) : ℤ)‖^2 := by
        apply sum_le_sum
        intro p _
        dsimp only [F]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [polarColumn_of_dvd hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (χ_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _)
      _ ≤ _ := packet_square α β ((n/a : ℕ) : ℤ) hG hL hH hB hT b.tau_left b.box b.cop
        hs ht hφ hψ hzero
  calc
    _ = ∑ p ∈ V, ∑ n ∈ Q, F p n := by
      apply sum_congr rfl
      intro p _
      rw [show Q = (frequencyWindow ((a : ℝ)*P)).filter (fun n => a ∣ n) by rfl, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hd : a ∣ n
      · simp only [ite_eq_left hd, F]
      · simp only [ite_eq_right hd, polarColumn_of_not_dvd hd, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    _ = ∑ n ∈ Q, ∑ p ∈ V, F p n := Finset.sum_comm
    _ ≤ ∑ _n ∈ Q, C := Finset.sum_le_sum hsingle
    _ = (Q.card : ℝ)*C := by simp
    _ ≤ (2*P)*C := mul_le_mul_of_nonneg_right hQ (by dsimp only [C]; positivity)
    _ = _ := by dsimp only [C, ordinaryBudget]; ring

end DistributionSwitch.Double

end PartDoubleOrdinary

section PartDoubleGeometric

namespace DistributionSwitch.Double
open DistributionSwitch.Additive Finset
noncomputable section

def geomWeight (a : ℕ) (s t : Finset ℤ) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) (p : Triple) (d : ℕ) : ℝ :=
  sumWeight (denom p d) a s t p.2.1 p.2.2 H P α β φ ψ ξ r

def geomSum (V : Finset Triple) (a : ℕ) (s t : Finset ℤ) (H P Y α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) : ℝ :=
  ∑ p ∈ V, ∑ d ∈ dsAt a P Y p, geomWeight a s t H P α β φ ψ ξ r p d / denom p d

variable {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
  {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

private theorem geom_nonneg (a : ℕ) (s t : Finset ℤ) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) (p : Triple) (d : ℕ) :
    0 ≤ geomWeight a s t H P α β φ ψ ξ r p d :=
  sumWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem geom_single (b : Params a G L H P D T V) (hy : (a:ℝ)*Y ≤ G*L)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) (r : ℝ) :
    geomSum V a s t H P Y α β φ ψ ξ r ≤
      singleTotalBudget G L H P D (scale A ξ r) ((peakCost B * scale A ξ r)^2) T := by
  refine sum_single (geomWeight a s t H P α β φ ψ ξ r) b.a_pos b.g_pos b.long b.short
    b.p_pos b.d_one (scale_one hA ξ r) b.t_one (sq_nonneg _) b.short_upper b.width
    b.tau_a b.box (b.support_single hy) (fun p _ d _ => geom_nonneg ..) ?_
  intro p ht d hd
  obtain ⟨hd₁,hd₂,_⟩ := b.support_single hy p ht d hd
  have hg : 0 < p.1 := Nat.cast_pos.mp (b.g_pos.trans_le (b.box _ ht).g₁)
  exact single_weighted (unitRange (denom p d))
    (unitWeight a s t p.2.1 p.2.2 H P α β φ ψ ξ r)
    b.a_pos (Nat.mul_pos hg hd₁) b.long b.short b.p_pos b.width (scale_one hA ξ r)
    (sq_nonneg _) b.t_one (b.tau_right ht hd₂) (b.admissible ht hd₁) (b.box _ ht).u₁
    (fun z _ => unitWeight_peaks (b.active_single hy ht hd) hA hφ hψ ξ r z)

theorem geom_double (b : Params a G L H P D T V) (hy : Y ≤ G*L)
    (hHL : H ≤ 8*L) (hPL : L ≤ P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) (r : ℝ) :
    geomSum V a s t H P Y α β φ ψ ξ r ≤
      doubleBudget a G L H P D (scale A ξ r) ((peakCost B * scale A ξ r)^2) T := by
  refine sum_double (geomWeight a s t H P α β φ ψ ξ r) b.g_pos b.long b.short b.p_pos
    b.d_one b.t_one (sq_nonneg _) hHL b.width b.height b.box (b.support_double hy)
    (fun p _ d _ => geom_nonneg ..) ?_
  intro g _ d hd
  obtain ⟨p,ht,hdp⟩ := mem_dSlice.mp hd
  obtain ⟨hd₁,hd₂,_⟩ := b.support_double hy _ ht d hdp
  have hG : G ≤ (g:ℝ) := (b.box _ ht).g₁
  have hg := b.g_pos.trans_le hG
  have hd₃ : (1:ℝ) ≤ d := by exact_mod_cast hd₁
  have hgh : (a:ℝ)*H ≤ 8*(g*d:ℕ)*L := by
    have hL := b.long
    have hgd : (g:ℝ) ≤ (g*d:ℕ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_right hg.le hd₃
    apply b.height.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hactive : L ≤ (10:ℝ)^8*P := by linarith [b.p_pos]
  exact weighted_bound (fun p => denom (g,p) d) (pSlice V (dsAt a P Y) g d)
    (fun p => unitRange (denom (g,p) d))
    (fun p => unitWeight a s t p.1 p.2 H P α β φ ψ ξ r)
    b.a_pos (Nat.mul_pos (Nat.cast_pos.mp hg) hd₁) b.long b.short hHL b.p_pos b.width
    (scale_one hA ξ r) (sq_nonneg _) b.t_one hgh (b.tau_right ht hd₂)
    (fun q hq => b.admissible (mem_pSlice.mp hq).1 hd₁)
    (fun q hq z _ => unitWeight_peaks (b.to_box_scale (mem_pSlice.mp hq).1 hactive)
      hA hφ hψ ξ r z)

end
end DistributionSwitch.Double

end PartDoubleGeometric

section PartDoubleIntegral

namespace DistributionSwitch.Double
open DistributionSwitch.Additive Finset Erdos287.ClassicalDI Erdos287.ClassicalDI.Tests MeasureTheory
noncomputable section

def sourceIntegral (a : ℕ) (s t : Finset ℤ) (H P Y α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (p : Triple) : ℝ :=
  ∫ r : ℝ, ‖densityFourierDensity r‖ * (∑ d ∈ divisorsAt (level p) (a*P) Y,
    sumWeight (level p*d) a s t p.2.1 p.2.2 H P α β φ ψ ξ r / ((level p*d:ℕ):ℝ))

def geometricBudget (G L H P D B T : ℝ) : ℝ :=
  10^22*T^5*(peakCost B)^2*(1+Real.log D)*(G*P*H*L*(1+H/L))

variable {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
  {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

theorem source_integral_bound (ξ : ℂ) (C : ℝ)
    (he : ∀ r : ℝ, geomSum V a s t H P Y α β φ ψ ξ r ≤ C*(scale A ξ r)^6) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      C*((A+5)^6*MellinBudget.distributionTwistCost ξ^2*density6Cost) := by
  let f := fun (p : Triple) (r : ℝ) =>
    ‖densityFourierDensity r‖ * (∑ d ∈ dsAt a P Y p,
      geomWeight a s t H P α β φ ψ ξ r p d / denom p d)
  have hint (p : Triple) (_ : p ∈ V) : Integrable (f p) := by
    dsimp only [f]
    simp_rw [mul_sum,← mul_div_assoc]
    apply integrable_finsetSum
    intro d _
    exact (sumWeight_integrable (denom p d) a s t p.2.1 p.2.2 H P α β φ ψ ξ).div_const _
  have heq (p : Triple) : sourceIntegral a s t H P Y α β φ ψ ξ p =
      ∫ r : ℝ, f p r := by simp only [sourceIntegral,f,dsAt,geomWeight,denom_eq]
  simp_rw [heq]
  rw [← integral_finsetSum V hint, ← scaled_density_integral, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum V hint) ((scaled_density_integrable A ξ).const_mul C)
  intro r
  dsimp only [f]
  rw [← mul_sum, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (he r) (norm_nonneg _)

theorem source_single (b : Params a G L H P D T V) (hy : (a:ℝ)*Y ≤ G*L)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      geometricBudget G L H P D B T*((A+5)^6*MellinBudget.distributionTwistCost ξ^2*density6Cost) := by
  apply source_integral_bound
  intro r
  apply (geom_single b hy hA hφ hψ ξ r).trans
  unfold singleTotalBudget geometricBudget
  have hL := b.long
  have hG := b.g_pos
  have hH := b.short
  have hP := b.p_pos
  have hT := b.t_one
  have hl := Real.log_nonneg b.d_one
  have hsc := scale_one hA ξ r
  calc
    _ ≤ (10:ℝ)^22*T^5*(peakCost B * scale A ξ r)^2*(scale A ξ r)^4*(1+Real.log D)*
        (G*P*H*L*(1+H/L)) := by gcongr; norm_num
    _ = _ := by ring

theorem source_double (b : Params a G L H P D T V) (hy : Y ≤ G*L)
    (hHL : H ≤ 8*L) (hPL : L ≤ P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      (geometricBudget G L H P D B T*(1+a/H))*
        ((A+5)^6*MellinBudget.distributionTwistCost ξ^2*density6Cost) := by
  apply source_integral_bound
  intro r
  apply (geom_double b hy hHL hPL hA hφ hψ ξ r).trans
  unfold doubleBudget geometricBudget
  have hL := b.long
  have hG := b.g_pos
  have hH := b.short
  have hP := b.p_pos
  have hT := b.t_one
  have hl := Real.log_nonneg b.d_one
  calc
    _ ≤ (10:ℝ)^22*T^5*(peakCost B * scale A ξ r)^2*(scale A ξ r)^4*(1+Real.log D)*
        (G*P*H*L*(1+a/H)*(1+H/L)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))) (by positivity)
    _ = _ := by ring

end
end DistributionSwitch.Double

end PartDoubleIntegral

section PartDoubleBudget

namespace DistributionSwitch.Double

open DistributionSwitch.Additive Erdos287.ClassicalDI

noncomputable section

def ordinaryCost (Y : ℝ) :=
  2*Real.exp 301200*(1+Real.log (2*Y))*10000000000000*257

def columnCost (B : ℝ) :=
  1 + 16*((1 + 2*Real.exp 301200*10000000000000*257) * 200000*B^4 +
    10^22*(peakCost B)^2*density6Cost)

def columnBudget (G L H P D A B T Y : ℝ) :=
  columnCost B * T^5*(1+Real.log (2*Y)+Real.log D)*(A+5)^6*(G*P*H*L*(1+H/L))

theorem columnCost_one (B : ℝ) : 1 ≤ columnCost B := by
  unfold columnCost
  exact le_add_of_nonneg_right (by positivity [density6Cost_nonneg])

theorem ordinaryCost_nonneg {Y : ℝ} (hy : 1 ≤ Y) : 0 ≤ ordinaryCost Y := by
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  unfold ordinaryCost
  positivity

private theorem ordinary_coefficient_le (B : ℝ) : 200000*B^4 ≤ columnCost B := by
  let c := (1 + 2*Real.exp 301200*10000000000000*257)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have h₁ : 200000*B^4 ≤ c*200000*B^4 := by
    calc
      _ = 1*(200000*B^4) := by ring
      _ ≤ c*(200000*B^4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have h₂ : 0 ≤ 10^22*(peakCost B)^2*density6Cost := by positivity [density6Cost_nonneg]
  have h₃ : 0 ≤ c*200000*B^4 := by positivity
  change _ ≤ 1 + 16*(c*200000*B^4 + 10^22*(peakCost B)^2*density6Cost)
  linarith only [h₁, h₂, h₃]

variable {a : ℕ} {G L H P D A B T Y : ℝ} {V : Finset Triple}

theorem ordinary_le_column (b : Params a G L H P D T V) (hA : 1 ≤ A) (hy : 1 ≤ Y) :
    ordinaryBudget G L H P B T ≤ columnBudget G L H P D A B T Y := by
  have hlogY : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg b.d_one
  have hlogs : 1 ≤ 1+Real.log (2*Y)+Real.log D := by linarith
  have hA6 : 1 ≤ (A+5)^6 := one_le_pow₀ (by linarith)
  have hT : T ≤ T^5 := by simpa only [pow_one] using pow_le_pow_right₀ b.t_one (show 1 ≤ 5 by decide)
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hL := b.long
  have hcoef := ordinary_coefficient_le B
  have hcoef₀ : 0 ≤ columnCost B := zero_le_one.trans (columnCost_one B)
  have hT₀ : 0 ≤ T := zero_le_one.trans b.t_one
  calc
    _ = (200000*B^4)*T*1*1*(G*P*H*L*(1+H/L)) := by unfold ordinaryBudget; ring
    _ ≤ _ := by
      unfold columnBudget
      gcongr

theorem column_payment (b : Params a G L H P D T V) (hA : 1 ≤ A) (hy : 1 ≤ Y)
    (ξ : ℂ) (Z : ℝ) (hZ : 1 ≤ Z) :
    16 * (ordinaryCost Y * ordinaryBudget G L H P B T +
      (geometricBudget G L H P D B T * Z)*((A+5)^6*MellinBudget.distributionTwistCost ξ^2*density6Cost)) ≤
      MellinBudget.distributionTwistCost ξ^2 * (columnBudget G L H P D A B T Y * Z) := by
  let c := 2*Real.exp 301200*10000000000000*257
  let O := (1+c)*200000*B^4
  let S := 10^22*(peakCost B)^2*density6Cost
  let J := 1+Real.log (2*Y)+Real.log D
  let U := (A+5)^6
  let X := G*P*H*L*(1+H/L)
  let W := MellinBudget.distributionTwistCost ξ^2
  have hlogY : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg b.d_one
  have hJ₁ : 1+Real.log (2*Y) ≤ J := le_add_of_nonneg_right hlogD
  have hJ₂ : 1+Real.log D ≤ J := by dsimp only [J]; linarith
  have hJ : 0 ≤ J := by dsimp only [J]; linarith
  have hU : 1 ≤ U := one_le_pow₀ (by linarith)
  have hW : 1 ≤ W := one_le_pow₀ (DistributionSwitch.one_le_twist ξ)
  have hT₅ : T ≤ T^5 := by simpa only [pow_one] using pow_le_pow_right₀ b.t_one (show 1 ≤ 5 by decide)
  have hT := b.t_one
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hL := b.long
  have hX : 0 ≤ X := by positivity
  have hS : 0 ≤ S := by positivity [density6Cost_nonneg]
  have hc : c*200000*B^4 ≤ O := by
    dsimp only [O]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by norm_num)) (by positivity)
  have hOrd : ordinaryCost Y * ordinaryBudget G L H P B T ≤ O*T^5*J*U*X*W*Z := by
    calc
      _ = (c*200000*B^4)*T*(1+Real.log (2*Y))*1*X*1*1 := by
        dsimp only [c, X, ordinaryCost, ordinaryBudget]
        ring
      _ ≤ _ := by gcongr
  have hGeo : (geometricBudget G L H P D B T * Z)*((A+5)^6*W*density6Cost) ≤
      S*T^5*J*U*X*W*Z := by
    calc
      _ = S*T^5*(1+Real.log D)*U*X*W*Z := by
        dsimp only [S, U, X, geometricBudget]
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ 16*(O*T^5*J*U*X*W*Z + S*T^5*J*U*X*W*Z) :=
      mul_le_mul_of_nonneg_left (add_le_add hOrd hGeo) (by norm_num)
    _ = (16*(O+S))*(T^5*J*U*X*W*Z) := by ring
    _ ≤ (1+16*(O+S))*(T^5*J*U*X*W*Z) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = _ := by dsimp only [O, S, c, J, U, X, W, columnBudget, columnCost]; ring

end

end DistributionSwitch.Double

end PartDoubleBudget

section PartDoublePay

namespace DistributionSwitch.Double

open DistributionSwitch.Additive

noncomputable section

def positiveCost (t G L D A T : ℝ) :=
  64*t*columnCost positiveBudget*T^7*(1+Real.log (2*(G*L))+Real.log D)*(A+5)^6

theorem positiveCost_nonneg {t G L D A T : ℝ} (ht : 1 ≤ t) (hGL : 1 ≤ G*L)
    (hD : 1 ≤ D) (hA : 1 ≤ A) (hT : 1 ≤ T) :
    0 ≤ positiveCost t G L D A T := by
  have hcost : 0 ≤ columnCost positiveBudget := zero_le_one.trans (columnCost_one _)
  have hlog : 0 ≤ Real.log (2*(G*L)) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  unfold positiveCost
  positivity

 
theorem positive_payment {a : ℕ} {G L H P D A T F t R Z : ℝ} {V : Finset Triple}
    (b : Params a G L H P D T V) (ht : 1 ≤ t) (_hF : 1 ≤ F) (hA : 1 ≤ A)
    (ha : (a : ℝ) ≤ 4*t*F) (hR : 1 ≤ R) (hRc : R ≤ G*L) (hZ : 1 ≤ Z)
    (hZm : Z ≤ 1+a/H) :
    0 ≤ T^2*(columnBudget G L H P D A positiveBudget T R * Z) ∧
      T^2*(columnBudget G L H P D A positiveBudget T R * Z) ≤
        positiveCost t G L D A T * ((1+F/(16*H))*(G*P*(16*H)*L*(1+16*H/L))) := by
  have hT := b.t_one
  have hD := b.d_one
  have hG := b.g_pos
  have hP := b.p_pos
  have hL := b.long
  have hH := b.short
  have hcost : 0 ≤ columnCost positiveBudget := zero_le_one.trans (columnCost_one _)
  have hlogR : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog : Real.log (2*R) ≤ Real.log (2*(G*L)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hRc (by norm_num))
  have hlogGL : 0 ≤ Real.log (2*(G*L)) := hlogR.trans hlog
  have hz : Z ≤ 64*t*(1+F/(16*H)) := by
    calc
      _ ≤ 1+(a : ℝ)/H := hZm
      _ ≤ 1+4*t*F/H := add_le_add le_rfl (div_le_div_of_nonneg_right ha (by positivity))
      _ ≤ 64*t+4*t*F/H := add_le_add (by linarith) le_rfl
      _ = _ := by ring
  have hh : H ≤ 16*H := by linarith
  refine ⟨?_, ?_⟩
  · unfold columnBudget
    positivity
  · calc
      _ = columnCost positiveBudget*T^7*(1+Real.log (2*R)+Real.log D)*(A+5)^6*
          (G*P*H*L*(1+H/L))*Z := by unfold columnBudget; ring
      _ ≤ columnCost positiveBudget*T^7*(1+Real.log (2*(G*L))+Real.log D)*(A+5)^6*
          (G*P*(16*H)*L*(1+16*H/L))*(64*t*(1+F/(16*H))) := by
        gcongr
      _ = _ := by unfold positiveCost; ring

end

end DistributionSwitch.Double

end PartDoublePay

section PartDoubleCauchy

open Erdos287 Erdos287.ClassicalDI
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open scoped ComplexConjugate

namespace DistributionSwitch.Double
open Finset
noncomputable section

variable {ι : Type*} {U V W R : ℝ}

theorem rightMass_nonneg (hR : 0 ≤ R) (W : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (q : coprimeDyadicPairs U V) : 0 ≤ rightMass W R B q :=
  IntervalMean.surfaceMass_nonneg _ hR _ _ _

theorem rightMass_congr {B D : coprimeDyadicPairs U V → ℕ → ℂ}
    (q : coprimeDyadicPairs U V) (h : ∀ n, B q n = D q n) :
    rightMass W R B q = rightMass W R D q := by
  unfold rightMass
  rw [show B q = D q from funext h]

theorem twisted_rightMass_congr {B D : coprimeDyadicPairs U V → ℕ → ℂ}
    (q : coprimeDyadicPairs U V) (h : ∀ n, B q n = D q n) (C P Y : ℝ) (ξ : ℂ) :
    rightMass W R (typeISecondCBColumn C P W Y B ξ) q =
      rightMass W R (typeISecondCBColumn C P W Y D ξ) q :=
  rightMass_congr q (fun n => by simp only [typeISecondCBColumn,h n])

private theorem vector_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (w : ι → ℂ) (x : ι → E) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖∑ i ∈ s, w i • x i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖x i‖^2 := by
  apply le_trans _ (sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun i => ‖x i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine norm_sum_le_of_le _ ?_
  intro i hi
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

theorem twisted_vector_cauchy {N : ℕ} (hN : 0 < N) (hR : 0 < R)
    (I : Finset ℤ) (hn : ∀ n ∈ I, n ≠ 0) (s : Finset ι) (w : ι → ℂ)
    (A : ι → ℤ → ℂ) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    IntervalMean.surfaceMass hN R I (fun n => conj (∑ i ∈ s, w i * A i n)) hn ≤
      (s.card:ℝ) * ∑ i ∈ s, IntervalMean.surfaceMass hN R I (fun n => conj (A i n)) hn := by
  let x := fun i => IntervalMean.growthVector hN R hR I (fun n => conj (A i n)) hn
  have he : IntervalMean.growthVector hN R hR I (fun n => conj (∑ i ∈ s, w i * A i n)) hn =
      ∑ i ∈ s, w i • x i := by
    simp only [x,IntervalMean.growthVector_eq_sum,← Complex.star_def,star_star,
      sum_smul,mul_smul,smul_sum]
    rw [sum_comm]
  rw [← IntervalMean.growthVector_norm_sq _ _ hR, he]
  apply le_trans (vector_cauchy s w x hw)
  exact le_of_eq (by simp only [x,IntervalMean.growthVector_norm_sq])

theorem rightMass_cauchy (hR : 0 < R) (q : coprimeDyadicPairs U V)
    (s : Finset ι) (w : ι → ℂ) (A : ι → ℕ → ℂ) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (C P W Y : ℝ) (ξ : ℂ) :
    rightMass W R (typeISecondCBColumn C P W Y (fun _ n => ∑ i ∈ s, w i*A i n) ξ) q ≤
      (s.card:ℝ) * ∑ i ∈ s,
        rightMass W R (typeISecondCBColumn C P W Y (fun _ => A i) ξ) q := by
  let B := fun i => typeISecondCBColumn C P W Y (fun _ => A i) ξ q
  have he : natCoefficient (typeISecondCBColumn C P W Y
      (fun _ n => ∑ i ∈ s, w i*A i n) ξ q) =
      fun n => ∑ i ∈ s, w i*natCoefficient (B i) n := by
    funext n
    simp only [B,natCoefficient,typeISecondCBColumn,sum_mul,mul_assoc]
  unfold rightMass
  rw [he]
  exact twisted_vector_cauchy _ hR _ _ s w (fun i => natCoefficient (B i)) hw

end
end DistributionSwitch.Double

end PartDoubleCauchy

section PartDoubleFixed

open Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (physicalBilinear)
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

namespace DistributionSwitch.Double
open DistributionSwitch.Additive Finset

noncomputable section

def polarMass {U : ℝ} (q : coprimeDyadicPairs U 1)
    (a : ℕ) (s t : Finset ℤ) (p : Triple) (H P Y α β : ℝ)
    (φ ψ : ℝ → ℂ) (C P' Y' : ℝ) (ξ : ℂ) : ℝ :=
  rightMass (a*P) Y (typeISecondCBColumn C P' (a*P) Y'
    (fun _ => polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ) ξ) q

def polarSquare (a : ℕ) (s t : Finset ℤ) (p : Triple) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) : ℝ :=
  ∑ n ∈ frequencyWindow (a*P), ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2

def polarNorm (l : ℕ+) (a : ℕ) (s t : Finset ℤ) (u v : ℕ) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ ρ : ℂ) {Y : ℝ} (hY : 1 ≤ Y) : ℝ :=
  ‖physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) l
    (natCarrier (frequencyWindow (a*P)))
    (twistedColumn a s t u v H P α β φ ψ ξ ρ) (twistedColumn a s t u v H P α β φ ψ ξ ρ)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))‖

set_option maxHeartbeats 950000 in
theorem polar_fixed {U G L H P D T Y : ℝ} {a : ℕ} {V : Finset Triple} {p : Triple}
    (b : Params a G L H P D T V) (hp : p ∈ V) (hY : 1 ≤ Y)
    (q : coprimeDyadicPairs U 1) (hq : q.val.val.1*q.val.val.2 = level p)
    (s t : Finset ℤ) (α β : ℝ) (φ ψ : ℝ → ℂ) (C P' Y' : ℝ) (ξ : ℂ)
    (hphys : ∀ l : ℕ+, (l:ℕ) = level p → ∀ ρ : ℂ, ‖ρ‖ = 1 →
      polarNorm l a s t p.2.1 p.2.2 H P α β φ ψ ξ ρ hY ≤
        sourceIntegral a s t H P Y α β φ ψ ξ p) :
    polarMass q a s t p H P Y α β φ ψ C P' Y' ξ ≤
      16 * ((2 * Real.exp 301200 * (1+Real.log (2*Y))*10000000000000*257) *
        polarSquare a s t p H P α β φ ψ + sourceIntegral a s t H P Y α β φ ψ ξ p) := by
  let l : ℕ+ := ⟨q.val.val.1*q.val.val.2, Nat.mul_pos
    (coprimePair_left_pos q) (coprimePair_right_pos q)⟩
  let Q := (a:ℝ)*P
  let B : coprimeDyadicPairs U 1 → ℕ → ℂ :=
    fun _ => polarColumn a s t p.2.1 p.2.2 H Q α β φ ψ
  let f : ℕ → ℂ := typeISecondCBColumn C P' Q Y' B ξ q
  let J := frequencyWindow Q
  let I := natCarrier J
  let ρ := geometricMellinPhase (-ξ.re) ((q.val.val.2:ℝ)/1) *
    geometricMellinPhase (ξ.im-ξ.re) (typeISecondCPhaseScale Y' P' Q C q.val.val.1 q.val.val.2)
  have hρ : ‖ρ‖ = 1 := by simp only [ρ,norm_mul,geometricMellinPhase_norm,mul_one]
  have eq : natCoefficient f = twistedColumn a s t p.2.1 p.2.2 H P α β φ ψ ξ ρ := by
    funext n
    dsimp only [natCoefficient,twistedColumn,f,ρ,typeISecondCBColumn,B,Q]
    rw [mul_assoc (polarColumn ..) (geometricMellinPhase ..) (geometricMellinPhase ..)]
  have hc : coefficientMass I (fun n => conj (natCoefficient f n)) =
      polarSquare a s t p H P α β φ ψ := by
    simp only [I,coefficientMass, RCLike.norm_conj, natCoefficient_energy, f,
      typeISecondCBColumn_norm]
    rfl
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr b.a_pos) b.p_pos
  have hn := natCarrier_positive J (fun _ hn => frequencyWindow_pos hn)
  have hl := natCarrier_length J (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
  have h := fixed_mass_le_physical hQ hY l I (fun n => conj (natCoefficient f n)) hn hl
  rw [hc] at h
  apply h.trans
  simp only [Complex.conj_conj,eq]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hphys l hq ρ hρ)) (by norm_num)
  have hm : 1+Q/(l:ℕ) ≤ 257 := by
    have hh : Q/(l:ℕ) ≤ 256 := by rw [show (l:ℕ) = level p from hq]; exact b.height_cap hp
    linarith
  have hlog := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)

end
end DistributionSwitch.Double

end PartDoubleFixed

section PartDoubleAssemble

open Erdos287 Erdos287.ClassicalDI
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open scoped ComplexConjugate

namespace DistributionSwitch.Double
open DistributionSwitch.Additive Finset
noncomputable section

variable {U G L H P D T Y α β A B : ℝ} {a : ℕ} {V : Finset Triple}
  {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

theorem triple_polar_fixed (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (p : V)
    (q : coprimeDyadicPairs U 1) (hq : q.val.val.1*q.val.val.2 = level p.val)
    (s t : Finset ℤ) (α β : ℝ) (φ ψ : ℝ → ℂ) (C P' Y' : ℝ) (ξ : ℂ) :
    polarMass q a s t p.val H P Y α β φ ψ C P' Y' ξ ≤
      16 * (ordinaryCost Y * polarSquare a s t p.val H P α β φ ψ +
        sourceIntegral a s t H P Y α β φ ψ ξ p.val) := by
  apply polar_fixed b p.property hY q hq
  intro l hl ρ hρ
  have hb := physical_bound b.a_pos s t p.val.2.1 p.val.2.2 H b.p_pos hY α β φ ψ ξ
    hρ l (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
  unfold sourceIntegral
  rw [← hl]
  exact hb

theorem triple_polar (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (q : V → coprimeDyadicPairs U 1)
    (hq : ∀ p, (q p).val.val.1*(q p).val.val.2 = level p.val)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) (C P' Y' : ℝ) (ξ : ℂ) (Z : ℝ) (hZ : 1 ≤ Z)
    (hgeom : (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      (geometricBudget G L H P D B T*Z)*((A+5)^6*MellinBudget.distributionTwistCost ξ^2*density6Cost)) :
    (∑ p ∈ V.attach, polarMass (q p) a s t p.val H P Y α β φ ψ C P' Y' ξ) ≤
      MellinBudget.distributionTwistCost ξ^2 * (columnBudget G L H P D A B T Y * Z) := by
  have ho : (∑ p ∈ V, polarSquare a s t p H P α β φ ψ) ≤ ordinaryBudget G L H P B T :=
    ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero
  apply le_trans (sum_le_sum fun p _ => triple_polar_fixed b hY p (q p) (hq p)
    s t α β φ ψ C P' Y' ξ)
  rw [← mul_sum,sum_add_distrib,← mul_sum, sum_attach,
    sum_attach V (fun p => polarSquare a s t p H P α β φ ψ)]
  apply le_trans _ (column_payment (B:=B) b hA hY ξ Z hZ)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ho (ordinaryCost_nonneg hY)) hgeom) (by norm_num)

theorem polar_single (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a:ℝ)*Y ≤ G*L)
    (q : V → coprimeDyadicPairs U 1)
    (hq : ∀ p, (q p).val.val.1*(q p).val.val.2 = level p.val)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) (C P' Y' : ℝ) (ξ : ℂ) :
    (∑ p ∈ V.attach, polarMass (q p) a s t p.val H P Y α β φ ψ C P' Y' ξ) ≤
      MellinBudget.distributionTwistCost ξ^2 * columnBudget G L H P D A B T Y := by
  have hh := triple_polar b hY q hq hA hφ hψ hbφ hbψ hzero C P' Y' ξ 1 le_rfl
    (by rw [mul_one]; exact source_single b hy hA hφ hψ ξ)
  rwa [mul_one] at hh

theorem polar_double (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : Y ≤ G*L) (hHL : H ≤ 8*L) (hPL : L ≤ P)
    (q : V → coprimeDyadicPairs U 1)
    (hq : ∀ p, (q p).val.val.1*(q p).val.val.2 = level p.val)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) (C P' Y' : ℝ) (ξ : ℂ) :
    (∑ p ∈ V.attach, polarMass (q p) a s t p.val H P Y α β φ ψ C P' Y' ξ) ≤
      MellinBudget.distributionTwistCost ξ^2 * (columnBudget G L H P D A B T Y * (1+a/H)) := by
  have hH := b.short
  exact triple_polar b hY q hq hA hφ hψ hbφ hbψ hzero C P' Y' ξ _
    (le_add_of_nonneg_right (by positivity)) (source_double b hy hHL hPL hA hφ hψ ξ)

end
end DistributionSwitch.Double

end PartDoubleAssemble

section PartDoubleEventual

open Filter Finset

namespace DistributionSwitch.Double

 
theorem eventual_tau {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ x^(12:ℕ) → (n.divisors.card : ℝ) ≤ x^η := by
  obtain ⟨C, hC, hτ⟩ := SwitchSqrt.tau_le_const_rpow (η/24) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hη)).eventually_ge_atTop C] with x hx hCx
  intro n hn
  have hx' := zero_lt_one.trans_le hx
  rcases eq_or_ne n 0 with rfl | hn'
  · simp
    positivity
  · have hpow : (x^(12:ℕ))^(η/24) = x^(η/2) := by
      rw [← Real.rpow_natCast x 12, ← Real.rpow_mul hx'.le]
      congr 1
      push_cast
      ring
    calc
      _ ≤ C*(n : ℝ)^(η/24) := hτ n (Nat.one_le_iff_ne_zero.mpr hn')
      _ ≤ C*(x^(12:ℕ))^(η/24) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)) hC.le
      _ = C*x^(η/2) := by rw [hpow]
      _ ≤ x^(η/2)*x^(η/2) := mul_le_mul_of_nonneg_right hCx (by positivity)
      _ = _ := by rw [← Real.rpow_add hx']; congr 1; ring

 
theorem params_of_box {x η G L H P : ℝ} {a : ℕ} {V : Finset Triple}
    (hx : 10^8 ≤ x) (hη : 0 < η) (ha : 0 < a) (hg : 0 < G) (hL : 1 ≤ L)
    (hH : 1 ≤ H) (hP : 0 < P) (hGL : G*L ≤ x) (hLx : L ≤ x) (hW : (a : ℝ)*P ≤ x)
    (hsmall : 8*(a : ℝ) ≤ G*L) (hheight : (a : ℝ)*H ≤ G*L) (hwidth : P ≤ 16*H*L)
    (htau : ∀ n : ℕ, (n : ℝ) ≤ x^(12:ℕ) → (n.divisors.card : ℝ) ≤ x^η)
    (hbox : ∀ p ∈ V, TripleBox G L p) (hcop : ∀ p ∈ V, p.2.1.Coprime p.2.2) :
    Params a G L H P (x^2) (x^η) V := by
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 10^8).trans hx
  have hax : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hHx : H ≤ x :=
    (le_mul_of_one_le_left (by positivity) hax).trans (hheight.trans hGL)
  have hd : (10:ℝ)^8*(a : ℝ)*P/L ≤ x^2 := by
    calc
      _ ≤ (10:ℝ)^8*(a : ℝ)*P := div_le_self (by positivity) hL
      _ = (10:ℝ)^8*((a : ℝ)*P) := by ring
      _ ≤ (10:ℝ)^8*x := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h8 : x^2 ≤ x^8 := pow_le_pow_right₀ hx₁ (by decide)
  have h4 : (2064 : ℝ) ≤ x^4 := by
    calc
      _ ≤ x := (by norm_num : (2064 : ℝ) ≤ 10^8).trans hx
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hx₁ (show 1 ≤ 4 by decide)
  have hbig : 2048*G^2*(x^2)^2*L^4 + 16*L*H ≤ x^12 := by
    have hfirst : 2048*(G*L)^2*x^4*L^2 ≤ 2048*x^2*x^4*x^2 := by gcongr
    have hsecond : 16*L*H ≤ 16*x^2 := by
      calc
        _ ≤ 16*x*x := mul_le_mul (mul_le_mul_of_nonneg_left hLx (by norm_num))
          hHx (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ = 2048*(G*L)^2*x^4*L^2 + 16*L*H := by ring
      _ ≤ 2048*x^2*x^4*x^2 + 16*x^2 := add_le_add hfirst hsecond
      _ ≤ 2048*x^2*x^4*x^2 + 16*x^8 :=
        by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h8 (by norm_num))
      _ = 2064*x^8 := by ring
      _ ≤ x^4*x^8 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  exact ⟨ha, hg, hL, hH, hP, one_le_pow₀ hx₁, Real.one_le_rpow hx₁ hη.le,
    hsmall, hheight, hwidth, hd, fun n hn => htau n (hn.trans hbig), hbox, hcop⟩

end DistributionSwitch.Double

end PartDoubleEventual
