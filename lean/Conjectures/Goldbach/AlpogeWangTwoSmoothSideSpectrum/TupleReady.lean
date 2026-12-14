import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.PacketPower
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSPacketAmplitude
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.SmoothSlice

/- TupleReady -/
section SourceTupleReady

namespace WangDS.Rectangle
open Finset Filter WangSieve DS5Plan DoubleSieve5TypeI2Shell WangWide
noncomputable section

def Ready (X : ℕ) (b : TwoSmoothBox) (r y : ℝ) (W : ℕ → ℝ → ℝ → ℂ) : Prop :=
  ∀ i ∈ smallTuples (x X) r, ∀ g ∈ (tupleProd i).divisors,
    ∀ (A : Finset ℤ) (η β : ℝ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ),
      Kept A η g X.sqrt (fun _ => β) S → TupleSupply X b r W i g F S →
      ShellPiece X y (100*r) A η g X.sqrt F S

theorem ready_of_supply {X : ℕ} {r y C : ℝ} {D : ℕ → ℝ} {b : TwoSmoothBox}
    {W : ℕ → ℝ → ℝ → ℂ}
    (hs : ∀ i ∈ smallTuples (x X) r, ∀ g ∈ (tupleProd i).divisors,
      (atTuple X b r W i g).Supply y r C D) : Ready X b r y W := by
  intro i hi g hg A η β F S hk ht
  refine (hs i hi g hg).piece hk ?_
  intro j hj a ha
  obtain ⟨hq,_,hgc,hdiv,hlo,he⟩ := ht j hj a ha
  have hhi := nat_sqrt_real (q:=j+1) (show j+1 ≤ X.sqrt from mem_range.mp hj)
  rw [Real.sqrt_eq_rpow] at hhi
  exact ⟨hq,⟨rfl,hgc,hdiv,hlo,hhi⟩,he⟩

theorem ds_log_le {X : ℕ} (hX : 1 ≤ x X) : L X ≤ ell X := by
  have hx : 0 < x X := zero_lt_one.trans_le hX
  unfold L ell
  have h : 2*x X ≤ 9*x X := by linarith
  exact add_le_add le_rfl (Real.log_le_log (by positivity : 0 < 2*x X) h)

set_option maxHeartbeats 800000 in
theorem smoothed_ready {r y : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hr : 0 < r) (hr' : 100*r ≤ 1/2) (hy : y+100*r ≤ 1) (ht : HasMaskedTwists family) :
    ∀ᶠ X : ℕ in atTop, ∀ (b : TwoSmoothBox) (E : BoxEndpoints) (β : ℝ),
      b ∈ family X → FixedBox X b 64 → RetainedSides X b r →
      x X ^ r ≤ b.short → b.short ≤ (x X)^y*(x X)^r → x X * |β| ≤ 2 * x X ^ r →
      Ready X b r y (smoothedAmplitude X b E (x X ^ (-10*r)) β) := by
  obtain ⟨D,hd,hw⟩ := smoothedAmplitude_packet 64 r (by norm_num) hr
  obtain ⟨C,hC,hC'⟩ := Packet.uniform_tail hr D hd
  obtain ⟨K,_,hK⟩ := ht r hr
  filter_upwards [eventually_ge_atTop (3:ℕ), eventually_pow_ge hr 1000,
    eventually_pow_ge hr C,eventually_pow_ge hr (D 0),eventually_pow_ge hr K,
    eventually_logs hr,eventually_divisors hr] with X hx h1000 hc hd0 hK' hel hdiv
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 := zero_lt_one.trans_le hx1
  intro b E β hb hfixed hs hY hY' hβ
  let W := smoothedAmplitude X b E (x X ^ (-10*r)) β
  have hh := hw X b E β hx hfixed hs hβ
  apply ready_of_supply (C:=C) (D:=D)
  intro i hi g hg
  refine ⟨tuple_size W hx1 h1000 hy hr' hfixed hY hY' hi hg,hC',hC,hc,hd0,
    (ds_log_le hx1).trans hel.1,⟨hh.1,hh.2.1,hh.2.2⟩,?_,?_⟩
  · intro n hn
    have h := (hK X b hx hb).1 n hn
    refine h.trans ?_
    change K*(x X)^r ≤ ((x X)^r)^2
    rw [sq]
    exact mul_le_mul_of_nonneg_right hK' (by positivity)
  intro m hm hmX
  have h4 : 1 ≤ 4*x X := by linarith
  exact hdiv m hm ((Nat.cast_le.mpr hmX).trans (le_mul_of_one_le_left hx0.le h4))

end
end WangDS.Rectangle

end SourceTupleReady
