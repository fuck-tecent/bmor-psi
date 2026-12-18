import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Perturb

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed Euler
open scoped Classical Topology
noncomputable section

structure Form (N q r t : ℕ) (a s : ℝ) : Prop where
  pr : r.Prime
  pt : t.Prime
  cop : (marked r t).Coprime (N*q)
  lo : cutoff ≤ a
  hi : a ≤ 1
  hr : (N:ℝ)^a ≤ r
  ht : (N:ℝ)^a ≤ t
  id : (marked r t:ℝ) = (N:ℝ)^(c-a*s)

def level (X h : ℝ) := ⌊X^h⌋₊+1

structure Ready (B δ K : ℝ) (N q r t : ℕ) (a s : ℝ) : Prop where
  hn : 4 ≤ N
  hX : 2 ≤ (N:ℝ)^a
  hU : (N:ℝ)^a ≤ N
  hq : (q:ℝ) < (N:ℝ)^a
  big : K ≤ (N:ℝ)^a
  params : Parameters N (seedLevel B N) (level ((N:ℝ)^a) (s-δ)) r t ((N:ℝ)^a)
  hR : |ratio N ((N:ℝ)^a) - amp| ≤ δ
  hy : |inflation (marked r t) - 1| ≤ δ

lemma prepare_level (B K : ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r t : ℕ, ∀ a s : ℝ, Form N q r t a s → 3/2 ≤ s-δ → Ready B δ K N q r t a s := by
  have hx := (tendsto_rpow_atTop (show 0 < cutoff by norm_num [cutoff])).comp
    tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_atTop (show 0 < δ/40 by positivity)).comp tendsto_natCast_atTop_atTop
  have hlev := seedLevel_covers B (c-δ/40) (by linarith) (by unfold c; linarith)
  filter_upwards [eventually_ge_atTop (4:ℕ),hx.eventually_ge_atTop (max 2 K),
    h2.eventually_ge_atTop 2,hlev,ratio_close hd,inflation_bound hd,small_q B]
    with N hn hL hM hD hR hy hq
  intro q inst he r t a s hf hs
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1 < N by omega)
  have hN' : (0:ℝ)<N := by linarith
  let X := (N:ℝ)^a
  have hl : (N:ℝ)^cutoff ≤ X := Real.rpow_le_rpow_of_exponent_le hN.le hf.lo
  have hu : X ≤ N := (Real.rpow_le_rpow_of_exponent_le hN.le hf.hi).trans_eq (Real.rpow_one _)
  have hx2 : 2 ≤ X := (le_max_left ..).trans (le_trans hL hl)
  have hk : K ≤ X := (le_max_right ..).trans (le_trans hL hl)
  refine ⟨hn,hx2,hu,(hq q he).trans_le hl,hk,?_,(hR X hl).le,
    hy r t hf.pr hf.pt (hl.trans hf.hr) (hl.trans hf.ht)⟩
  have hx1 : 1 ≤ X := by linarith
  have hXL : X ≤ X^(s-δ) := Real.self_le_rpow_of_one_le hx1 (by linarith)
  have hD' : X ≤ (level X (s-δ):ℝ) := by
    unfold level; push_cast
    exact hXL.trans (Nat.lt_floor_add_one _).le
  refine ⟨hf.pr,hf.pt,hl,hf.hr,hf.ht,hD',?_,?_⟩
  · exact_mod_cast (show (1:ℝ) < (level X (s-δ):ℝ) by linarith)
  · change 2 ≤ (N:ℝ)^(δ/40) at hM
    have hL' : (level X (s-δ):ℝ) ≤ 2*X^(s-δ) := by
      unfold level
      push_cast
      linarith only [hx1,hXL,Nat.floor_le (show 0 ≤ X^(s-δ) by positivity)]
    have ha := hf.lo
    unfold cutoff at ha
    have hm : (marked r t:ℝ) * level X (s-δ) ≤ (seedLevel B N:ℝ) := by
      calc
        _ ≤ (marked r t:ℝ) * (2*X^(s-δ)) := mul_le_mul_of_nonneg_left hL' (by positivity)
        _ = 2 * (N:ℝ)^(c-a*δ) := by
          rw [hf.id,mul_left_comm]
          unfold X
          rw [← Real.rpow_mul hN'.le,← Real.rpow_add hN']
          congr 2
          ring
        _ ≤ (N:ℝ)^(δ/40) * (N:ℝ)^(c-a*δ) := mul_le_mul_of_nonneg_right hM (by positivity)
        _ ≤ (N:ℝ)^(c-δ/40) := by
          rw [← Real.rpow_add hN']
          apply Real.rpow_le_rpow_of_exponent_le hN.le
          nlinarith
        _ ≤ _ := hD
    exact_mod_cast hm

lemma count_nn {N : ℕ} (hn : 4 ≤ N) (q m : ℕ) [Fact q.Prime] :
    0 ≤ modelCount N q m := by
  have hb := window_bounds (show 1 ≤ N by omega)
  have hx : 1 < windowLeft N+windowLength N := by
    linarith [hb.1,hb.2.2.1,show (4:ℝ) ≤ N by exact_mod_cast hn]
  have hm := (div_nonneg hb.2.2.1 (Real.log_pos hx).le).trans (mass_bounds hn).1
  unfold modelCount
  split <;> positivity

lemma prod_nn {N q : ℕ} (X : ℝ) : 0 ≤ V N q X := by
  apply prod_nonneg
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (mem_odd.mp (mem_filter.mp hp).1).2.1
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

end
end SignedDebit.Sieve
