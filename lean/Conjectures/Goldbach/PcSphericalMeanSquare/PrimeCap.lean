import Conjectures.Goldbach.PcSphericalMeanSquare.BasePointwiseSieveP42

namespace SphMS.Pc4
noncomputable section
open Real Finset Filter

def vs (m : ℕ) := 2 * exp (-eulerMascheroniConstant) / z0 * 2^m
def pc (m : ℕ) := 1 + 1/z0 + 2 * AA * m * vs m / z0

theorem vs_pos (m : ℕ) : 0 < vs m := by
  unfold vs z0
  positivity

theorem pc_pos (m : ℕ) : 0 < pc m := by
  have := AA_pos
  have := vs_pos m
  unfold pc z0
  positivity

theorem phi_upper {b : ℕ} (hb : 100 ≤ b) : (b:ℝ) / b.totient ≤ inflation b := by
  unfold inflation
  have hp := Nat.totient_pos.mpr (by omega : 0 < b)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
  split
  · next pr =>
    rw [Nat.totient_prime pr]
    exact_mod_cast (show b ≤ 2*(b-1) by omega)
  · exact_mod_cast (show b ≤ (b+1)*b.totient from
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hp))

def Cap (b X : ℕ) (A c : ℝ) : Prop :=
  ∀ (N D R : ℕ) (M : ℝ), 0 < N →
    let B := N*b
    let L := Real.log X
    let E := 100 * ((b:ℝ) + L)^3
    let Z := zed X
    N ≤ 2*X → 0 ≤ M → M ≤ inflation b * (D:ℝ) →
    (X:ℝ)^(99/100:ℝ) ≤ (D:ℝ) → D ≤ X →
    ∀ (I : Finset ℕ) (a : ℕ → ℝ), (∀ n ∈ I, 0 ≤ a n) →
      totErr X B I a M ≤ A * (D:ℝ) * Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E →
      (R:ℝ) ≤ 2 * Z + E + smass I a B Z 1 / Real.log Z →
      (R:ℝ) * L^2 ≤ pc (inflation b) * sing N * (D:ℝ)

set_option maxHeartbeats 800000 in
theorem cap_late {b : ℕ} {A c : ℝ} (hb : 100 ≤ b) (ha : 0 < A) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, Cap b X A c := by
  obtain ⟨_,_,hv⟩ := vp_scale ChenMertens.mertens_third_asymptotic b hb
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  filter_upwards [eventually_ge_atTop (2:ℕ),screen,hv,small_errors hb' ha hc
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)] with X hx hscreen hvX herrX
  intro N D R M hn B L E Z hN hm hm' hd hd' I a hi ht hR
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hl,_,herr,_⟩ := herrX D hd (Nat.cast_le.mpr hd')
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have he : 0 ≤ E := by unfold E; positivity
  have hz : 0 < z0 := by norm_num [z0]
  have ht' : 0 ≤ Z := Real.rpow_nonneg (Nat.cast_nonneg X) _
  let T := A*(D:ℝ)*exp (-c * sqrt L) + (X:ℝ)^lev * E
  have ht0 : 0 ≤ T := by unfold T; positivity
  have hlog : Real.log Z = z0 * L := Real.log_rpow hx' _
  have hv' : vprod B Z ≤ vs (inflation b) * sing N / L := (hvX N hn hN).2
  have hs := sing_one N
  have hs0 := zero_le_one.trans hs
  have hv0 := vs_pos (inflation b)
  have ha' := AA_pos
  have hmass : smass I a B Z 1 ≤
      2 * AA * (inflation b * (D:ℝ)) * (vs (inflation b) * sing N / L) + T :=
    (hscreen B I a M hm hi).1.trans (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by positivity)) hv'
        (vp_pos _ _).le (by positivity)) ht)
  have herr' : 2*Z + E + 10*T ≤ (D:ℝ)/L^2 := by
    change 2*Z + E + 1 * (X:ℝ)^(98/100:ℝ) + 10*T ≤ 1 * (D:ℝ) / L^2 at herr
    simp only [one_mul] at herr
    linarith only [herr,show 0 ≤ (X:ℝ)^(98/100:ℝ) by positivity]
  have h1 : 2*Z + E ≤ sing N * D / L^2 := by
    refine (le_trans (by linarith only [ht0] : 2*Z + E ≤ 2*Z + E + 10*T) herr').trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) hs
  have h2 : T ≤ sing N * D / L := by
    have htD : T ≤ (D:ℝ) / L^2 := by linarith only [ht0,he,ht',herr']
    refine htD.trans (div_le_div₀ (by positivity) (le_mul_of_one_le_left (by positivity) hs) hl0 ?_)
    exact le_self_pow₀ hl (by decide)
  rw [hlog] at hR
  refine (mul_le_mul_of_nonneg_right (hR.trans (add_le_add h1
    (div_le_div_of_nonneg_right (hmass.trans (add_le_add le_rfl h2)) (by positivity))))
    (sq_nonneg L)).trans_eq ?_
  unfold pc
  field_simp
  <;> ring

end
end SphMS.Pc4
