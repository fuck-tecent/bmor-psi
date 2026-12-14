import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.LadderPlate

noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

namespace Extreme


def gapC : ℝ := 10^100
set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem gap_pos : 0< gapC := by unfold gapC;positivity
def cargoC : ℝ := 10^91*16^3*Real.exp 168*2000^9+10^22
def rigC : ℝ := 2*(2/Real.log 2)*(64/Real.log 2)*cargoC
def rigOuterC : ℝ := 100000000000000*rigC*(2/Real.log 2)
def rigOuterD : ℝ := 20+16*rigOuterC+arcD*gapC^12

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rig_pos : 0< rigC := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  unfold rigC cargoC;positivity

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rigOuter_pos : 0< rigOuterC ∧ 0< rigOuterD := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  have hf := rig_pos
  have hg := gap_pos
  unfold rigOuterD rigOuterC arcD arcC
  constructor <;> positivity

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem rig_cap {N : ℕ} (hN : 2≤ N) :
    rigTax N ≤ rigC*(1+Real.log N)^14 := by
  have h1 : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hn := Real.log_nonneg h1
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  obtain ⟨h0,hc,hb⟩ := log_crop hN
  have hc0 := zero_lt_one.trans_le (cropRate_one (border (canvas N)))
  have h2 : tax (canvas N) 7 ≤ cargoC*(1+Real.log N)^12 := by
    unfold tax
    calc
      _ ≤ 10^91*(16*(1+Real.log N))^3*Real.exp 168*(2000*(1+Real.log N))^9+
          10^22*(1+Real.log N)^12 := by
        exact add_le_add (by gcongr) (le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ (by linarith)))
      _ = _ := by unfold cargoC;ring
  have h3 : (Nat.log 2 N:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) :=
    (natLog_add_one_le N N hN le_rfl).trans (by gcongr;linarith)
  have h4 : 0≤ tax (canvas N) 7 := by unfold tax;positivity
  have h5 : ((canvas N).log2:ℝ)+2 ≤ 64/Real.log 2*(1+Real.log N) := by
    rw [Nat.log2_eq_log_two]
    have hh : 2≤ canvas N := hN.trans (by
      unfold canvas
      have hw := Nat.le_self_pow (by decide : (3:ℕ)≠0) N
      omega)
    have h6 : (Nat.log 2 (canvas N):ℝ)+1 ≤ 2/Real.log 2*(1+Real.log (canvas N)) :=
      (natLog_add_one_le (canvas N) (canvas N) hh le_rfl).trans (by gcongr;linarith)
    have h7 := mul_le_mul_of_nonneg_left hc (by positivity : 0≤ 2/Real.log 2)
    calc
      _ ≤ 2*((Nat.log 2 (canvas N):ℝ)+1) := by linarith [show 0≤(Nat.log 2 (canvas N):ℝ) by positivity]
      _ ≤ 2*(2/Real.log 2*(16*(1+Real.log N))) := mul_le_mul_of_nonneg_left (h6.trans h7) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 2*(2/Real.log 2*(1+Real.log N))*(64/Real.log 2*(1+Real.log N))*
        (cargoC*(1+Real.log N)^12) := by
      unfold rigTax
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h5
        (by positivity) (by positivity)) h2 h4 (by positivity)
    _ = _ := by unfold rigC;ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem switch_block (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ht : 10^100≤ slat N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hc : b ≤ N.sqrt) :
    |∑ m ∈ segment s a b, saw (arg s N m)| ≤
      100000000000000*rigTax N*notch N*(1+Real.log N) := by
  let K := ⌊(a:ℝ)/notch N⌋₊
  have haN := hab.trans (hc.trans (Nat.sqrt_le_self _))
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨_,hu,huv,_⟩ := slat_props hN
  have hf := rigTax_one hN
  have ha0 := quota_positive hN
  have hV := hu.trans huv
  have hv := zero_lt_one.trans_le hV
  have hlog := Real.log_nonneg hN1
  have hkle : (K:ℝ) ≤ (a:ℝ)/notch N := Nat.floor_le (by positivity)
  have hka : K ≤ a := by exact_mod_cast hkle.trans (div_le_self (by positivity) hV)
  have hku : (a:ℝ) < ((K:ℝ)+1)*notch N := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one _)
  by_cases hk : 2 ≤ K
  · have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hk0 := zero_lt_one.trans_le hk1
    have hcard : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
        (by rw [Nat.card_Icc]; omega : (Icc a b).card ≤ 2*a))
    have hdiv : ((segment s a b).card:ℝ) / K ≤ 4 * notch N := by
      rw [div_le_iff₀ hk0]
      linarith only [hcard,hku,mul_le_mul_of_nonneg_right hk1 hv.le]
    have hp := rig_prefix s hN ht (hk.trans hka) hab hb hc hkle
    have hl := Real.log_nonneg hk1
    have hl' := Real.log_le_log hk0 (by exact_mod_cast hka.trans haN : (K:ℝ) ≤ N)
    refine (signed_saw _ _ hk (by positivity) hp).trans ?_
    exact mul_le_mul (by unfold quota;linarith only [hdiv,hv,le_mul_of_one_le_left hv.le hf]) (add_le_add le_rfl hl')
      (by positivity) (by positivity)
  · have hh : (K:ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
    refine (short_segment_bound s N a b hb).trans ?_
    have hf' := le_mul_of_one_le_left hv.le hf
    have hf'' := mul_nonneg (show 0≤ rigTax N*notch N by positivity) hlog
    linarith only [hku,hV,mul_le_mul_of_nonneg_right hh hv.le,hf',hf'']

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem switch_sector (s : Sector) {N : ℕ} (hN : 2 ≤ N) (ht0 : 10^100≤ slat N) :
    |oscillation s N| ≤ rigOuterC*notch N*(1+Real.log N)^16 := by
  let f : ℕ → ℝ := fun m => if owns s m then saw (arg s N m) else 0
  let B := 100000000000000*rigTax N*notch N*(1+Real.log N)
  have hu : 0 < notch N := by unfold notch slat; positivity
  have hf := rigTax_one hN
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hB : 0 ≤ B := by unfold B;positivity
  have hh : ∀ i b : ℕ, b = N.sqrt/2^i → 1 ≤ b → |∑ m ∈ Icc (b/2+1) b, f m| ≤ B := by
    intro i b hb h1
    have hcap : b ≤ N.sqrt := hb.le.trans (Nat.div_le_self _ _)
    simpa only [f,segment,sum_filter] using
      switch_block s hN ht0 (show 1 ≤ b/2+1 by omega) (by omega) (by omega) hcap
  have hh' := canonical_blocks f hB N.sqrt N.sqrt ⟨0,by simp⟩ hh
  have hosc : oscillation s N = ∑ m ∈ Icc 1 N.sqrt, f m := by
    simp only [oscillation,row,sum_filter,f]
  rw [hosc]
  have ht : (Nat.log 2 N.sqrt:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) := by
    refine (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by
      have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity)
  refine (hh'.trans (mul_le_mul_of_nonneg_left ht hB)).trans ?_
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ 100000000000000*(rigC*(1+Real.log N)^14)*notch N*(1+Real.log N)*
        (2/Real.log 2*(1+Real.log N)) := by
      unfold B
      have hh0 := rig_cap hN
      have hc := rig_pos
      gcongr
    _ = _ := by unfold rigOuterC;ring

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
/-- Unconditional simultaneous pointwise bound; no exceptional N. -/
theorem switch_large {N : ℕ} (hN : 2 ≤ N) (ht : 10^100≤ slat N) :
    bothErrors N ≤ rigOuterD*(N:ℝ)^((131:ℝ)/416)*(1+Real.log N)^16 := by
  rw [←(slat_props hN).2.2.2.2.2.2.2]
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu := (slat_props hN).2.1.trans (slat_props hN).2.2.1
  have hl := Real.log_nonneg hx
  have hc0 : 1 ≤ notch N*(1+Real.log N)^16 :=
    one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
  have g := fun s => switch_sector s hN ht
  obtain ⟨h0,h0'⟩ := abs_le.mp (g 0)
  obtain ⟨h1a,h1'⟩ := abs_le.mp (g 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (g 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (g 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (g 4)
  have hc := circle_polar h1
  have hd := abs_divisorError_add_sawSum_le N h1
  rw [plain_eq] at hd
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hd
  have h0log := Real.log_pos (by norm_num : (1:ℝ)< 2)
  have hArc : 0< arcD := by unfold arcD arcC;positivity
  have hg := gap_pos
  have hex : 0≤ arcD*gapC^12*notch N*(1+Real.log N)^16 := by positivity
  unfold bothErrors rigOuterD
  apply max_le <;> rw [abs_le] <;> constructor <;> linarith


set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
/-- Simultaneous pointwise bound for every integer N ≥ 2. -/
theorem uniform_131over416 {N : ℕ} (hN : 2 ≤ N) :
    bothErrors N ≤ rigOuterD*(N:ℝ)^((131:ℝ)/416)*(1+Real.log N)^16 := by
  by_cases ht : gapC≤ slat N
  · exact switch_large hN ht
  have ht' := (lt_of_not_ge ht).le
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤ N by omega)
  have h2 : (0:ℝ) < N := by positivity
  have h3 := Real.log_nonneg h1
  have hgap := gap_pos
  have h4 := Real.log_pos (by norm_num : (1:ℝ)< 2)
  have hc : 0< arcD := by unfold arcD arcC;positivity
  have ho := rigOuter_pos.1
  have h5 := (slat_props hN).1
  have hv := (slat_props hN).2.2.2.2.2.2.2
  have hx : (N:ℝ)^((27:ℝ)/82) ≤ slat N^274 := by
    unfold slat
    rw [←Real.rpow_mul_natCast h2.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hz : slat N^274 ≤ gapC^12*notch N := by
    rw [show slat N^274=slat N^12*notch N by unfold notch;ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' 12)
      (by unfold notch;positivity)
  have hcut : arcD*gapC^12 ≤ rigOuterD := by
    unfold rigOuterD;linarith
  rw [←hv]
  have hv0 : 0< notch N := by unfold notch;positivity
  calc
    _ ≤ arcD*(N:ℝ)^((27:ℝ)/82)*(1+Real.log N)^2 := uniform_27over82 hN
    _ ≤ arcD*(gapC^12*notch N)*(1+Real.log N)^16 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hx.trans hz) hc.le)
        (pow_le_pow_right₀ (by linarith : 1≤ 1+Real.log N) (by decide)) (by positivity) (by positivity)
    _ ≤ _ := by rw [←mul_assoc arcD];gcongr

set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem uniform_of_ladder_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/16
  have hd : 0 < δ := by unfold δ;linarith
  
  have hc := rigOuter_pos.2
  refine ⟨rigOuterD*(1+1/δ)^16,by positivity,fun N hN => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by positivity
  have hl := Real.log_nonneg h1
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  refine (uniform_131over416 hN).trans ?_
  calc
    _ ≤ rigOuterD*(N:ℝ)^((131:ℝ)/416)*((1+1/δ)*(N:ℝ)^δ)^16 := by gcongr
    _ = rigOuterD*(1+1/δ)^16*((N:ℝ)^((131:ℝ)/416)*((N:ℝ)^δ)^16) := by ring
    _ = _ := by
      rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
      congr 2
      unfold δ
      push_cast;ring


set_option maxRecDepth 12500 in
set_option maxHeartbeats 650000 in
theorem frozen : Frozen := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  obtain ⟨C,hC,hbed⟩ := uniform_of_ladder_epsilon he
  exact ⟨C,hC,fun N hN => max_le_iff.mp (hbed N hN)⟩


end Extreme

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
