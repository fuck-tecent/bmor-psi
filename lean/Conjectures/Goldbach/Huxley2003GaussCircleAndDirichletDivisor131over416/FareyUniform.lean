import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyBridge

/-!
Uniform simultaneous circle and divisor bounds with explicit constants.
For every N ≥ 2 the maximum error is at most
  outerD · N^(12/37) · (1+log N)^12.
The exact frozen errors are also bounded at exponent 131/416+ε for
all ε > 145/15392, or outside the previously controlled exceptional set.
This is not the full Huxley exponent for every positive ε.
-/

/- RiderLogs -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

def freightC : ℝ := 10^30*16*Real.exp 160*2000^8+10^22
def fareC : ℝ := 2*(2/Real.log 2)*freightC
def outerC : ℝ := 20000000000000*fareC*(2/Real.log 2)
def outerD : ℝ := 20+16*outerC+arcD*4096^2

set_option maxRecDepth 3500 in
theorem fare_pos : 0< fareC := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  unfold fareC freightC;positivity

set_option maxRecDepth 3500 in
theorem outer_pos : 0< outerC ∧ 0< outerD := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  have hf := fare_pos
  unfold outerD outerC arcD arcC
  constructor <;> positivity

set_option maxRecDepth 3500 in
theorem log_crop {N : ℕ} (hN : 2≤ N) :
    0≤ Real.log (canvas N) ∧ 1+Real.log (canvas N)≤ 16*(1+Real.log N) ∧
      cropRate (border (canvas N)) ≤ 2000*(1+Real.log N) := by
  have h1 : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hn := Real.log_nonneg h1
  have hw : (1:ℝ)≤ canvas N := by
    unfold canvas;push_cast;exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  have hw0 := zero_lt_one.trans_le hw
  have h0 := Real.log_nonneg hw
  have h2 : Real.log (canvas N) ≤ 15+3*Real.log N := by
    unfold canvas
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 16)]
  refine ⟨h0,by linarith,?_⟩
  have h3 : 2*(border (canvas N):ℝ)+1 ≤ 401*(canvas N:ℝ)^4 := by
    unfold border
    push_cast
    linarith [one_le_pow₀ hw (n:=4)]
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (show (401:ℝ)≠0 by norm_num) (by positivity),Real.log_pow (canvas N:ℝ)] at h4
  unfold cropRate
  push_cast at h4 ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 401)]

set_option maxRecDepth 3500 in
theorem fare_cap {N : ℕ} (hN : 2≤ N) :
    fareTax N ≤ fareC*(1+Real.log N)^10 := by
  have h1 : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hn := Real.log_nonneg h1
  have hl := Real.log_pos (by norm_num : (1:ℝ)< 2)
  obtain ⟨h0,hc,hb⟩ := log_crop hN
  have hc0 := zero_lt_one.trans_le (cropRate_one (border (canvas N)))
  have h2 : dues (canvas N) 6 ≤ freightC*(1+Real.log N)^9 := by
    unfold dues
    calc
      _ ≤ 10^30*(16*(1+Real.log N))*Real.exp 160*(2000*(1+Real.log N))^8+
          10^22*(1+Real.log N)^9 := by
        exact add_le_add (by gcongr) (le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ (by linarith)))
      _ = _ := by unfold freightC;ring
  have h3 : (Nat.log 2 N:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) :=
    (natLog_add_one_le N N hN le_rfl).trans (by gcongr;linarith)
  have h4 : 0≤ dues (canvas N) 6 := by unfold dues;positivity
  calc
    _ ≤ 2*(2/Real.log 2*(1+Real.log N))*(freightC*(1+Real.log N)^9) := by
      unfold fareTax
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h2 h4 (by positivity)
    _ = _ := by unfold fareC;ring

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderLarge2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

set_option maxRecDepth 3500 in
theorem grid_block (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ht : 4096≤ ruler N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hc : b ≤ N.sqrt) :
    |∑ m ∈ segment s a b, saw (arg s N m)| ≤
      20000000000000*fareTax N*markV N*(1+Real.log N) := by
  let K := ⌊(a:ℝ)/markV N⌋₊
  have haN := hab.trans (hc.trans (Nat.sqrt_le_self _))
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨_,hu,huv,_⟩ := ruler_props hN
  have hf := fareTax_one hN
  have ha0 := allowance_positive hN
  have hV := hu.trans huv
  have hv := zero_lt_one.trans_le hV
  have hlog := Real.log_nonneg hN1
  have hkle : (K:ℝ) ≤ (a:ℝ)/markV N := Nat.floor_le (by positivity)
  have hka : K ≤ a := by exact_mod_cast hkle.trans (div_le_self (by positivity) hV)
  have hku : (a:ℝ) < ((K:ℝ)+1)*markV N := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one _)
  by_cases hk : 2 ≤ K
  · have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hk0 := zero_lt_one.trans_le hk1
    have hcard : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
        (by rw [Nat.card_Icc]; omega : (Icc a b).card ≤ 2*a))
    have hdiv : ((segment s a b).card:ℝ) / K ≤ 4 * markV N := by
      rw [div_le_iff₀ hk0]
      linarith only [hcard,hku,mul_le_mul_of_nonneg_right hk1 hv.le]
    have hp := full_prefix s hN ht (hk.trans hka) hab hb hc hkle
    have hl := Real.log_nonneg hk1
    have hl' := Real.log_le_log hk0 (by exact_mod_cast hka.trans haN : (K:ℝ) ≤ N)
    refine (signed_saw _ _ hk (by positivity) hp).trans ?_
    exact mul_le_mul (by unfold allowance;linarith only [hdiv,hv,le_mul_of_one_le_left hv.le hf]) (add_le_add le_rfl hl')
      (by positivity) (by positivity)
  · have hh : (K:ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
    refine (short_segment_bound s N a b hb).trans ?_
    have hf' := le_mul_of_one_le_left hv.le hf
    have hf'' := mul_nonneg (show 0≤ fareTax N*markV N by positivity) hlog
    linarith only [hku,hV,mul_le_mul_of_nonneg_right hh hv.le,hf',hf'']

set_option maxRecDepth 3500 in
theorem grid_sector (s : Sector) {N : ℕ} (hN : 2 ≤ N) (ht0 : 4096≤ ruler N) :
    |oscillation s N| ≤ outerC*markV N*(1+Real.log N)^12 := by
  let f : ℕ → ℝ := fun m => if owns s m then saw (arg s N m) else 0
  let B := 20000000000000*fareTax N*markV N*(1+Real.log N)
  have hu : 0 < markV N := by unfold markV ruler; positivity
  have hf := fareTax_one hN
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hB : 0 ≤ B := by unfold B;positivity
  have hh : ∀ i b : ℕ, b = N.sqrt/2^i → 1 ≤ b → |∑ m ∈ Icc (b/2+1) b, f m| ≤ B := by
    intro i b hb h1
    have hcap : b ≤ N.sqrt := hb.le.trans (Nat.div_le_self _ _)
    simpa only [f,segment,sum_filter] using
      grid_block s hN ht0 (show 1 ≤ b/2+1 by omega) (by omega) (by omega) hcap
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
    _ ≤ 20000000000000*(fareC*(1+Real.log N)^10)*markV N*(1+Real.log N)*
        (2/Real.log 2*(1+Real.log N)) := by
      unfold B
      have hh0 := fare_cap hN
      have hc := fare_pos
      gcongr
    _ = _ := by unfold outerC;ring

set_option maxRecDepth 3500 in
/-- Unconditional simultaneous pointwise bound; no exceptional N. -/
theorem grid_large {N : ℕ} (hN : 2 ≤ N) (ht : 4096≤ ruler N) :
    bothErrors N ≤ outerD*(N:ℝ)^((12:ℝ)/37)*(1+Real.log N)^12 := by
  rw [←(ruler_props hN).2.2.2.2.2.2.2]
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu := (ruler_props hN).2.1.trans (ruler_props hN).2.2.1
  have hl := Real.log_nonneg hx
  have hc0 : 1 ≤ markV N*(1+Real.log N)^12 :=
    one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
  have g := fun s => grid_sector s hN ht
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
  have hex : 0≤ arcD*4096^2*markV N*(1+Real.log N)^12 := by positivity
  unfold bothErrors outerD
  apply max_le <;> rw [abs_le] <;> constructor <;> linarith


end Rider

/- Simultaneous estimate valid for **every** integer N≥ 2, not an exceptional-set bound. -/
set_option maxRecDepth 3500 in
theorem uniform_12over37 {N : ℕ} (hN : 2 ≤ N) :
    bothErrors N ≤ Rider.outerD*(N:ℝ)^((12:ℝ)/37)*(1+Real.log N)^12 := by
  by_cases ht : 4096≤ ruler N
  · exact Rider.grid_large hN ht
  have ht' := (lt_of_not_ge ht).le
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤ N by omega)
  have h2 : (0:ℝ) < N := by positivity
  have h3 := Real.log_nonneg h1
  have h4 := Real.log_pos (by norm_num : (1:ℝ)< 2)
  have hc : 0< arcD := by unfold arcD arcC;positivity
  have ho := Rider.outer_pos.1
  have h5 := (ruler_props hN).1
  have hv := (ruler_props hN).2.2.2.2.2.2.2
  have hx : (N:ℝ)^((27:ℝ)/82) ≤ ruler N^122 := by
    unfold ruler
    rw [←Real.rpow_mul_natCast h2.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hz : ruler N^122 ≤ 4096^2*markV N := by
    rw [show ruler N^122=ruler N^2*markV N by unfold markV;ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' 2)
      (by unfold markV;positivity)
  have hcut : arcD*4096^2 ≤ Rider.outerD := by
    unfold Rider.outerD;linarith
  rw [←hv]
  have hv0 : 0< markV N := by unfold markV;positivity
  calc
    _ ≤ arcD*(N:ℝ)^((27:ℝ)/82)*(1+Real.log N)^2 := uniform_27over82 hN
    _ ≤ arcD*(4096^2*markV N)*(1+Real.log N)^12 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hx.trans hz) hc.le)
        (pow_le_pow_right₀ (by linarith : 1≤ 1+Real.log N) (by decide)) (by positivity) (by positivity)
    _ ≤ _ := by rw [←mul_assoc arcD];gcongr

set_option maxRecDepth 3500 in
theorem uniform_of_farey_epsilon {ε : ℝ} (hε : 145/15392 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := (ε-145/15392)/12
  have hd : 0 < δ := by unfold δ;linarith
  
  have hc := Rider.outer_pos.2
  refine ⟨Rider.outerD*(1+1/δ)^12,by positivity,fun N hN => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by positivity
  have hl := Real.log_nonneg h1
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  refine (uniform_12over37 hN).trans ?_
  calc
    _ ≤ Rider.outerD*(N:ℝ)^((12:ℝ)/37)*((1+1/δ)*(N:ℝ)^δ)^12 := by gcongr
    _ = Rider.outerD*(1+1/δ)^12*((N:ℝ)^((12:ℝ)/37)*((N:ℝ)^δ)^12) := by ring
    _ = _ := by
      rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
      congr 2
      unfold δ
      push_cast;ring

set_option maxRecDepth 3500 in
theorem frozen_on_farey_ranges :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → (145/15392 < ε ∨ N ∉ exceptions N) →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  have hh : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (145/15392 < ε ∨ N ∉ exceptions N) →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
    by_cases hwide : 145/15392 < ε
    · obtain ⟨C,hC,hbed⟩ := uniform_of_farey_epsilon hwide
      exact ⟨C,hC,fun N hN _ => hbed N hN⟩
    · refine ⟨1,one_pos,fun N hN h => ?_⟩
      have hgood := h.resolve_left hwide
      have ha : bothErrors N ≤ U N := le_of_not_gt (fun hb =>
        hgood (mem_exceptions.mpr ⟨hN,le_rfl,hb⟩))
      rw [one_mul]
      exact ha.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))
  obtain ⟨C,hC,hbed⟩ := hh
  exact ⟨C,hC,fun N hN h => max_le_iff.mp (hbed N hN h)⟩


end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
