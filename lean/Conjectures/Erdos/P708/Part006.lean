import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.Erdos.P708.Part001
import Conjectures.Erdos.P708.Part005

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- PairGrid.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
def below (y : ℝ) := (range (⌊y⌋₊+1)).filter Nat.Prime
def harmonic (y : ℝ) := ∑ r ∈ below y, (1:ℝ)/r
structure PrimeEstimates (L : ℝ → ℝ) (B : ℝ) : Prop where
  pi_hi : ∀ y : ℝ, 1 < y → ((below y).card:ℝ) ≤ y/L y*(1+3/(2*L y))
  pi_lo : ∀ y : ℝ, 17 ≤ y → y/L y ≤ ((below y).card:ℝ)
  sum_lo : ∀ y : ℝ, 1 < y → L (L y)+B-1/(2*(L y)^2) ≤ harmonic y
  sum_hi : ∀ y : ℝ, 286 ≤ y → harmonic y ≤ L (L y)+B+1/(2*(L y)^2)
  sum_mid : ∀ y : ℝ, 1 < y → harmonic y ≤ L (L y)+B+1/(L y)^2
structure LogRules (L : ℝ → ℝ) : Prop where
  pos : ∀ y : ℝ, 1 < y → 0 < L y
  mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → L x ≤ L y
  mul : ∀ {x y : ℝ}, 0 < x → 0 < y → L (x*y) = L x + L y
  tangent : ∀ {x y : ℝ}, 0 < x → 0 < y → L y - L x ≤ y/x - 1
  three : L 3 ≤ 11/10
  root : ∀ N : ℝ, 0 < N → ∃ y : ℝ, 0 < y ∧ y*y = N
variable {N p r : ℕ} {x y B : ℝ} {L : ℝ → ℝ}
theorem mem_below (hy : 0 ≤ y) : r ∈ below y ↔ r.Prime ∧ (r:ℝ) ≤ y := by
  simp only [below,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hy,and_comm]
theorem grid_le (hy : 0 < y) (he : y*y = N) :
    (pairProducts p N).card ≤
      ∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card := by
  let F := fun r : ℕ ↦ (below ((N:ℝ)/r)).image (fun s ↦ r*s)
  have hs : pairProducts p N ⊆ (below y \ below p).biUnion F := by
    intro b hb
    obtain ⟨hm,r,s,hr,hs,hpr,hrs,rfl⟩ := mem_filter.mp hb
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr.pos
    have hlu : (r:ℝ)*s ≤ N := by exact_mod_cast (mem_Icc.mp hm).2
    have hrl : (r:ℝ) ≤ y := by
      have hlt : (r:ℝ)<s := by exact_mod_cast hrs
      by_contra! hn
      nlinarith
    refine mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨(mem_below hy.le).mpr ⟨hr,hrl⟩,?_⟩,
      mem_image.mpr ⟨s,(mem_below (by positivity)).mpr ⟨hs,?_⟩,rfl⟩⟩
    · intro h
      have := ((mem_below (by positivity)).mp h).2
      exact hpr.not_ge (by exact_mod_cast this)
    · rw [le_div_iff₀ hr0,mul_comm]
      exact hlu
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (fun _ _ ↦ card_image_le)))
theorem grid_sum (hle : (p:ℝ) ≤ y) :
    (∑ r ∈ below y \ below p, (1:ℝ)/r) = harmonic y - harmonic p := by
  have hs : below p ⊆ below y := by
    intro q h
    obtain ⟨hq,hl⟩ := (mem_below (by positivity)).mp h
    exact (mem_below ((Nat.cast_nonneg _).trans hle)).mpr ⟨hq,hl.trans hle⟩
  exact eq_sub_of_add_eq (sum_sdiff hs)
end
end Erdos708.ProductClock
end

-- PairNormalize.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem PrimeEstimates.point (H : PrimeEstimates L B) (D : LogRules L)
    (hy : 1 < y) (he : y*y = N) (hr : r ∈ below y) :
    L N / N * (below ((N:ℝ)/r)).card ≤ 2*(1+3/L N)*(1/r) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨hr',hry⟩ := (mem_below hy0.le).mp hr
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr'.pos
  have hN : 0 < (N:ℝ) := he ▸ mul_pos hy0 hy0
  have hle : y ≤ (N:ℝ)/r := by
    rw [le_div_iff₀ hr0,← he]
    exact mul_le_mul_of_nonneg_left hry hy0.le
  have hlog : L N = L y + L y := by rw [←he,D.mul hy0 hy0]
  have hL : 0 < L N := by linarith [D.pos y hy]
  have hl : L N / 2 ≤ L ((N:ℝ)/r) := by linarith [D.mono hy0 hle]
  have hpos : 0 < L ((N:ℝ)/r) := by linarith
  refine (mul_le_mul_of_nonneg_left (H.pi_hi _ (hy.trans_le hle))
    (div_pos hL hN).le).trans ?_
  have h1 : (N:ℝ)/r/L ((N:ℝ)/r) ≤ (N:ℝ)/r/(L N/2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hl
  have h2 : 3/(2*L ((N:ℝ)/r)) ≤ 3/L N :=
    div_le_div_of_nonneg_left (by norm_num) hL (by linarith)
  calc
    _ ≤ L N / N * ((N:ℝ)/r/(L N/2)*(1+3/L N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1 (add_le_add_right h2 _) (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp
theorem PrimeEstimates.normalize (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 1 < p) (hle : (p:ℝ) ≤ y) (he : y*y = N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(harmonic y - harmonic p) := by
  have hy : 1 < y := lt_of_lt_of_le (by exact_mod_cast hp) hle
  have hy0 : 0 < y := by linarith
  have hN : 1 < (N:ℝ) := by nlinarith
  have hL := D.pos _ hN
  have hc := grid_le (p := p) hy0 he
  rw [← grid_sum hle,Finset.mul_sum]
  calc
    _ = L N / N * (pairProducts p N).card := by ring
    _ ≤ L N / N * (↑(∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ r ∈ below y \ below p, L N / N * (below ((N:ℝ)/r)).card := by rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := sum_le_sum (fun r hr ↦ H.point D hy he (mem_sdiff.mp hr).1)
end
end Erdos708.ProductClock
end

-- PairHarmonic.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem LogRules.root_at (D : LogRules L) (hp : 1 < p) (hw : p^2 < N) :
    ∃ y : ℝ, (p:ℝ) ≤ y ∧ y*y = N ∧ L y = L N / 2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨y,hy,he⟩ := D.root _ hn
  have hpn : (p:ℝ)^2 < N := by exact_mod_cast hw
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  refine ⟨y,?_,he,?_⟩
  · nlinarith
  rw [← he,D.mul hy hy]
  ring
theorem PrimeEstimates.reciprocal (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 1 < x) (hle : x ≤ y) {a : ℝ} (ha : 0 < a)
    (hh : harmonic y ≤ L (L y) + B + a / (L y)^2) :
    harmonic y - harmonic x ≤ L (L y) - L (L x) + (a+1/2)/(L x)^2 := by
  have hx' := D.pos _ hx
  have hl := D.mono (show 0 < x by linarith) hle
  have hs : (L x)^2 ≤ (L y)^2 := by gcongr
  have hu := div_le_div_of_nonneg_left ha.le (show 0 < (L x)^2 by positivity) hs
  have he : (a+1/2)/(L x)^2 = a/(L x)^2 + 1/(2*(L x)^2) := by ring
  linarith only [he,hu,hh,H.sum_lo _ hx]
theorem PrimeEstimates.mid_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 1 < x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L (L y / L x) + (3/2)/(L x)^2 := by
  have hx' := D.pos _ hx
  have hy := D.pos _ (hx.trans_le hle)
  have he : L (L y / L x) + L (L x) = L (L y) := by
    rw [← D.mul (div_pos hy hx') hx',div_mul_cancel₀ _ hx'.ne']
  have hh := H.reciprocal D hx hle (by norm_num : (0:ℝ) < 1) (H.sum_mid y (hx.trans_le hle))
  rw [show (1:ℝ)+1/2=3/2 by norm_num] at hh
  linarith only [he,hh]
theorem PrimeEstimates.large_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 286 ≤ x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L y / L x - 1 + (1/L x)^2 := by
  have hx1 : 1 < x := by linarith
  have hh := H.sum_hi y (hx.trans hle)
  rw [show 1/(2*(L y)^2) = (1/2)/(L y)^2 by ring] at hh
  have hu := H.reciprocal D hx1 hle (by norm_num : (0:ℝ) < 1/2) hh
  rw [show (1/2+1/2)/(L x)^2 = (1/L x)^2 by ring] at hu
  exact hu.trans (add_le_add_left (D.tangent (D.pos _ hx1) (D.pos _ (hx1.trans_le hle))) _)
end
end Erdos708.ProductClock
end

-- PairShort.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem PrimeEstimates.mid (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(L (L N/(2*L p)) + (3/2)/(L p)^2) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.mid_sum D hp' hle
  rw [hlog,show L N / 2 / L p = L N / (2*L p) by ring] at hm
  have hpos : 0 < L N := by linarith [D.pos y (hp'.trans_le hle)]
  exact (H.normalize D hp1 hle he).trans (mul_le_mul_of_nonneg_left hm (by positivity))
theorem short_constant (hx : 92/10 < x) (hw : 2*x ≤ w) :
    2*(1+3/w)*(w/2/x - 1 + (1/x)^2) ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2 := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : 2*(1+3/w) ≤ 2328/1000 := by
    have h : 3/w ≤ 164/1000 := (div_le_iff₀ hw0).mpr (by linarith)
    linarith
  have h2 : 0 ≤ w/2/x-1+(1/x)^2 := by
    have h : 1 ≤ w/2/x := (le_div_iff₀ hx0).mpr (by linarith)
    linarith [sq_nonneg (1/x)]
  refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
  exact le_of_eq (by ring)
theorem PrimeEstimates.short (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 10000 < p) (hL : 92/10 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      1164/1000*(L N/L p-2)+2328/1000*(1/L p)^2 := by
  have hp1 : 1 < p := by omega
  have hp' : (286:ℝ) ≤ p := by exact_mod_cast (show 286 ≤ p by omega)
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.large_sum D hp' hle
  have hly := D.mono (show (0:ℝ)<p by linarith) hle
  have hw' : 2*L p ≤ L N := by linarith
  have hpos : 0 < L N := by linarith
  rw [hlog] at hm
  exact (H.normalize D hp1 hle he).trans ((mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*(1+3/L N) by positivity)).trans (short_constant hL hw'))
end
end Erdos708.ProductClock
end

-- PairLong.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem lost_primes (p N : ℕ) : (below N).card ≤ (largePrimes p N).card + p := by
  have hs : below N ⊆ largePrimes p N ∪ Icc 1 p := by
    intro q hq
    obtain ⟨hp,hm⟩ := (mem_below (by positivity)).mp hq
    have hN : q ≤ N := by exact_mod_cast hm
    rcases le_or_gt q p with h|h
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp.pos,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hN⟩,hp,h⟩)
  exact (card_le_card hs).trans (by simpa [Nat.card_Icc] using card_union_le (largePrimes p N) (Icc 1 p))
theorem LogRules.long_loss (D : LogRules L) (hx : 3 ≤ x) (hy : x^3 ≤ y) :
    L y * x ≤ 37/100*y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlog : L (x^3) = 3 * L x := by
    rw [pow_succ,sq,D.mul (by positivity) hx0,D.mul hx0 hx0]; ring
  have hbase : 3 * L x ≤ 37/100*x^2 := by
    have h := D.tangent (x := 3) (by norm_num) hx0
    nlinarith [D.three,sq_nonneg (x-3)]
  have h := D.tangent (show 0 < x^3 by positivity) hy0
  have hdiff : (y/x^3-1)*x ≤ 37/100*(y-x^3) := by
    have hx2 : 1 ≤ 37/100*x^2 := by nlinarith
    calc
      _ = (y-x^3)/x^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : 0 < x^2)]
        nlinarith [mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonneg_right (show L y ≤ 37/100*x^2+(y/x^3-1) by
    linarith) hx0.le]
theorem PrimeEstimates.long (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 3 ≤ p) (hw : p^3 ≤ N) :
    63/100 ≤ L N * ((largePrimes p N).card/(N:ℝ)) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hw' : (p:ℝ)^3 ≤ N := by exact_mod_cast hw
  have hN : (17:ℝ) ≤ N := by
    have hc : (3:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr
    linarith
  have hL := D.pos (N:ℝ) (by linarith)
  have h0 : 0 < (N:ℝ) := by linarith
  have hpi := (div_le_iff₀ hL).mp (H.pi_lo _ hN)
  have hl := D.long_loss hp' hw'
  have hc : ((below N).card:ℝ) ≤ (largePrimes p N).card + (p:ℝ) := by
    exact_mod_cast lost_primes p N
  rw [← mul_div_assoc,le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_right hc hL.le]
end
end Erdos708.ProductClock
end

-- DoubleClockConstants.lean
section
namespace Erdos708.Double.ClockConstants
theorem shifted_parameter {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (hv : 2 ≤ v) (hv' : v ≤ 3)
    (ha : 1-u^2/2 ≤ α) :
    v+4/5*u+6*u^2 ≤ α*(v+4/5*u+8*α*u^2) := by
  have hv0 : 0 ≤ v := by linarith
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  have haV : (1-u^2/2)*v ≤ α*v := mul_le_mul_of_nonneg_right ha hv0
  have haU : (1-u^2/2)*u ≤ α*u := mul_le_mul_of_nonneg_right ha hu
  have hsq : 1-u^2 ≤ α^2 := by nlinarith [sq_nonneg (α-1)]
  have ha2U : (1-u^2)*u^2 ≤ α^2*u^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg u)
  have hV : u^2*v ≤ 3*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg u)]
  have hU : (4/10 : ℝ)*u + 8*u^2 ≤ 1/2 := by nlinarith
  have hMul : ((4/10 : ℝ)*u + 8*u^2)*u^2 ≤ (1/2)*u^2 :=
    mul_le_mul_of_nonneg_right hU (sq_nonneg u)
  nlinarith only [haV,haU,ha2U,hV,hMul]
theorem short_log_argument {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 5/46)
    (hv : 2 ≤ v) (hv' : v ≤ 3) :
    0 ≤ v-2+4/5*u+6*u^2 ∧ v-2+4/5*u+6*u^2 ≤ 29/25 := by
  have hn : 0 ≤ u^2 := sq_nonneg _
  have hu2 : u^2 ≤ (5/46 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 5/46 by linarith)]
  constructor <;> linarith
theorem short_payment {u v : ℝ} (hu : 0 < u) (hv : 2 ≤ v) :
    (1164/1000 : ℝ)*(v-2)+(2328/1000)*u^2 <
      (91/100)*((13/10)*(v-2+4/5*u+6*u^2)-(3/10)*u^2) := by
  nlinarith [sq_nonneg u]
theorem long_payment {discrep loss : ℝ} (hd : discrep ≤ 63/100)
    (hl : loss ≤ 5/100) :
    discrep < 1-loss := by linarith
theorem clock_shift_cap {ell : ℝ} (he : 91/10 ≤ ell) :
    (51/100 : ℝ) < (62/10000)*ell^2 := by
  have h := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ ell + 91/10 by linarith)
  nlinarith
theorem terminal_trapezoid_slack {h a b : ℝ} (hh : 900 ≤ h)
    (ha : a ≤ (51/100)*(100*(3+8)/7))
    (hb : b ≤ 3*(1001/1000)*h) :
    a+b < 5*h := by linarith
theorem reciprocal_child_loss {u α : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (ha : 1-u^2/2 ≤ α) :
    (1/2 : ℝ) < (51/100)*α^2 := by
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  nlinarith [sq_nonneg (α-1)]
theorem short_parameter_upper {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (hv0 : 0 ≤ v) (hv : v ≤ 3)
    (ha0 : 0 ≤ α) (ha : α ≤ 1+u^2/2) :
    α*(v+4/5*u+8*α*u^2) < 33/10 := by
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  have hα : α ≤ (101/100 : ℝ) := by linarith
  have halpha : α*u^2 ≤ (101/100 : ℝ)*(11/100)^2 :=
    mul_le_mul hα hu2 (sq_nonneg u) (by norm_num)
  have hp : 0 ≤ v+4/5*u+8*α*u^2 := by nlinarith [mul_nonneg ha0 (sq_nonneg u)]
  have h : v+4/5*u+8*α*u^2 ≤ (16/5 : ℝ) := by linarith
  have hf := mul_le_mul hα h hp (show 0 ≤ (101/100 : ℝ) by norm_num)
  linarith
theorem short_width_ratio {w c : ℝ} (hw : 92/5 ≤ w) (hc : c ≤ 17/10) :
    (91/100 : ℝ)*(w+c) < w := by linarith
theorem short_h_cost {t h α : ℝ}
    (ht : t ≤ 33/10) (hh0 : 0 ≤ h) (hh : h ≤ 85/1000)
    (ha0 : 0 ≤ α) (ha : α ≤ 101/100) :
    t*h*α^2 < 3/10 := by
  have hth : t*h ≤ (33/10 : ℝ)*(85/1000) :=
    mul_le_mul ht hh hh0 (by norm_num)
  have ha2 : α^2 ≤ (101/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ α + 101/100 by linarith)]
  have z := mul_le_mul hth ha2 (sq_nonneg α)
    (show 0 ≤ (33/10 : ℝ)*(85/1000) by norm_num)
  linarith
theorem tail_rational_bounds :
    (8/7 : ℝ)^8 < 8 ∧ (9/(9-10062/10000) : ℝ)^8 < 3 ∧
    (9/(9-20062/10000) : ℝ)^8 < 8 ∧ (85/1000 : ℝ)*(32/10)^8 > 900 := by
  norm_num
end Erdos708.Double.ClockConstants
end

-- ClockPayment.lean
section
namespace Erdos708.ProductClock
open Erdos708.Double.ClockConstants
noncomputable section
structure Terminal (g f h : ℝ → ℝ) (κ : ℝ) : Prop where
  hcap : ∀ t, 0 ≤ h t ∧ h t ≤ 85/1000
  short : ∀ t y : ℝ, 0 ≤ y → y ≤ 29/25 → 2+y ≤ t → t ≤ 33/10 →
    13/10*y ≤ t*(κ - g t)
  long : ∀ t : ℝ, 3 ≤ t → t*(g t + f t) ≤ 62/100 ∧ t*h t ≤ 28/100
namespace PrimeStep
variable {a b x p w κ : ℝ} {g f h : ℝ → ℝ}
theorem shapes (r : PrimeStep a b x p) :
    0 < 1/x ∧ 1/x ≤ 5/46 ∧ 0 < x*a ∧ 1-(1/x)^2/2 ≤ x*a ∧
      x*a ≤ 1+(1/x)^2/2 ∧ x*a ≤ 101/100 := by
  have hx := r.logLarge
  have hx0 : 0 < x := by linarith
  have hx1 : 1/x ≤ 5/46 := (div_le_iff₀ hx0).mpr (by linarith)
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hu := (mul_le_mul_of_nonneg_right hab hx0.le).trans r.upper
  have h1 : (1/x)^2/2 = 1/(2*x^2) := by field_simp
  have h2 := mul_self_le_mul_self (show 0 ≤ 1/x by positivity) hx1
  refine ⟨by positivity,hx1,by positivity,?_,?_,?_⟩
  · linarith only [h1,r.lower]
  · linarith only [h1,hu]
  · nlinarith only [h1,hu,h2]
theorem shift (r : PrimeStep a b x p) (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    0 ≤ w/x-2+4/5*(1/x)+6*(1/x)^2 ∧
    w/x-2+4/5*(1/x)+6*(1/x)^2 ≤ 29/25 ∧
    2+(w/x-2+4/5*(1/x)+6*(1/x)^2) ≤ time (w+4/5) a ∧
    time (w+4/5) a ≤ 33/10 := by
  obtain ⟨hu,hu',ha,hα,hα',_⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hv' : w/x ≤ 3 := (div_le_iff₀ hx0).mpr hw'
  have hu1 : 1/x ≤ 11/100 := by linarith
  obtain ⟨hy,hy'⟩ := short_log_argument hu.le hu' hv hv'
  have he : time (w+4/5) a = (x*a)*(w/x+4/5*(1/x)+8*(x*a)*(1/x)^2) := by
    unfold time
    field_simp
  rw [he]
  exact ⟨hy,hy',by linarith only [shifted_parameter hu.le hu1 hv hv' hα],
    (short_parameter_upper hu.le hu1 (by linarith) hv' ha.le hα').le⟩
theorem short_gain (r : PrimeStep a b x p) (P : Terminal g f h κ)
    (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    1164/1000*(w/x-2)+2328/1000*(1/x)^2 <
      w*(a*κ - charge g h (w+4/5) a) := by
  obtain ⟨hy,hy',ht,ht'⟩ := r.shift hw hw'
  obtain ⟨hu,_,hα,_,_,hα'⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hpay := short_payment hu hv
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+4/5) a
  have hlow := P.short _ _ hy hy' ht ht'
  obtain ⟨hh,hh'⟩ := P.hcap t
  have hcost := short_h_cost ht' hh hh' hα.le hα'
  have hcancel : t * h t * (x*a)^2 * (1/x)^2 = t*h t * a^2 := by field_simp
  have hsmall : t*h t*a^2 ≤ 3/10*(1/x)^2 := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_right hcost.le (sq_nonneg _)
  let v := a*κ - charge g h (w+4/5) a
  have hv1 : (w+(4/5+8*a))*v = t*(κ-g t) - t*h t*a^2 := by
    unfold v charge t time
    ring
  have hzz : 1164/1000*(w/x-2)+2328/1000*(1/x)^2 <
      91/100 * ((w+(4/5+8*a))*v) := by
    change 13/10* _ ≤ t*(κ-g t) at hlow
    linarith only [hpay,hlow,hsmall,hv1]
  have hvpos : 0 ≤ v := by
    have ht0 : 0 ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2 := by
      linarith only [hv,sq_nonneg (1/x)]
    have ht1 : 0 < (w+(4/5+8*a))*v := by linarith only [ht0,hzz]
    exact (pos_of_mul_pos_right ht1 (by linarith)).le
  have hr := short_width_ratio (show 92/5 ≤ w by linarith [r.logLarge])
    (show 4/5+8*a ≤ 17/10 by linarith)
  exact hzz.trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr.le hvpos)
theorem long_time (r : PrimeStep a b x p) (hw : 3*x ≤ w) :
    3 ≤ time (w+4/5) a := by
  have hx := r.logLarge
  have he : 3*x/x = 3 := by field_simp
  have ha := r.bounds.1
  have h1 := (r.shift (show 2*x ≤ 3*x by linarith) le_rfl).2.2.1
  have hu := r.shapes.1
  rw [he] at h1
  unfold time at *
  linarith only [h1,hu,sq_nonneg (1/x),mul_le_mul_of_nonneg_left hw ha.le]
theorem long_gap (r : PrimeStep a b x p) (P : Terminal g f h κ)
    (hw : 3*x ≤ w) :
    w*(charge g h (w+4/5) a + charge f h (w+4/5) a) ≤ 63/100 := by
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+4/5) a
  let v := charge g h (w+4/5) a + charge f h (w+4/5) a
  have ht := r.long_time hw
  obtain ⟨hgf,hh⟩ := P.long _ ht
  have hsq := mul_self_le_mul_self ha.le (hab.trans hb)
  have h1 : (w+(4/5+8*a))*v = t*(g t+f t)+2*(t*h t)*a^2 := by
    unfold v charge t time
    ring
  have h2 : (w+(4/5+8*a))*v ≤ 63/100 := by
    change t*(g t+f t) ≤ 62/100 at hgf
    change t*h t ≤ 28/100 at hh
    linarith only [hgf,mul_le_mul_of_nonneg_right hh (sq_nonneg a),hsq,h1]
  change w*v ≤ _
  have hw0 : 0 < w := by linarith [r.logLarge]
  rcases le_or_gt v 0 with hv | hv
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hw0.le hv]
  · linarith only [mul_pos (show 0 < 4/5+8*a by positivity) hv,h2]
end PrimeStep
end
end Erdos708.ProductClock
end

-- ClockCompare.lean
section
namespace Erdos708.ProductClock.SignedBound
theorem compare {g f h L : ℝ → ℝ} {a b x p N w κ z target source need : ℝ}
    {E : ℝ → ℝ → ℝ}
    (B : SignedBound g f h L a E) (P : Terminal g f h κ) (r : PrimeStep a b x p)
    (hN : 0 < N) (hw : 2*x ≤ w) (hL : L N = w+4/5)
    (ht : E z N = a*κ-target/N) (hu : E 1 N = a*κ-source/N)
    (hshort : w ≤ 3*x → w*(need/N) ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2)
    (hlong : 3*x ≤ w → 63/100 ≤ w*((source-need)/N)) :
    need ≤ target := by
  have hw0 : 0 < w := by linarith [r.logLarge]
  have low := B.lower z N hN
  rw [ht,hL] at low
  have aux : w*(need/N) ≤ w*(target/N) := by
    rcases le_total w (3*x) with h1 | h1
    · have hp := r.short_gain P hw h1
      have h2 := mul_le_mul_of_nonneg_left low hw0.le
      linarith only [hshort h1,hp,h2]
    · have hact : 19/20 ≤ time (L N) a := by
        rw [hL]
        linarith only [r.long_time h1]
      have up := B.upper 1 N hN hact
      rw [hu,hL] at up
      have h2 := r.long_gap P h1
      have h3 := hlong h1
      rw [sub_div] at h3
      linarith only [h2,h3,mul_le_mul_of_nonneg_left low hw0.le,
        mul_le_mul_of_nonneg_left up hw0.le]
  exact (div_le_div_iff_of_pos_right hN).mp (le_of_mul_le_mul_left aux hw0)
end Erdos708.ProductClock.SignedBound
end

-- ClockRough.lean
section
namespace Erdos708.ProductClock
open Erdos708.Double.Problem
noncomputable section
theorem count_int (p N : ℕ) (z : ℤ) : count p z N = (survivors p N z).card := by
  unfold count sift survivors
  rw [Int.ceil_intCast,←Int.cast_natCast (R := ℝ) N,←Int.cast_add,Int.ceil_intCast]
  rfl
theorem error_int {κ : ℝ} (hκ : 0 < κ) (p N : ℕ) (z : ℤ) :
    error (density p) p z N = density p / κ * κ - (survivors p N z).card / (N:ℝ) := by
  unfold error
  rw [div_mul_cancel₀ _ hκ.ne',count_int]
structure Cost (p N : ℕ) (x w : ℝ) : Prop where
  short : N ≤ p^3 →
    w * ((pairProducts p N).card / (N:ℝ)) ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2
  long : p^3 ≤ N → 63/100 ≤ w * ((largePrimes p N).card / (N:ℝ))
structure Scale (log : ℝ → ℝ) : Prop where
  step : ∀ p : ℕ, 10000 < p → p.Prime → ∀ T : ℝ, 0 < T → log (T/p) = log T - log p
  lower : ∀ p N : ℕ, 10000 < p → p^2 < N → 2*log p ≤ log N
  middle : ∀ p N : ℕ, 10000 < p → p^2 < N → (log N ≤ 3*log p ↔ N ≤ p^3)
  upper : ∀ p N : ℕ, 10000 < p → p^2 < N → (3*log p ≤ log N ↔ p^3 ≤ N)
variable {κ : ℝ} {g f h log : ℝ → ℝ}
theorem large_cutoff (E : Estimates κ log) (S : Scale log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (term : Terminal g f h κ)
    (base : SignedBound g f h (fun T ↦ log T + 4/5)
      (density 10000 / κ) (error (density 10000) 10000))
    {p N : ℕ} (hp : p.Prime) (hg : 10000 < p) (hw : p^2 < N)
    (H : Cost p N (log p) (log N)) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have B := sieve_chain E D A init base (by
    intro r hr hr' T hT
    rw [S.step _ hr hr' _ hT]
    ring) hg.le
  have r : PrimeStep (density p/κ) (density (p-1)/κ) (log p) p := by
    cases p with
    | zero => omega
    | succ n => exact E.step (by omega) hp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv := S.lower _ _ hg hw
  have hl : 0 < log N := by linarith [r.logLarge]
  have he := error_int E.pos p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare term r hN hv rfl (error_int E.pos _ _ z) he ?_ ?_
  · intro hq
    have hc := (S.middle _ _ hg hw).mp hq
    apply le_trans _ (H.short hc)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc := (S.upper _ _ hg hw).mp hq
    apply (H.long hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)
end
end Erdos708.ProductClock
end

-- PairCost.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem PrimeEstimates.cost (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 10000 < p) (hL : 92/10 < L p) (hw : p^2 < N) :
    Cost p N (L p) (L N) :=
  ⟨fun _ ↦ H.short D hp hL hw,H.long D (by omega)⟩
theorem LogRules.div (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    L (x/y) = L x - L y := by
  rw [eq_sub_iff_add_eq,← D.mul (div_pos hx hy) hy,div_mul_cancel₀ _ hy.ne']
theorem LogRules.compare (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    L x ≤ L y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, D.mono hx⟩
  by_contra! hn
  have h1 := D.pos _ ((one_lt_div hy).mpr hn)
  rw [D.div hx hy] at h1
  exact not_lt_of_ge h (sub_pos.mp h1)
theorem LogRules.cube (D : LogRules L) (hx : 0 < x) : L (x^3) = 3*L x := by
  rw [pow_succ,sq,D.mul (by positivity) hx,D.mul hx hx]
  ring
theorem LogRules.scale (D : LogRules L) : Scale L := by
  constructor
  · intro p _ hp T ht
    exact D.div ht (by exact_mod_cast hp.pos)
  · intro p N hp hw
    have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hl : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
    have hm := D.mono (show 0 < (p:ℝ)^2 by positivity) hl
    rw [sq,D.mul hp0 hp0] at hm
    linarith
  · intro p N hp hw
    have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← D.cube hp0,D.compare hn0 (by positivity)]
    norm_cast
  intro p N hp hw
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← D.cube hp0,D.compare (by positivity) hn0]
  norm_cast
end
end Erdos708.ProductClock
end
