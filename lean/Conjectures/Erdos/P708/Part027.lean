import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.Erdos.P708.Part026

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- PairSlim.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem PrimeEstimates.sharp_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 286 ≤ x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L (L y / L x) + (1/L x)^2 := by
  have hx1 : 1 < x := by linarith
  have hh := H.sum_hi y (hx.trans hle)
  rw [show 1/(2*(L y)^2) = (1/2)/(L y)^2 by ring] at hh
  have hu := H.reciprocal D hx1 hle (by norm_num : (0:ℝ) < 1/2) hh
  rw [show (1/2+1/2)/(L x)^2 = (1/L x)^2 by ring] at hu
  rw [D.div (D.pos _ (hx1.trans_le hle)) (D.pos _ hx1)]
  exact hu
theorem PrimeEstimates.slim (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 600 < p) (hL : 639/100 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      247/100*(L (L N/(2*L p)) + (1/L p)^2) := by
  have hp1 : 1 < p := by omega
  have hp' : (286:ℝ) ≤ p := by exact_mod_cast (show 286 ≤ p by omega)
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.sharp_sum D hp' hle
  rw [hlog,show L N / 2 / L p = L N / (2*L p) by ring] at hm
  have hly := D.mono (show (0:ℝ)<p by linarith) hle
  have hpos : 0 < L N := by linarith
  have hh : 0 ≤ harmonic y - harmonic p := by
    rw [← grid_sum hle]
    exact sum_nonneg (fun _ _ ↦ by positivity)
  have h1 : 2*(1+3/L N) ≤ 247/100 := by
    have h : 3/L N ≤ 47/200 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  exact (H.normalize D hp1 hle he).trans (mul_le_mul h1 hm hh (by norm_num))
theorem PrimeEstimates.small (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 5 ≤ p) (hu : p < 41) (hw : p^2 < N) (hw' : N ≤ p^3)
    (j : ℕ) (hj : 4*L N ≤ (j:ℝ)+1) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(∑ r ∈ (Icc (p+1) 600).filter
        (fun r : ℕ ↦ r.Prime ∧ 8*L r ≤ (j:ℝ)+1), (1:ℝ)/r) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hy := hp'.trans_le hle
  have hpos : 0 < L N := by linarith [D.pos y hy]
  have hu' : p^3 ≤ 40^3 := Nat.pow_le_pow_left (by omega) _
  have hN : (N:ℝ) ≤ 40^3 := by exact_mod_cast hw'.trans hu'
  have hy' : y ≤ 600 := by nlinarith
  apply (H.normalize D hp1 hle he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← grid_sum hle]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro r hr
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
  obtain ⟨hrp,hry⟩ := (mem_below (show 0 ≤ y by linarith)).mp hr
  have hgt : (p:ℝ) < r := lt_of_not_ge (fun h ↦
    hn ((mem_below (by positivity)).mpr ⟨hrp,h⟩))
  have hl : p < r := by exact_mod_cast hgt
  have hb : r ≤ 600 := by exact_mod_cast hry.trans hy'
  have hrl := D.mono (show 0 < (r:ℝ) by linarith) hry
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hb⟩,hrp,by linarith⟩
theorem no_pair_three (hw : N ≤ 3^3) : pairProducts 3 N = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hm,r,s,hr,hs,hpr,hrs,rfl⟩ := mem_filter.mp hb
  have hr4 : r ≠ 4 := by
    intro h
    rw [h] at hr
    exact (by decide : ¬Nat.Prime 4) hr
  have hmin : 5*6 ≤ r*s := Nat.mul_le_mul (by omega) (by omega)
  have := (mem_Icc.mp hm).2
  omega
end
end Erdos708.ProductClock
end

-- PairFold.lean
section
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section
variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem odd_covered {q : ℕ} (h : q.Prime) (hl : 3 ≤ q) (hu : q ≤ 600) :
    q ∈ oddPrimes := by
  have hodd : oddPrimes = (List.range 601).filter (fun n ↦ decide (3 ≤ n) && prime600 n) := by
    decide +kernel
  rw [hodd,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,hl,prime600_iff.mpr ⟨h,hu⟩⟩
def foldCost (p j v q : ℕ) :=
  if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v
theorem sum_fold (a : List ℕ) (v : ℕ) (T : Finset ℕ)
    (h : ∀ q ∈ T, q ∈ a ∧ p < q ∧ 8*loLog q ≤ (j+1)*S) :
    val v + (∑ q ∈ T, (1:ℝ)/q) ≤ val (a.foldl (foldCost p j) v) := by
  induction a generalizing v T with
  | nil =>
    have hh : T = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun q hq ↦ List.not_mem_nil (h q hq).1)
    simp [hh]
  | cons b a ih =>
    rw [List.foldl_cons]
    have hi := ih (foldCost p j v b) (T.erase b) (by
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hm,hr⟩ := h _ hq
      exact ⟨(List.mem_cons.mp hm).resolve_left hne,hr⟩)
    apply le_trans _ hi
    by_cases hb : b ∈ T
    · have hv := (h b hb).2
      have h1 := val_up S (show 0 < b by omega)
      have he : val S = 1 := div_self S_pos.ne'
      rw [he] at h1
      rw [foldCost,ite_eq_left hv,val_add,←sum_erase_add _ _ hb]
      linarith
    rw [erase_eq_of_notMem hb]
    apply add_le_add_left
    apply val_mono
    unfold foldCost
    split <;> omega
theorem small_fold (h5 : 5 ≤ p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    (∑ q ∈ (Icc (p+1) 600).filter (fun q : ℕ ↦ q.Prime ∧ 8*L q ≤ (j:ℝ)+1), (1:ℝ)/q) ≤
      val (oddPrimes.foldl (foldCost p j) 0) := by
  rw [← zero_add (∑ q ∈ _, _),show (0:ℝ) = val 0 by simp [val]]
  apply sum_fold
  intro q hq
  obtain ⟨hm,hp,hu⟩ := mem_filter.mp hq
  obtain ⟨hgt,hle⟩ := mem_Icc.mp hm
  have h3 : 3 ≤ q := by omega
  refine ⟨odd_covered hp h3 hle,hgt,?_⟩
  have hr := (hl q hp h3 hle).1
  unfold val at hr
  have hd := (div_le_iff₀ S_pos).mp hr
  have hh := mul_le_mul_of_nonneg_right hu S_pos.le
  exact_mod_cast (show 8*(loLog q:ℝ) ≤ ((j:ℝ)+1)*S by linarith)
end
end Erdos708.Slim
end

-- PairSlimLinear.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
theorem PrimeEstimates.slimLinear (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 600 < p) (hL : 639/100 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      1235/1000*(L N/L p - 2) + 247/100*(1/L p)^2 := by
  have hp1 : 1 < p := by omega
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hx : 0 < L p := by linarith
  have hy := D.mono (show 0 < (p:ℝ) by exact_mod_cast (show 0 < p by omega)) hle
  have hn : 0 < L N := by linarith
  have hu := D.tangent hx (show 0 < L N / 2 by positivity)
  rw [← D.div (show 0 < L N / 2 by positivity) hx,
    show L N / 2 / L p = L N / (2*L p) by ring] at hu
  refine (H.slim D hp hL hw).trans ?_
  have h := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 247/100)
  rw [show L N / (2*L p) = L N/L p/2 by ring] at h
  rw [show L N / (2*L p) = L N/L p/2 by ring]
  linarith only [h]
end
end Erdos708.ProductClock
end

-- PairCubic.lean
section
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}
def poly (t : ℝ) := t - t^2/2 + t^3/3
theorem poly_mono (hle : x ≤ y) : poly x ≤ poly y := by
  have h : 0 ≤ (y-x)*((x-1/2)^2 + (x-1/2)*(y-1/2) + (y-1/2)^2 + 9/4) :=
    mul_nonneg (by linarith) (by
      nlinarith [sq_nonneg (x+y-1),sq_nonneg (x-1/2),sq_nonneg (y-1/2)])
  unfold poly
  linarith only [h]
theorem LogRules.mesh (D : LogRules L) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    L (1+n*d) ≤ poly (n*d) + n*d^2/2 := by
  induction n with
  | zero =>
    have h := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    rw [mul_one] at h
    norm_num [poly]
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    let u := (n:ℝ)*d
    have hu : 0 ≤ u := by unfold u; positivity
    have ht := D.tangent (by positivity : 0 < 1+u) (by positivity : 0 < 1+(u+d))
    have he : (1+(u+d))/(1+u) - 1 ≤ d*(1-u+u^2) := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 1+u)]
      linarith only [show 0 ≤ d*u^3 by positivity]
    change L (1+(u+d)) ≤ poly (u+d) + ((n:ℝ)+1)*d^2/2
    change L (1+u) ≤ poly u + n*d^2/2 at ih
    unfold poly at *
    linarith only [ih,ht,he,show 0 ≤ u*d^2 by positivity,show 0 ≤ d^3 by positivity]
theorem LogRules.cubic (D : LogRules L) (hx : 0 ≤ x) : L (1+x) ≤ poly x := by
  by_contra! hn
  let z := L (1+x) - poly x
  have hz : 0 < z := sub_pos.mpr hn
  obtain ⟨n,h⟩ := exists_nat_gt (x^2/z)
  have hn0 : (0:ℝ)<n := lt_of_le_of_lt (by positivity) h
  have hm := D.mesh (div_nonneg hx hn0.le) n
  rw [mul_div_cancel₀ _ hn0.ne',show (n:ℝ)*(x/n)^2/2 = x^2/(2*n) by field_simp] at hm
  have hlt : x^2/(2*n) < z := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<2*n)]
    linarith [(div_lt_iff₀ hz).mp h,mul_pos hz hn0]
  unfold z at hlt
  linarith
end
end Erdos708.ProductClock
end

-- PairRound.lean
section
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section
variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}
theorem sum_round (hj : 0 < j) (r : ℕ) :
    2*(1+12/(j:ℝ))*val r ≤ val (up (2*(j+12)*r) j) := by
  apply le_trans _ (val_up _ hj)
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hS := S_pos
  unfold val
  push_cast
  exact le_of_eq (by field_simp)
theorem cubic_round (hj : 0 < j) (hz : 0 < z) (ht : t ≤ z) :
    2*(1+12/(j:ℝ))*(poly ((t:ℝ)/z)+(3/2)/((z:ℝ)/(8*S))^2) ≤
      val (up ((j+12)*(6*t*z*z-3*t*t*z+2*t^3+9*64*S*S*z)*S) (3*j*z^3)) := by
  apply le_trans _ (val_up _ (by positivity : 0 < 3*j*z^3))
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hs : 3*t*t*z ≤ 6*t*z*z := by gcongr; omega
  unfold val poly
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add, Nat.cast_add, Nat.cast_sub hs]
  push_cast
  exact le_of_eq (by field_simp; ring)
theorem factor_round {w : ℝ} (hj : 0 < j) (h : (j:ℝ) ≤ 4*w) :
    2*(1+3/w) ≤ 2*(1+12/(j:ℝ)) := by
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hw : 0 < w := by linarith
  have : 3/w ≤ 12/(j:ℝ) := (div_le_div_iff₀ hw hj0).mpr (by linarith)
  linarith
theorem exp_round {x w : ℝ} (hj : 4*w < (j:ℝ)+1) (hs : z ≤ (j+1)*S)
    (hs' : (j+1)*S-z = t) (hz : 0 < z) (hx : (z:ℝ)/(8*S) ≤ x) (hw : 0 < w) :
    w/(2*x)-1 ≤ (t:ℝ)/z := by
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hx0 := lt_of_lt_of_le (by positivity) hx
  have h1 : (t:ℝ) = ((j:ℝ)+1)*S-z := by
    rw [← hs',Nat.cast_sub hs]
    push_cast
    rfl
  rw [h1]
  have h2 : w/(2*x) ≤ w/(2*((z:ℝ)/(8*S))) :=
    div_le_div_of_nonneg_left hw.le (by positivity) (by gcongr)
  refine (sub_le_sub h2 (le_refl (1:ℝ))).trans ?_
  field_simp
  linarith [mul_lt_mul_of_pos_right hj hS]
end
end Erdos708.Slim
end

-- PairFinite.lean
section
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section
variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}
theorem short_cost_bound (H : PrimeEstimates L B) (D : LogRules L)
    (hp : p.Prime) (h5 : 5 ≤ p) (h6 : p ≤ 600) (hw : p^2 < N) (hw' : N < p^3)
    (hj : (j:ℝ) ≤ 4*L N) (hj' : 4*L N < (j:ℝ)+1) (hj0 : 0 < j)
    (hs : 8*loLog p ≤ (j+1)*S) (hs' : (j+1)*S-8*loLog p ≤ 8*loLog p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ val (shortCost p j) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hN : 0 < L N := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hj0
    linarith
  have hf := factor_round hj0 hj
  by_cases h : p < 41
  · rw [shortCost,ite_eq_left h]
    refine (H.small D h5 h hw hw'.le j hj'.le).trans ?_
    exact (mul_le_mul hf (small_fold h5 hl) (sum_nonneg (fun _ _ ↦ by positivity))
      (by positivity)).trans (sum_round hj0 _)
  rw [shortCost,ite_eq_right h]
  let z := 8*loLog p
  let t := (j+1)*S-z
  have hz : 0 < z := by
    have hn : 0 < (j+1)*S := Nat.mul_pos (Nat.succ_pos _) (by decide)
    unfold z
    omega
  have hS := S_pos
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hz1 : 0 < (z:ℝ)/(8*S) := by positivity
  have hx : (z:ℝ)/(8*S) ≤ L p := by
    have he : (z:ℝ)/(8*S) = val (loLog p) := by
      unfold val z
      push_cast
      field_simp
    rw [he]
    exact (hl p hp (by omega) h6).1
  have hL := D.pos _ hp1
  have hv : 1 ≤ L N/(2*L p) := by
    obtain ⟨y,hy,_,he⟩ := D.root_at hp.one_lt hw
    rw [le_div_iff₀ (by positivity : 0 < 2*L p)]
    linarith [D.mono (show 0 < (p:ℝ) by linarith) hy]
  have hex := exp_round (t := t) hj' hs rfl hz hx hN
  have hh : L (L N/(2*L p)) ≤ poly ((t:ℝ)/z) := by
    have hc := D.cubic (sub_nonneg.mpr hv)
    rw [show 1+(L N/(2*L p)-1) = L N/(2*L p) by ring] at hc
    exact hc.trans (poly_mono hex)
  have hnonneg : 0 ≤ L (L N/(2*L p)) := by
    have he := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    rw [mul_one] at he
    linarith only [he,D.mono (by norm_num : (0:ℝ)<1) hv]
  have hfrac : (3/2)/(L p)^2 ≤ (3/2)/((z:ℝ)/(8*S))^2 := by gcongr
  apply (H.mid D (by omega) hw).trans
  exact (mul_le_mul hf (add_le_add hh hfrac) (by positivity) (by positivity)).trans
    (cubic_round hj0 hz hs')
end
end Erdos708.Slim
end

-- SlimShort.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section
variable {L : ℝ → ℝ} {x : Grid} {N p j : ℕ} {z : ℤ}
theorem short_round {r f s j : ℕ} (hf : f ≤ r) (hs : s < j*(r-f)/4) :
    val s ≤ (j:ℝ)/4 * (val r - val f) := by
  apply le_trans (val_mono hs.le)
  apply le_trans (val_floor _ (show 0 < 4 by decide))
  rw [Nat.cast_ofNat,mul_comm j,val_mul]
  unfold val
  rw [Nat.cast_sub hf]
  apply le_of_eq
  ring
theorem table_short (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B)
    (X : Interpreted L x) (hp : x.p.Prime) (h3 : 3 ≤ x.p) (h6 : x.p ≤ 600)
    (HL : TableLogs L) (g : shortGrid x = true)
    (hw : x.p^2 < N) (hw' : N < x.p^3) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  apply le_trans (Finset.card_le_card (short_subset hw'.le))
  rcases eq_or_ne x.p 3 with he|he
  · rw [he] at hw' ⊢
    rw [no_pair_three hw'.le,Finset.card_empty]
    exact Nat.zero_le _
  have h5 : 5 ≤ x.p := by
    have hn : x.p ≠ 4 := by intro he'; rw [he'] at hp; exact (by decide : ¬Nat.Prime 4) hp
    omega
  have hp1 : (1:ℝ)<x.p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<x.p := by linarith
  have hN : 0 < N := by omega
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hl := D.mono (show (0:ℝ)<(x.p:ℝ)^2 by positivity)
    (by exact_mod_cast hw.le : (x.p:ℝ)^2 ≤ N)
  rw [sq,D.mul hp0 hp0] at hl
  have hu : L N < 3*L x.p := by
    rw [← D.cube hp0,←not_le,D.compare (by positivity) hN']
    exact not_le_of_gt (by exact_mod_cast hw')
  have hL : 0 < L N := by linarith [D.pos _ hp1]
  obtain ⟨hlp,hup⟩ := HL _ hp h3 h6
  let j := ⌊4*L N⌋₊
  have hj : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hj' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hja : 8*loLog x.p / S ≤ j := by
    apply floor_lower _ hj'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlp
    linarith
  have hjb : j < up (12*hiLog x.p) S := by
    apply upper_jump _ hj
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hup
    linarith
  simp only [shortGrid,ite_eq_right he,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨ha,_,hb⟩,hc⟩ := g
  obtain ⟨hf,hs,hs',hu'⟩ := of_decide_eq_true (span_at hc _ hja hjb)
  have hcost := short_cost_bound H D hp h5 h6 hw hw' hj hj' (ha.trans_le hja) hs hs' HL
  apply signed_gain hN z hL hcost
  apply le_trans (short_round hf hu')
  have h₀ := (X.env.cells j (hjb.le.trans hb) z N hN' (by simpa using hj)).1
  exact mul_le_mul (by linarith only [hj]) (sub_le_sub X.lo h₀)
    (sub_nonneg.mpr (val_mono hf)) hL.le
theorem small_cutoff (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B) (HL : TableLogs L)
    (hp : p.Prime) (h6 : p ≤ 600) (hw : p^2 < N) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  rcases hp.two_le.eq_or_lt with he|h3
  · subst p; exact two_survivors N z
  obtain ⟨i,hi,he⟩ := table_cover hp h3 h6
  subst p
  have X := interpreted_table D HL (show i+1 ≤ 108 by omega)
  have hg := gridStep_pass i (Nat.zero_le _) hi
  simp only [gridStep,Bool.and_eq_true] at hg
  rcases lt_or_ge N ((table (i+1)).p^3) with h|h
  · exact table_short D H X hp h3 h6 HL hg.1.1.2 hw h z
  · exact table_long D H X h3 (HL _ hp h3 h6).1 hg.1.2 h z
end
end Erdos708.Slim
end

-- SlimClockConstants.lean
section
namespace Erdos708.ProductClock.Compact.Constants
theorem shifted_parameter {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 16/100) (hv : 2 ≤ v) (hv' : v ≤ 3)
    (ha : 1-u^2/2 ≤ α) :
    v+1/5*u+6*u^2 ≤ α*(v+1/5*u+8*α*u^2) := by
  have hv0 : 0 ≤ v := by linarith
  have hu2 : u^2 ≤ (16/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 16/100 by linarith)]
  have haV : (1-u^2/2)*v ≤ α*v := mul_le_mul_of_nonneg_right ha hv0
  have haU : (1-u^2/2)*u ≤ α*u := mul_le_mul_of_nonneg_right ha hu
  have hsq : 1-u^2 ≤ α^2 := by nlinarith [sq_nonneg (α-1)]
  have ha2U : (1-u^2)*u^2 ≤ α^2*u^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg u)
  have hV : u^2*v ≤ 3*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg u)]
  have hU : (1/10 : ℝ)*u + 8*u^2 ≤ 1/2 := by nlinarith
  have hMul : ((1/10 : ℝ)*u + 8*u^2)*u^2 ≤ (1/2)*u^2 :=
    mul_le_mul_of_nonneg_right hU (sq_nonneg u)
  nlinarith only [haV,haU,ha2U,hV,hMul]
theorem short_log_argument {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 100/639)
    (hv : 2 ≤ v) (hv' : v ≤ 3) :
    0 ≤ v-2+1/5*u+6*u^2 ∧ v-2+1/5*u+6*u^2 ≤ 119/100 := by
  have hn : 0 ≤ u^2 := sq_nonneg _
  have hu2 : u^2 ≤ (100/639 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 100/639 by linarith)]
  constructor <;> linarith
theorem short_payment {u v : ℝ} (hu : 0 < u) (hv : 2 ≤ v) :
    (1235/1000 : ℝ)*(v-2)+(247/100)*u^2 <
      (895/1000)*((138/100)*(v-2)+9/10*(1/5*u+6*u^2)-(3/10)*u^2) := by
  nlinarith [sq_nonneg u]
theorem short_parameter_upper {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 16/100) (hv0 : 0 ≤ v) (hv : v ≤ 3)
    (ha0 : 0 ≤ α) (ha : α ≤ 1+u^2/2) :
    α*(v+1/5*u+8*α*u^2) < 33/10 := by
  have hu2 : u^2 ≤ (16/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 16/100 by linarith)]
  have hα : α ≤ (1013/1000 : ℝ) := by linarith
  have halpha : α*u^2 ≤ (1013/1000 : ℝ)*(16/100)^2 :=
    mul_le_mul hα hu2 (sq_nonneg u) (by norm_num)
  have hp : 0 ≤ v+1/5*u+8*α*u^2 := by nlinarith [mul_nonneg ha0 (sq_nonneg u)]
  have h : v+1/5*u+8*α*u^2 ≤ (324/100 : ℝ) := by linarith
  have hf := mul_le_mul hα h hp (show 0 ≤ (1013/1000 : ℝ) by norm_num)
  linarith
theorem short_width_ratio {w c : ℝ} (hw : 1278/100 ≤ w) (hc : c ≤ 148/100) :
    (895/1000 : ℝ)*(w+c) < w := by linarith
theorem short_h_cost {t h α : ℝ}
    (ht : t ≤ 33/10) (hh0 : 0 ≤ h) (hh : h ≤ 85/1000)
    (ha0 : 0 ≤ α) (ha : α ≤ 1013/1000) :
    t*h*α^2 < 3/10 := by
  have hth : t*h ≤ (33/10 : ℝ)*(85/1000) :=
    mul_le_mul ht hh hh0 (by norm_num)
  have ha2 : α^2 ≤ (1013/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ α + 1013/1000 by linarith)]
  have z := mul_le_mul hth ha2 (sq_nonneg α)
    (show 0 ≤ (33/10 : ℝ)*(85/1000) by norm_num)
  linarith
end Erdos708.ProductClock.Compact.Constants
end

-- SlimClockPayment.lean
section
namespace Erdos708.ProductClock.Compact
open Constants
noncomputable section
structure Terminal (g f h : ℝ → ℝ) (κ : ℝ) : Prop where
  hcap : ∀ t, 0 ≤ h t ∧ h t ≤ 85/1000
  short : ∀ t z y : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ y → y ≤ 19/100 →
    2+(z+y) ≤ t → t ≤ 33/10 → 138/100*z+9/10*y ≤ t*(κ - g t)
  long : ∀ t : ℝ, 3 ≤ t → t*(g t + f t) ≤ 615/1000 ∧ t*h t ≤ 28/100
namespace PrimeStep
variable {a b x p w κ : ℝ} {g f h : ℝ → ℝ}
theorem shapes (r : PrimeStep a b x p) :
    0 < 1/x ∧ 1/x ≤ 100/639 ∧ 0 < x*a ∧ 1-(1/x)^2/2 ≤ x*a ∧
      x*a ≤ 1+(1/x)^2/2 ∧ x*a ≤ 1013/1000 := by
  have hx := r.logLarge
  have hx0 : 0 < x := by linarith
  have hx1 : 1/x ≤ 100/639 := (div_le_iff₀ hx0).mpr (by linarith)
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hu := (mul_le_mul_of_nonneg_right hab hx0.le).trans r.upper
  have h1 : (1/x)^2/2 = 1/(2*x^2) := by field_simp
  have h2 := mul_self_le_mul_self (show 0 ≤ 1/x by positivity) hx1
  refine ⟨by positivity,hx1,by positivity,?_,?_,?_⟩
  · linarith only [h1,r.lower]
  · linarith only [h1,hu]
  · nlinarith only [h1,hu,h2]
theorem shift (r : PrimeStep a b x p) (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    0 ≤ w/x-2+1/5*(1/x)+6*(1/x)^2 ∧
    w/x-2+1/5*(1/x)+6*(1/x)^2 ≤ 119/100 ∧
    2+(w/x-2+1/5*(1/x)+6*(1/x)^2) ≤ time (w+1/5) a ∧
    time (w+1/5) a ≤ 33/10 := by
  obtain ⟨hu,hu',ha,hα,hα',_⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hv' : w/x ≤ 3 := (div_le_iff₀ hx0).mpr hw'
  have hu1 : 1/x ≤ 16/100 := by linarith
  obtain ⟨hy,hy'⟩ := short_log_argument hu.le hu' hv hv'
  have he : time (w+1/5) a = (x*a)*(w/x+1/5*(1/x)+8*(x*a)*(1/x)^2) := by
    unfold time
    field_simp
  rw [he]
  exact ⟨hy,hy',by linarith only [shifted_parameter hu.le hu1 hv hv' hα],
    (short_parameter_upper hu.le hu1 (by linarith) hv' ha.le hα').le⟩
theorem short_gain (r : PrimeStep a b x p) (P : Terminal g f h κ)
    (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    1235/1000*(w/x-2)+247/100*(1/x)^2 <
      w*(a*κ - charge g h (w+1/5) a) := by
  obtain ⟨hy,hy',ht,ht'⟩ := r.shift hw hw'
  obtain ⟨hu,_,hα,_,_,hα'⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hpay := short_payment hu hv
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+1/5) a
  have hv' : w/x ≤ 3 := (div_le_iff₀ hx0).mpr hw'
  have hq : 1/5*(1/x)+6*(1/x)^2 ≤ 19/100 := by
    have hu1 := r.shapes.2.1
    nlinarith only [hu1,mul_self_le_mul_self hu.le hu1]
  have hlow := P.short _ (w/x-2) (1/5*(1/x)+6*(1/x)^2) (by linarith)
    (by linarith) (by positivity) hq (by linarith only [ht]) ht'
  obtain ⟨hh,hh'⟩ := P.hcap t
  have hcost := short_h_cost ht' hh hh' hα.le hα'
  have hcancel : t * h t * (x*a)^2 * (1/x)^2 = t*h t * a^2 := by field_simp
  have hsmall : t*h t*a^2 ≤ 3/10*(1/x)^2 := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_right hcost.le (sq_nonneg _)
  let v := a*κ - charge g h (w+1/5) a
  have hv1 : (w+(1/5+8*a))*v = t*(κ-g t) - t*h t*a^2 := by
    unfold v charge t time
    ring
  have hzz : 1235/1000*(w/x-2)+247/100*(1/x)^2 <
      895/1000 * ((w+(1/5+8*a))*v) := by
    change _ ≤ t*(κ-g t) at hlow
    linarith only [hpay,hlow,hsmall,hv1]
  have hvpos : 0 ≤ v := by
    have ht0 : 0 ≤ 1235/1000*(w/x-2)+247/100*(1/x)^2 := by
      linarith only [hv,sq_nonneg (1/x)]
    have ht1 : 0 < (w+(1/5+8*a))*v := by linarith only [ht0,hzz]
    exact (pos_of_mul_pos_right ht1 (by linarith)).le
  have hr := short_width_ratio (show 1278/100 ≤ w by linarith [r.logLarge])
    (show 1/5+8*a ≤ 148/100 by linarith)
  exact hzz.trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr.le hvpos)
theorem long_time (r : PrimeStep a b x p) (hw : 3*x ≤ w) :
    3 ≤ time (w+1/5) a := by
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
    w*(charge g h (w+1/5) a + charge f h (w+1/5) a) ≤ 63/100 := by
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+1/5) a
  let v := charge g h (w+1/5) a + charge f h (w+1/5) a
  have ht := r.long_time hw
  obtain ⟨hgf,hh⟩ := P.long _ ht
  have hsq := mul_self_le_mul_self ha.le (hab.trans hb)
  have h1 : (w+(1/5+8*a))*v = t*(g t+f t)+2*(t*h t)*a^2 := by
    unfold v charge t time
    ring
  have h2 : (w+(1/5+8*a))*v ≤ 63/100 := by
    change t*(g t+f t) ≤ 615/1000 at hgf
    change t*h t ≤ 28/100 at hh
    linarith only [hgf,mul_le_mul_of_nonneg_right hh (sq_nonneg a),hsq,h1]
  change w*v ≤ _
  have hw0 : 0 < w := by linarith [r.logLarge]
  rcases le_or_gt v 0 with hv | hv
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hw0.le hv]
  · linarith only [mul_pos (show 0 < 1/5+8*a by positivity) hv,h2]
end PrimeStep
end
end Erdos708.ProductClock.Compact
end

-- SlimClockCompare.lean
section
namespace Erdos708.ProductClock.Compact.SignedBound
theorem compare {g f h L : ℝ → ℝ} {a b x p N w κ z target source need : ℝ}
    {E : ℝ → ℝ → ℝ}
    (B : SignedBound g f h L a E) (P : Terminal g f h κ) (r : PrimeStep a b x p)
    (hN : 0 < N) (hw : 2*x ≤ w) (hL : L N = w+1/5)
    (ht : E z N = a*κ-target/N) (hu : E 1 N = a*κ-source/N)
    (hshort : w ≤ 3*x → w*(need/N) ≤ 1235/1000*(w/x-2)+247/100*(1/x)^2)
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
end Erdos708.ProductClock.Compact.SignedBound
end

-- SlimClockRough.lean
section
namespace Erdos708.ProductClock.Compact
open Erdos708.Double.Problem
noncomputable section
variable {κ B : ℝ} {g f h log : ℝ → ℝ}
theorem large_cutoff (E : Estimates κ log) (S : LogRules log) (H : PrimeEstimates log B)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (term : Terminal g f h κ)
    (base : SignedBound g f h (fun T ↦ log T + 1/5)
      (density 600 / κ) (error (density 600) 600))
    {p N : ℕ} (hp : p.Prime) (hg : 600 < p) (hw : p^2 < N)
    (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have B := sieve_chain E D A init base (by
    intro r hr hr' T hT
    rw [S.div hT (show (0:ℝ)<r by exact_mod_cast hr'.pos)]
    ring) hg.le
  have r : PrimeStep (density p/κ) (density (p-1)/κ) (log p) p := by
    cases p with
    | zero => omega
    | succ n => exact E.step (by omega) hp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlp : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
  have hv : 2*log p ≤ log N := by
    have hm := S.mono (by positivity) hlp
    rw [sq,S.mul hp0 hp0] at hm
    linarith
  have hl : 0 < log N := by linarith [r.logLarge]
  have he := error_int E.pos p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare term r hN hv rfl (error_int E.pos _ _ z) he ?_ ?_
  · intro hq
    have hc : N ≤ p^3 := by
      rw [← S.cube hp0,S.compare hN (by positivity)] at hq
      exact_mod_cast hq
    apply le_trans _ (H.slimLinear S hg r.logLarge hw)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc : p^3 ≤ N := by
      rw [← S.cube hp0,S.compare (by positivity) hN] at hq
      exact_mod_cast hq
    apply (H.long S (by omega : 3 ≤ p) hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)
end
end Erdos708.ProductClock.Compact
end

-- SlimBoundary.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bndIndex (j : Nat) : Nat :=
  up (G*(table 108).hi*(5*kl*(j+1)+4*kl+160*(table 108).hi)) (20*kl^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bndCell (plus : Bool) (j : Nat) : Bool :=
  let n := bndIndex j
  let x := table 108
  let e := if plus then x.U j else x.F j
  let g := if plus then A0 n else D0 n
  if n < (if plus then 380 else 800) then true else
  decide (n ≤ 3600 ∧ e*kh^3 < g*x.lo*kh^2 + hd n*x.lo^3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bndTail (e : Nat) : Bool :=
  let x := table 108
  decide (e*kh^3*(x.hi*(241*kl+40*x.hi))^8 < c*x.lo^3*(16*kl^2)^8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def clockBoundary : Bool :=
  let x := table 108
  decide (6*x.hi < kl ∧ kl*x.lo ≤ kh*x.hi ∧ kh < 10*x.lo) &&
    span 0 192 (bndCell false) && span 0 192 (bndCell true) &&
    bndTail x.U8 && bndTail x.F8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clockBoundary_pass : clockBoundary = true := by decide +kernel
end Erdos708.Slim
end

-- SlimBracket.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {κ a w : ℝ} {j n : ℕ}
theorem kl_pos : 0 < (kl:ℝ) := by exact_mod_cast (by decide : 0 < kl)
theorem kh_pos : 0 < (kh:ℝ) := by exact_mod_cast (by decide : 0 < kh)
structure Bracket (a : ℝ) : Prop where
  lo : (table 108).lo / (kh:ℝ) ≤ a
  hi : a ≤ (table 108).hi / (kl:ℝ)
  low : 1/10 < a
  high : a < 1/6
private theorem bracket_at {L : ℝ → ℝ} (X : Interpreted L (table 108))
    (p : ℕ) (e : density p = density (table 108).p)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) :
    Bracket (density p / κ) := by
  have hS := S_pos
  have h0 := kl_pos.trans_le hk.1
  have hκ := pos_of_mul_pos_right h0 hS.le
  have h₁ : (table 108).lo / (kh:ℝ) ≤ density p / κ := by
    rw [e]
    have h := (div_le_iff₀ hS).mp X.lo
    apply (div_le_div_iff₀ kh_pos hκ).mpr
    exact (mul_le_mul_of_nonneg_right h hκ.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.2 (density_pos _).le)
  have h₂ : density p / κ ≤ (table 108).hi / (kl:ℝ) := by
    rw [e]
    have h := (le_div_iff₀ hS).mp X.hi
    apply (div_le_div_iff₀ hκ kl_pos).mpr
    apply le_trans (mul_le_mul_of_nonneg_left hk.1 (density_pos _).le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h hκ.le
  have l : (kh:ℝ) < 10*(table 108).lo := by exact_mod_cast (by decide : kh < 10*(table 108).lo)
  have u : 6*((table 108).hi:ℝ) < kl := by exact_mod_cast (by decide : 6*(table 108).hi < kl)
  exact ⟨h₁,h₂,lt_of_lt_of_le ((lt_div_iff₀ kh_pos).mpr (by linarith only [l])) h₁,
    lt_of_le_of_lt h₂ ((div_lt_iff₀ kl_pos).mpr (by linarith only [u]))⟩
theorem bracket {L : ℝ → ℝ} (X : Interpreted L (table 108))
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) :
    Bracket (density 600 / κ) := by
  have he : (table 108).p = 599 := by decide
  have h6 : ¬Nat.Prime 600 := fun hp ↦ (by decide : (2:ℕ) ≠ 600)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))
  exact bracket_at X 600 ((density.eq_2 _).trans
    ((ite_eq_right h6).trans (congrArg density he.symm))) hk
theorem Bracket.nonneg (H : Bracket a) (hw : 19/20 ≤ time (w+1/5) a) : 0 ≤ w := by
  have h0 := H.low
  have h1 := H.high
  unfold time at hw
  by_contra! h
  nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < a) h]
theorem Bracket.index (H : Bracket a) (hw : 0 ≤ w)
    (hj : 4*w < (j:ℝ)+1) :
    time (w+1/5) a ≤ grid (bndIndex j) := by
  let u := (table 108).hi
  let z : ℝ := u / (kl:ℝ)
  have hk := kl_pos
  have hz : a ≤ z := H.hi
  have ha := H.low
  have ha' : 0 < a := by linarith only [ha]
  have hz' := ha'.trans_le hz
  have h := up_ge (G*u*(5*kl*(j+1)+4*kl+160*u)) (show 0 < 20*kl^2 by decide)
  have hcast : (400:ℝ)*u*(5*kl*(j+1)+4*kl+160*u)/(20*kl^2) ≤ bndIndex j := by
    unfold bndIndex G
    unfold G at h
    push_cast at h
    exact h
  unfold grid time
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<400)).mpr
  refine le_trans ?_ hcast
  have hq := mul_le_mul hz (by linarith only [hj,hz] :
      w+1/5+8*a ≤ ((j:ℝ)+1)/4+1/5+8*z) (by positivity) hz'.le
  apply le_trans (mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ) ≤ 400))
  unfold z
  apply le_of_eq
  field_simp
  ring
end
end Erdos708.Slim
end

-- SlimClockCells.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {a w T : ℝ} {j n e g u : ℕ} {q r : ℝ → ℝ}
private theorem cell_arithmetic (H : Bracket a)
    (hc : e*kh^3 < g*(table 108).lo*kh^2 + u*(table 108).lo^3) :
    val e ≤ a * val g + a^3 * val u := by
  let l := (table 108).lo
  have h : (e:ℝ)*kh^3 < g*(l:ℝ)*kh^2 + u*(l:ℝ)^3 := by exact_mod_cast hc
  have hS := S_pos
  have hk := kh_pos
  have hl : (l:ℝ)/kh ≤ a := H.lo
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hl (val_nonneg g))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3) (val_nonneg u)))
  unfold val
  field_simp
  linarith only [h]
theorem boundary_cell (H : Bracket a) (D : Compact.Profiles q r correction T)
    (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1)
    (ht : T ≤ time (w+1/5) a) (hn : n = bndIndex j)
    (k : ℕ) (hk : grid k = T)
    (g₀ : ℕ → ℕ) (hg : ∀ m, k ≤ m → m ≤ 3600 → (g₀ m : ℝ) ≤ S*q (grid m))
    (hc : (if n < k then true else
      decide (n ≤ 3600 ∧ e*kh^3 < g₀ n*(table 108).lo*kh^2 + hd n*(table 108).lo^3))
      = true) :
    val e ≤ charge q correction (w+1/5) a := by
  have h₁ : time (w+1/5) a ≤ grid n := hn.symm ▸ H.index hw hj
  have h₂ := ht.trans h₁
  have h₃ : k ≤ n := by
    rw [←hk,grid,grid] at h₂
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<400)).mp h₂
  rw [ite_eq_right (not_lt_of_ge h₃),decide_eq_true_eq] at hc
  have h₄ : val (g₀ n) ≤ q (grid n) :=
    (div_le_iff₀ S_pos).mpr ((hg _ h₃ hc.1).trans_eq (mul_comm _ _))
  have h₅ : val (hd n) ≤ correction (grid n) :=
    (div_le_iff₀ S_pos).mpr ((h_grid _).1.trans_eq (mul_comm _ _))
  have ha : 0 ≤ a := by linarith only [H.low]
  exact (cell_arithmetic H hc.2).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h₄.trans (D.g_mono _ _ ht h₁)) ha)
    (mul_le_mul_of_nonneg_left (h₅.trans (correction_mono h₁)) (pow_nonneg ha _)))
theorem lower_cell (H : Bracket a) (D : Compact.Profiles q r correction 2)
    (Gd : GridBounds q r) (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1) (hj' : j < 192)
    (ht : 2 ≤ time (w+1/5) a) :
    val ((table 108).F j) ≤ charge q correction (w+1/5) a := by
  have h := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at h
  have hc := span_at h.1.1.1.2 j (Nat.zero_le _) hj'
  simp only [bndCell,Bool.false_eq_true,ite_false] at hc
  exact boundary_cell (n := bndIndex j) H D hw hj ht rfl 800 (by norm_num [grid]) D0
    (fun m _ hm ↦ (Gd.minus _ hm).1) hc
theorem upper_cell (H : Bracket a) (D : Compact.Profiles r q correction (19/20))
    (Gd : GridBounds q r) (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1) (hj' : j < 192)
    (ht : 19/20 ≤ time (w+1/5) a) :
    val ((table 108).U j) ≤ charge r correction (w+1/5) a := by
  have h := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at h
  have hc := span_at h.1.1.2 j (Nat.zero_le _) hj'
  simp only [bndCell,ite_true] at hc
  exact boundary_cell (n := bndIndex j) H D hw hj ht rfl 380 (by norm_num [grid]) A0
    (fun m hm hn ↦ (Gd.plus m hm hn).1) hc
end
end Erdos708.Slim
end

-- SlimClockTail.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {a w T d : ℝ} {e : ℕ} {q r : ℝ → ℝ}
private theorem tail_arithmetic {l k u : ℕ}
    (hk : 0 < (k:ℝ)) (hu : 0 < (u:ℝ))
    (h : e*kh^3*(u*(241*k+40*u))^8 < c*l^3*(16*k^2)^8) :
    val e ≤ ((l:ℝ)/kh)^3 * val c * (16*(k:ℝ)^2 / (u*(241*(k:ℝ)+40*u)))^8 := by
  have h' : (e:ℝ)*kh^3*(u*(241*(k:ℝ)+40*u))^8 < c*(l:ℝ)^3*(16*(k:ℝ)^2)^8 := by
    exact_mod_cast h
  have hh := kh_pos
  have hS := S_pos
  unfold val
  rw [div_pow,div_pow]
  field_simp
  rw [mul_pow _ (241*(k:ℝ)+40*u),mul_pow (16:ℝ), ←pow_mul] at h'
  ring_nf at h' ⊢
  exact h'.le
private theorem time_scale {k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u)
    (hw : 48 ≤ w) (hh : a ≤ u/k) :
    16*k^2 / (u*(241*k+40*u)) ≤ 16/5 / time (w+1/5) a * (4*w/192) := by
  have hw0 : 0 < w := by linarith
  have h₁ := mul_le_mul hh
    (show w+1/5+8*a ≤ w+1/5+8*(u/k) by linarith) (by positivity) (by positivity)
  have h₂ : w+1/5+8*(u/k) ≤ (w/48)*(48+1/5+8*(u/k)) := by
    nlinarith only [hw,mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ u/k by positivity)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  let v := time (w+1/5) a
  have hv : 0 < v := by unfold v time; positivity
  change _ ≤ 16/5 / v * (4*w/192)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hv).mpr
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  apply le_of_eq
  field_simp
  ring
theorem boundary_tail (H : Bracket a) (D : Compact.Profiles q r correction T)
    (hw : 48 ≤ w) (ht : T ≤ time (w+1/5) a)
    (hc : bndTail e = true) (hd : d*(4*w/192)^8 ≤ val e) :
    d ≤ charge q correction (w+1/5) a := by
  have ha : 0 < a := by linarith only [H.low]
  have hk := kl_pos
  have hu : 0 < ((table 108).hi:ℝ) :=
    lt_of_lt_of_le (mul_pos ha hk) ((le_div_iff₀ hk).mp H.hi)
  have htime : 16/5 ≤ time (w+1/5) a := by
    unfold time
    nlinarith [H.low]
  have hw0 : 0 < w := by linarith
  simp only [bndTail,decide_eq_true_eq] at hc
  have h₁ := tail_arithmetic (l := (table 108).lo) (e := e) hk hu hc
  have h₂ := time_scale ha hk hu hw H.hi
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) H.lo 3)
    (show val c ≤ 85/1000 by norm_num [val,c,S]) (val_nonneg _) (by positivity)
  have hv : 0 < time (w+1/5) a := by linarith only [htime]
  have h₄ := (hd.trans h₁).trans (mul_le_mul h₃
    (pow_le_pow_left₀ (by positivity) h₂ 8) (by positivity) (by positivity))
  unfold charge
  apply le_add_of_nonneg_of_le (mul_nonneg ha.le (D.g_nonneg _ ht))
  rw [correction_above htime]
  rw [mul_pow (16/5 / time (w+1/5) a), ←mul_assoc (a^3 * _)] at h₄
  rw [←mul_assoc]
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (4*w/192)^8)).mp h₄
end
end Erdos708.Slim
end

-- SlimAssembly.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section
variable {κ B : ℝ} {L q r : ℝ → ℝ}
theorem at600 (X : Interpreted L (table 108)) :
    Envelope L 4 192 600 (fun j ↦ val ((table 108).F j))
      (fun j ↦ val ((table 108).U j)) (val (table 108).F8) (val (table 108).U8) := by
  have hh : (table 108).p = 599 := by decide
  apply X.env.skip (by rw [hh]; decide)
  intro n hn hn'
  rw [hh] at hn
  have he : n = 600 := by omega
  subst n
  exact fun hp ↦ (by decide : (2:ℕ) ≠ 600)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))
private theorem start_clock_at (p : ℕ) (H : Bracket (density p / κ))
    (he : Envelope L 4 192 p (fun j ↦ val ((table 108).F j))
      (fun j ↦ val ((table 108).U j)) (val (table 108).F8) (val (table 108).U8))
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles q r correction 2)
    (B' : Compact.Profiles r q correction (19/20))
    (init : ∀ t : ℝ, t < 2 → q t = κ) (Gd : GridBounds q r) :
    Compact.SignedBound q r correction (fun T ↦ L T + 1/5)
      (density p / κ) (error (density p) p) := by
  have hκ := pos_of_mul_pos_right (kl_pos.trans_le hk.1) S_pos.le
  have hc := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at hc
  constructor
  · intro y T hT
    rcases lt_or_ge (time (L T+1/5) (density p/κ)) 2 with ht|ht
    · apply le_trans (error_le _ _ _ _ hT)
      unfold charge
      rw [init _ ht,div_mul_cancel₀ _ hκ.ne']
      exact le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg (div_pos (density_pos _) hκ).le _) (correction_pos _).le)
    have hw := H.nonneg ((by norm_num : (19:ℝ)/20 ≤ 2).trans ht)
    rcases lt_or_ge (4*L T) 192 with hg|hg
    · let j := ⌊4*L T⌋₊
      have hj : (j:ℝ) ≤ 4*L T := Nat.floor_le (by positivity)
      have hj' : j < 192 := by exact_mod_cast hj.trans_lt hg
      exact (he.cells j hj'.le y T hT (by simpa using hj)).1.trans
        (lower_cell H A Gd hw (Nat.lt_floor_add_one _) hj' ht)
    · apply boundary_tail H A (by linarith only [hg]) ht hc.2
      simpa using (he.tail y T hT (by simpa using hg)).1
  · intro y T hT ht
    have hw := H.nonneg ht
    rcases lt_or_ge (4*L T) 192 with hg|hg
    · let j := ⌊4*L T⌋₊
      have hj : (j:ℝ) ≤ 4*L T := Nat.floor_le (by positivity)
      have hj' : j < 192 := by exact_mod_cast hj.trans_lt hg
      exact (he.cells j hj'.le y T hT (by simpa using hj)).2.trans
        (upper_cell H B' Gd hw (Nat.lt_floor_add_one _) hj' ht)
    · apply boundary_tail H B' (by linarith only [hg]) ht hc.1.2
      simpa using (he.tail y T hT (by simpa using hg)).2
theorem start_clock (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles q r correction 2)
    (B' : Compact.Profiles r q correction (19/20))
    (init : ∀ t : ℝ, t < 2 → q t = κ) (Gd : GridBounds q r) :
    Compact.SignedBound q r correction (fun T ↦ L T + 1/5)
      (density 600 / κ) (error (density 600) 600) := by
  have X := interpreted_table D HL (by decide : 108 ≤ 108)
  exact start_clock_at 600 (bracket X hk) (at600 X) hk A B' init Gd
theorem rough_comparison (D : LogRules L) (J : LogSeries L)
    (Pr : PrimeEstimates L B) (E : Compact.Estimates κ L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles q r correction 2)
    (B' : Compact.Profiles r q correction (19/20))
    (init : ∀ t : ℝ, t < 2 → q t = κ) (Gd : GridBounds q r)
    (term : Compact.Terminal q r correction κ) : RoughComparison := by
  have hl : TableLogs L := fun _ _ h3 h6 ↦ log_bounds J (by omega) (by omega)
  intro p hp N hw z
  rcases le_or_gt p 600 with h|h
  · exact small_cutoff D Pr hl hp h hw z
  · exact Compact.large_cutoff E D Pr A B' init term (start_clock D hl hk A B' init Gd)
      hp h hw z
end
end Erdos708.Slim
end

-- MomentSeed.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f L : ℝ → ℝ} {κ z w : ℝ}
theorem initial_phase (hz : 3/20 ≤ z) :
    phase (w+1/2) z ≤ time (w+1/5) z := by
  unfold phase time
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
theorem initial_compare (P : Delay g f) (i : Bool) (hz : 3/20 ≤ z)
    (ht : leftEnd i ≤ phase (w+1/2) z) :
    charge (level g f i) correction (w+1/5) z ≤ bound g f i 0 (w+1/2) z := by
  have h := initial_phase (w := w) hz
  have h0 : 0 ≤ z := by linarith
  unfold bound charge
  rw [zero_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left (P.mono ht h) h0)
    (mul_le_mul_of_nonneg_left (correction_mono h) (pow_nonneg h0 3))
theorem start_density (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) :
    3/20 ≤ density 600 / κ ∧ density 600 / κ ≤ 5/32 := by
  have H := bracket (interpreted_table D HL (by decide : 108 ≤ 108)) hk
  constructor
  · apply le_trans _ H.lo
    rw [le_div_iff₀ kh_pos]
    have hc : 3*kh ≤ 20*(table 108).lo := by decide
    have hr : 3*(kh:ℝ) ≤ 20*(table 108).lo := by exact_mod_cast hc
    linarith only [hr]
  · apply H.hi.trans
    rw [div_le_iff₀ kl_pos]
    have hc : 32*(table 108).hi ≤ 5*kl := by decide
    have hr : 32*((table 108).hi:ℝ) ≤ 5*kl := by exact_mod_cast hc
    linarith only [hr]
theorem moment_start (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles g f correction 2)
    (B : Compact.Profiles f g correction (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (Gd : GridBounds g f) (P : Delay g f) :
    CorrectBound g f (fun T ↦ L T + 1/2) 0 (density 600 / κ) (error (density 600) 600) := by
  have h := start_clock D HL hk A B init Gd
  have hz := (start_density D HL hk).1
  constructor
  · intro r T hT ht
    exact (h.lower r T hT).trans
      (initial_compare P false hz ht)
  · intro r T hT ht
    exact (h.upper r T hT (ht.trans (initial_phase hz))).trans
      (initial_compare P true hz ht)
end
end Erdos708.ProductClock.Moment
end

-- SlimAlt.lean
section
namespace Erdos708.Slim
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def altCost (p j : Nat) : Nat :=
  if p < 41 then
    let r := oddPrimes.foldl (fun v q =>
      if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v) 0
    up (13*r) 5
  else
    let z := 8*loLog p
    let t := (j+1)*S-z
    up (13*(50*t*(6*z*z-3*t*z+2*t*t)+11*8*6*S*z*z)*S) (5*50*6*z^3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def altGrid (y : Grid) : Bool :=
  let p := y.p
  let a := 8*loLog p / S
  let b := up (12*hiLog p) S
  if p = 3 then true else
  decide (0 < a ∧ a ≤ b ∧ b ≤ 192) &&
  span a b (fun j =>
     decide (y.F j ≤ y.lo ∧ 8*loLog p ≤ (j+1)*S ∧ (j+1)*S-8*loLog p ≤ 8*loLog p ∧
       j*(y.lo-y.F j)/4 > altCost p j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem altPass : span 0 108 (fun i => altGrid (table (i+1))) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem altGrid_pass {i : Nat} (h : i < 108) : altGrid (table (i+1)) = true :=
  span_at altPass i (Nat.zero_le i) h
end Erdos708.Slim
end
