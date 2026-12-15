import Mathlib
import Conjectures.TwinPrimes.F3ConicPrimePowerRankAndPowerfulTail
import Conjectures.TwinPrimes.F3ConicSelbergBadRow1AndSmoothness
import Conjectures.TwinPrimes.F3ConicDerivativeSurjectivityAndPellet
import Conjectures.TwinPrimes.F3ConicParsevalThreeRankAndLaurent
import Conjectures.TwinPrimes.F3ConicGoodFibreBombieriWeil

/-!
Per-box assembly for characteristic-three two-point Chowla. Based on the assembly
section in https://github.com/429349613/fq-char3-two-point-chowla/tree/9247f3c8 .
The imported Goldbach community lemmas (including the CRT and rational certificate)
are at 69e74d46c35d20077bc39b480cef91352bcdd5b7.
Part AB gives the bound separately on each admissible box. In part CH,
we integrate over the origin using equality of the pushforward laws.
The translation estimate then controls the unweighted two-point correlation.
The ray-class variance estimate is proved separately by spectral multiplicity.
-/

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical
def Adm (M : ℕ) (W : P) : Prop :=
  let z := W - derivative (X^M)
  (z = 0 ∨ z.natDegree < M - 1) ∧ ∀ i : ℕ, i % 3 = 2 → z.coeff i = 0
def PairOk (n N H a : ℕ) (b : ℝ) (u v : P) : Prop :=
  repDeg N u ≤ H ∧ repDeg N v ≤ H ∧
    (bigSimpleDeg N a u : ℝ) + (bigSimpleDeg N a v : ℝ) ≤ b ∧
    ∃ p : P, p.Monic ∧ Irreducible p ∧ p ∣ u ∧ ¬ p^2 ∣ u ∧ (9:ℝ)/100*n ≤ p.natDegree
noncomputable def β : ℝ := 7/10000
noncomputable def density {ι : Type} [Fintype ι] (p : ι → Prop) : ℝ :=
 ((univ.filter p).card : ℝ) / (Fintype.card ι : ℝ)
end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

def Axis (C n r : ℕ) := (r = n / (10^32*(C+1)) ∨ r = n / (10^32*(C+1)) + 1)
def Box (C K n r k l : ℕ) (W : P) :=
    (2*(n+r))/3 ≤ k+l+K ∧ k ≤ l+K ∧ l ≤ k+K ∧ Adm (n+r) W ∧
    3*(QstarOf C).natDegree + 3*max k l ≤ n+r-1
abbrev D₀ (C : ℕ) := 10^30*(C+1)
abbrev H₀ (C n : ℕ) := n / (10^32*(C+1))
abbrev a₀ (C n r : ℕ) := (n-2*r+2)/3-3*H₀ C n
noncomputable def b₀ (C n r : ℕ) : ℝ :=
    2 * (a₀ C n r:ℝ) - n / ((10^32*(C+1):ℕ):ℝ)
noncomputable def J₀ (C n r : ℕ) := band (D₀ C) n (n+r-1)
noncomputable def G₀ (C : ℕ) (W : P) := EuclideanDomain.gcd W ((QstarOf C)^3)
noncomputable def F (C n r : ℕ) (W u : P) : ℝ :=
  if event (n+r-1-(G₀ C W).natDegree) (u / G₀ C W) then 1 else 0
abbrev Bad (C n r : ℕ) (v : P) :=
    repDeg (n+r-1) v ≤ H₀ C n ∧ b₀ C n r < (bigSimpleDeg (n+r-1) (a₀ C n r) v:ℝ)
noncomputable def avg {k l : ℕ} (f : Vec k × Vec l → ℝ) := (∑ x, f x)/den k l
noncomputable def failProb (r : ℕ) (p : Vec r → Prop) : ℝ :=
  (((SG.sq r).filter p).card:ℝ) / ((SG.sq r).card:ℝ)
noncomputable def Z (C n r k l : ℕ) (h W : P) (π : Vec r) :=
  avg (fun x => let u := U k l (QstarOf C) W x
                F C n r W u * row (J₀ C n r) (u + shift r h π))

theorem F_ind (C n r : ℕ) (W u : P) : F C n r W u = 0 ∨ F C n r W u = 1 := by
  unfold F
  split <;> simp

theorem lower (C K : ℕ) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → Axis C n r → ¬3 ∣ n+r →
      ∀ (k l : ℕ) (W : P), Box C K n r k l W →
        β ≤ avg (fun x => F C n r W (U k l (QstarOf C) W x)) := by
  obtain ⟨n₀,he⟩ := SX.smooth C K hC
  refine ⟨n₀, ?_⟩
  rintro n r hn hr h3 k l W ⟨hs,ht,hu,hw,hm⟩
  unfold avg F
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact he n r hn hr h3 k l W hs ht hu hw hm

set_option maxHeartbeats 1600000 in
theorem upper (C K : ℕ) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → Axis C n r → ¬3 ∣ n+r →
      ∀ (k l : ℕ) (W : P), Box C K n r k l W →
        avg (fun x => let v := U k l (QstarOf C) W x
                      if Bad C n r v then row (J₀ C n r) v else 0) < β / 4 := by
  obtain ⟨n₀,he⟩ := SS.second_ok C K hC
  refine ⟨n₀, ?_⟩
  rintro n r hn hr h3 k l W ⟨hs,ht,hu,hw,hm⟩
  rw [show β / 4 = 7/40000 by norm_num [β]]
  unfold avg row mass J₀ band
  simp only [Finset.sum_filter]
  exact he n r hn hr h3 k l W hs ht hu hw hm

set_option maxHeartbeats 1000000 in
theorem corr (C K : ℕ) (h : P) (hC : 1 ≤ C) (hh : h ≠ 0) :
    ∃ (c A : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < A ∧
      ∀ n r : ℕ, n₀ ≤ n → Axis C n r → ¬3 ∣ n+r →
        ∀ (k l : ℕ) (W : P), Box C K n r k l W →
          failProb r (fun π => Z C n r k l h W π < 3/4*β) ≤ A * (3:ℝ)^(-c*(n:ℝ)) := by
  obtain ⟨n₁,hl⟩ := lower C K hC
  obtain ⟨c,A,n₂,hc,ha,he⟩ := SG.g3 C K h hC hh
  have hb : 0 < β := by norm_num [β]
  refine ⟨c,A/β,max n₁ n₂,hc,by positivity,?_⟩
  intro n r hn hr h3 k l W hbox
  let α := avg (fun x => F C n r W (U k l (QstarOf C) W x))
  have hα : β ≤ α := hl n r (le_of_max_le_left hn) hr h3 k l W hbox
  obtain ⟨hs,ht,hu,hw,hm⟩ := hbox
  have hz : failProb r (fun π => Z C n r k l h W π < 3/4*α) ≤ A*(3:ℝ)^(-c*(n:ℝ))/α := by
    unfold failProb Z avg row mass J₀ band
    simp only [Finset.sum_filter]
    exact he n r (le_of_max_le_right hn) hr h3 k l W hs ht hu hw hm (F C n r W)
      (fun _ _ => F_ind _ _ _ _ _) hα
  refine le_trans ?_ (hz.trans ?_)
  · unfold failProb
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro π hp
    obtain ⟨hp,hz'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hz'.trans_le (by gcongr)⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hb hα
end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

noncomputable def τ (C K n : ℕ) := 2 * (3:ℝ)^K * (3:ℝ)^(-(H₀ C n : ℤ))

theorem small (C K : ℕ) : ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
    6 * (D₀ C:ℝ) * τ C K n ≤ β/6 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3:ℝ)⁻¹) (by norm_num)
  have hs := (ht.const_mul (2*(3:ℝ)^K)).const_mul (6*(D₀ C:ℝ))
  rw [mul_zero,mul_zero] at hs
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.eventually_le_const (by norm_num [β] : (0:ℝ) < β/6))
  refine ⟨m*(10^32*(C+1)),?_⟩
  intro n hn
  rw [τ,zpow_neg,zpow_natCast,← inv_pow]
  exact hm _ ((Nat.le_div_iff_mul_le (by positivity)).mpr hn)

set_option maxHeartbeats 600000 in
theorem zero_shift (C : ℕ) (h : P) (hh : h ≠ 0) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n r : ℕ, n₀ ≤ n → Axis C n r →
      4 ≤ r → r ≤ n → failProb r (fun π => shift r h π = 0) ≤ (3:ℝ)^(-c*(n:ℝ)) := by
  obtain ⟨c,hc,n₀,he⟩ := absorb (D₀ C) (by unfold D₀; positivity) 1 one_pos
  refine ⟨c,n₀,hc,?_⟩
  intro n r hn hr hl hu
  have heq : 10^32*(C+1) = 100*D₀ C := by unfold D₀; ring
  unfold Axis at hr
  rw [heq] at hr
  have hs := (he n hn).2 r (by omega) hu
  have his := sq_lb r hl
  have hp : (0:ℝ) < (SG.sq r).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) his) (by positivity)
  have hf1 := Nat.cast_le (α := ℝ) |>.mpr (fibre r h hh 0 (SG.sq r))
  push_cast at hf1
  have hf : ((@filter _ (fun p : Vec r => shift r h p = 0) (Classical.decPred _) (SG.sq r)).card : ℝ) ≤ (3:ℝ)^((r+2)/3:ℕ) := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hf1
    intro x hx
    exact mem_filter.mpr ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmul : 2*(r:ℝ) ≤ 128*(n:ℝ)^2 := by
    have hl' : (r:ℝ) ≤ n := by exact_mod_cast hu
    nlinarith only [hn1,hl']
  unfold failProb
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*r)
  calc
    _ ≤ 128*(n:ℝ)^2 * (3:ℝ)^((r+2)/3:ℕ) := mul_le_mul hmul hf (by positivity) (by positivity)
    _ ≤ _ := hs
    _ ≤ 2*(r:ℝ)*((SG.sq r).card:ℝ) * (3:ℝ)^(-c*(n:ℝ)) :=
       mul_le_mul_of_nonneg_right his (by positivity)
    _ = _ := by ring

lemma union_bound (r : ℕ) (p q b : Vec r → Prop) (hb : ∀ x, b x → p x ∨ q x) :
    failProb r b ≤ failProb r p + failProb r q := by
  unfold failProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro π hx
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  exact mem_union.mpr ((hb π hx).imp (fun h => mem_filter.mpr ⟨hm,h⟩) (fun h => mem_filter.mpr ⟨hm,h⟩))

lemma combine (n : ℕ) (c d A : ℝ) (ha : 0 < A) :
    (3:ℝ)^(-d*(n:ℝ)) + A*(3:ℝ)^(-c*(n:ℝ)) ≤
      (1+A)*(3:ℝ)^(-min c d*(n:ℝ)) := by
  rw [add_mul, one_mul]
  apply add_le_add
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c d)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ ha.le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c d)) (by positivity))
end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

private lemma admAdd {M : ℕ} {W D : P} (hw : Adm M W)
    (hd : D = 0 ∨ D.natDegree < M - 1) (hc : ∀ i : ℕ, i % 3 = 2 → D.coeff i = 0) :
    Adm M (W + D) := by
  rcases hd with rfl | hd
  · rwa [add_zero]
  obtain ⟨hw, hwc⟩ := hw
  simp only [Adm, add_sub_right_comm W D]
  constructor
  · right
    rcases hw with hw | hw
    · rwa [hw, zero_add]
    exact (natDegree_add_le _ _).trans_lt (max_lt hw hd)
  · intro i hi
    rw [coeff_add, hwc i hi, hc i hi, add_zero]

theorem admU (M k l : ℕ) (Q W : P) (hw : Adm M W)
    (hmax : 3*Q.natDegree+3*max k l ≤ M-1) (x : Vec k × Vec l) :
    Adm M (U k l Q W x) := by
  rw [U, mul_sub, mul_left_comm (Q^3) X, ← mul_pow, ← mul_pow,
    ← add_sub_assoc, sub_eq_add_neg]
  apply admAdd
  · apply admAdd hw
    · rcases crtSmall k x.1 with h | h
      · exact Or.inl (by rw [h, mul_zero, zero_pow (by decide : 3 ≠ 0)])
      right
      rw [natDegree_pow]
      have := natDegree_mul_le (p := Q) (q := poly k x.1)
      omega
    · intro i hi
      rw [← ZMod.expand_card, coeff_expand (by decide), ite_eq_right (by omega)]
  · rcases crtSmall l x.2 with h | h
    · exact Or.inl (by rw [h, mul_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, neg_zero])
    right
    rw [natDegree_neg]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X, natDegree_pow]
    have := natDegree_mul_le (p := Q) (q := poly l x.2)
    omega
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [coeff_neg, coeff_X_mul, ← ZMod.expand_card, coeff_expand (by decide),
        ite_eq_right (by omega), neg_zero]

theorem admShift (M r : ℕ) (W h : P) (hw : Adm M W)
    (hm : r + h.natDegree < M-1) (p : Vec r) :
    Adm M (W + shift r h p) := by
  apply admAdd hw
  · right
    refine (natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt ?_)
    refine natDegree_mul_le.trans_lt ?_
    rwa [crtDeg]
  · intro i hi
    have hz : (i : ZMod 3) + 1 = 0 := by
      rw [← Nat.cast_one (R := ZMod 3), ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      omega
    rw [shift, coeff_derivative, hz, mul_zero]

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

theorem pars (C q e : ℕ) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n →
      (r = n / (10^32*(C+1)) ∨ r = n / (10^32*(C+1)) + 1) →
      let D := 10^30 * (C+1)
      let N := n+r-1
      let H := n/(10^32*(C+1))
      let a := (n-2*r+2)/3 - 3*H
      let _J := band D n N
      1 ≤ n ∧ 4 ≤ r ∧ r ≤ n ∧ r + e < N ∧ (H:ℝ) < 9/100*(n:ℝ) ∧
      ∀ z : ℕ, z ≤ 3*q →
        9/100*(n:ℝ) ≤ 1/10*((N-z:ℕ):ℝ) ∧ 33/100*((N-z:ℕ):ℝ) ≤ (a:ℝ) ∧
        z ≤ a ∧ (z:ℝ) ≤ 1/10*((N-z:ℕ):ℝ) := by
  let T := 10^32*(C+1)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨(q+e+4)*T, ?_⟩
  intro n r hn hr D N H a J
  have hh : q+e+4 ≤ H := (Nat.le_div_iff_mul_le hT).mpr hn
  have ht : 10000 * H ≤ n := by
    have : 10000 ≤ T := by unfold T; norm_num; omega
    exact (Nat.mul_le_mul_right H this).trans (Nat.mul_div_le n T)
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · field_simp
    norm_cast
    omega
  intro z hz
  refine ⟨?_,?_,by omega,?_⟩ <;> field_simp <;> norm_cast <;> omega

private lemma card_band (D n N : ℕ) (hD : 100 ≤ D) (hn : n ≤ N) :
    (1/(D:ℝ))*n ≤ ((band D n N).card:ℝ) + 1 := by
  let x := (1/3 - 2*(1/(D:ℝ)))*(n:ℝ)
  let y := (1/3 - 1/(D:ℝ))*(n:ℝ)
  have h₀ : (1/(D:ℝ))*n ≤ (n:ℝ)/100 := by
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hD)
  have h₁ : 0 ≤ (1/(D:ℝ))*n := by positivity
  have hx := Nat.floor_le (show 0 ≤ x by unfold x; linarith)
  have hy := Nat.floor_le (show 0 ≤ y by unfold y; linarith)
  have hyn : ⌊y⌋₊ ≤ n := by
    have : y ≤ n := by unfold y; linarith
    exact_mod_cast hy.trans this
  have hsub : Ioc ⌊x⌋₊ ⌊y⌋₊ ⊆ band D n N := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,(Nat.cast_le.mpr hu).trans hy⟩
    exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hl)
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have hc' : (⌊y⌋₊:ℝ) ≤ (band D n N).card + (⌊x⌋₊:ℝ) := by
    exact_mod_cast (show ⌊y⌋₊ ≤ (band D n N).card + ⌊x⌋₊ by omega)
  have hy' := Nat.lt_floor_add_one y
  have he : y-x = (1/(D:ℝ))*n := by unfold x y; ring
  linarith only [he,hy',hx,hc']

theorem mass_band (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n →
      (r = n / (10^32*(C+1)) ∨ r = n / (10^32*(C+1)) + 1) →
      let D := 10^30 * (C+1)
      let N := n+r-1
      let J := band D n N
      (1:ℝ)/D ≤ mass J ∧ ∀ d ∈ J, N < 4*d := by
  let T := 10^32*(C+1)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T, ?_⟩
  intro n r hn hr D N J
  have hD : 100 ≤ D := by unfold D; norm_num; omega
  have hD' : 0 < D := by omega
  have he : T = 100*D := by unfold T D; ring
  have hnD : 100*D ≤ n := by rwa [← he]
  change r = n/T ∨ r = n/T + 1 at hr
  have hht : 1 ≤ n/T := (Nat.le_div_iff_mul_le hT).mpr (by rw [one_mul]; exact hn)
  have hh : 100*(n/T) ≤ n := by
    have : 100 ≤ T := by rw [he]; exact Nat.le_mul_of_pos_right _ hD'
    exact (Nat.mul_le_mul_right (n/T) this).trans (Nat.mul_div_le n T)
  have hn' : 0 < n := by omega
  have h₀ : (1/(D:ℝ))*n ≤ (n:ℝ)/100 := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hD)
  have hd (d : ℕ) (h : d ∈ J) : 4 ≤ d ∧ N < 4*d ∧ 3*d ≤ n := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp h).2
    have h₁ : 3*n ≤ 10*d := by
      have : 3*(n:ℝ) ≤ 10*d := by linarith only [hl,h₀,show (0:ℝ) ≤ n by positivity]
      exact_mod_cast this
    have h₂ : 3*d ≤ n := by
      have : 3*(d:ℝ) ≤ n := by linarith only [hu, show 0 ≤ (1/(D:ℝ))*n by positivity]
      exact_mod_cast this
    omega
  refine ⟨?_,fun d h => (hd d h).2.1⟩
  have h₃ : 3 ≤ (1/(D:ℝ))*n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right D (show 3 ≤ 100 by decide)).trans hnD
  have hc : (1/(D:ℝ))*n ≤ (J.card:ℝ)+1 := card_band D n N hD (by omega)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
  calc
    _ ≤ (J.card:ℝ) * 3 := by linarith only [h₃,hc]
    _ = ∑ _d ∈ J, (3:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*(n:ℝ) * mass J := by
      rw [mass,mul_sum]
      refine sum_le_sum fun d h => ?_
      obtain ⟨hd4,_,hn3⟩ := hd d h
      have ht : 1 ≤ 2*(d:ℝ)*wt d := by
        unfold wt
        rw [zpow_neg,zpow_natCast,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
        exact ir_lb d hd4
      have ht' : 3*(d:ℝ) ≤ n := by exact_mod_cast hn3
      linarith only [ht,mul_le_mul_of_nonneg_right ht' (by unfold wt; positivity : 0 ≤ wt d)]

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

theorem anchor (N n H a : ℕ) (u g : P) (hN : u.natDegree = N) (hu : u ≠ 0)
    (hd : g ∣ u) (hr : repDeg N u ≤ H) (hH : (H:ℝ) < 9/100*(n:ℝ))
    (hp : let z := g.natDegree
          9/100*(n:ℝ) ≤ 1/10*((N-z:ℕ):ℝ) ∧ 33/100*((N-z:ℕ):ℝ) ≤ (a:ℝ) ∧
          z ≤ a ∧ (z:ℝ) ≤ 1/10*((N-z:ℕ):ℝ))
    (hs : event (N-g.natDegree) (u/g)) :
    bigSimpleDeg N a u = 0 ∧ ∃ p : P, p.Monic ∧ Irreducible p ∧ p ∣ u ∧
      ¬ p^2 ∣ u ∧ (9:ℝ)/100*n ≤ p.natDegree := by
  obtain ⟨hl,ha,hg,_⟩ := hp
  have hg0 := ne_zero_of_dvd_ne_zero hu hd
  have he := EuclideanDomain.mul_div_cancel' hg0 hd
  constructor
  · have limit (p : P) (hm : p.Monic) (hi : Irreducible p) (hv : p ∣ u) : p.natDegree ≤ a := by
      rw [← he] at hv
      rcases hi.prime.dvd_mul.mp hv with h | h
      · exact (natDegree_le_of_dvd h hg0).trans hg
      exact Nat.cast_le.mp ((hs.2 p hm hi h).trans ha)
    unfold bigSimpleDeg
    refine sum_eq_zero fun d _ => ?_
    split
    next h =>
      rw [(@Finset.filter_eq_empty_iff _ _ (Classical.decPred _) _).mpr ?_, card_empty, mul_zero]
      intro c _ hc
      have hd' := limit _ (crtMonic d c) hc.1 hc.2.1
      rw [crtDeg] at hd'
      exact h.not_ge hd'
    next => rfl
  · obtain ⟨p,hm,hi,hv,hp⟩ := hs.1
    have hpu : p ∣ u := he ▸ dvd_mul_of_dvd_right hv g
    have hlarge := hl.trans hp.le
    refine ⟨p,hm,hi,hpu,?_,hlarge⟩
    intro h2
    let R (d : ℕ) := @Finset.filter (Vec d) (fun c =>
      Irreducible (monicPoly d c) ∧ (monicPoly d c)^2 ∣ u) (Classical.decPred _) univ
    have hc : 0 < (R p.natDegree).card := by
      refine card_pos.mpr ⟨(fun i => p.coeff i), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ _, ?_⟩⟩
      rw [← ir_repr _ p hm rfl]
      exact ⟨hi,h2⟩
    have hmem : p.natDegree ∈ range (N+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((natDegree_le_of_dvd hpu hu).trans_eq hN))
    have hh : p.natDegree ≤ repDeg N u := (Nat.le_mul_of_pos_right _ hc).trans
      (single_le_sum (f := fun d => d*(R d).card) (fun _ _ => Nat.zero_le _) hmem)
    exact (hH.trans_le hlarge).not_ge (Nat.cast_le.mpr (hh.trans hr))

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

theorem weight {ι : Type} [Fintype ι] [Nonempty ι] (D : ℕ) (τ : ℝ) (f g : ι → ℝ)
    (bad largeU largeV ok : ι → Prop) [DecidablePred bad] (hd : 0 < D) (hτ : 6 * (D:ℝ) * τ ≤ β/6)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 3*(D:ℝ))
    (hl : density largeU ≤ τ) (hr : density largeV ≤ τ)
    (hz : (3:ℝ)/4 * β ≤ (∑ x, f x*g x) / (Fintype.card ι : ℝ))
    (hb : (∑ x, if bad x then g x else 0) / (Fintype.card ι : ℝ) < β/4)
    (hi : ∀ x, f x = 1 → ¬bad x → ¬largeU x → ¬largeV x → ok x) :
    β / (10 * (D:ℝ)) ≤ density ok := by
  let m (p : ι → Prop) (x : ι) := 3*(D:ℝ) * (if p x then (1:ℝ) else 0)
  have hn (p : ι → Prop) (x : ι) : 0 ≤ m p x := by
    unfold m
    split <;> positivity
  have hm (p : ι → Prop) (x : ι) (hp : p x) : g x ≤ m p x := by
    unfold m
    rw [ite_eq_left hp, mul_one]
    exact (hg x).2
  have hx (x : ι) : f x * g x ≤
      (if bad x then g x else 0) + m largeU x + m largeV x + m ok x := by
    have hbad : 0 ≤ if bad x then g x else 0 := by split; exacts [(hg x).1, le_rfl]
    rcases hf x with h | h
    · rw [h, zero_mul]
      exact add_nonneg (add_nonneg (add_nonneg hbad (hn _ x)) (hn _ x)) (hn _ x)
    rw [h, one_mul]
    by_cases a : bad x
    · rw [ite_eq_left a]
      exact ((le_add_of_nonneg_right (hn _ x)).trans (le_add_of_nonneg_right
        (hn _ x))).trans (le_add_of_nonneg_right (hn _ x))
    rw [ite_eq_right a, zero_add]
    by_cases u : largeU x
    · linarith only [hm largeU x u, hn largeV x, hn ok x]
    by_cases v : largeV x
    · linarith only [hm largeV x v, hn largeU x, hn ok x]
    exact (hm ok x (hi x h a u v)).trans (le_add_of_nonneg_left (add_nonneg (hn _ x) (hn _ x)))
  have hmean (p : ι → Prop) : (∑ x, m p x) / (Fintype.card ι : ℝ) = 3 * D * density p := by
    unfold m density
    rw [← mul_sum, sum_boole, mul_div_assoc]
  have hsum := hz.trans
    (div_le_div_of_nonneg_right (sum_le_sum fun x _ => hx x) (by positivity))
  simp only [sum_add_distrib, add_div, hmean] at hsum
  have hc : 0 ≤ 3 * (D:ℝ) := by positivity
  have hβ : 0 ≤ β := by unfold β; norm_num
  apply (div_le_iff₀ (by positivity : 0 < 10 * (D:ℝ))).mpr
  linarith only [hsum, hb, hτ, hβ, mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hr hc]

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

private lemma factor_sum (J : Finset ℕ) (T : ∀ d, Finset (Vec d)) (v : P) (hv : v ≠ 0)
    (hT : ∀ d ∈ J, ∀ c ∈ T d, Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v) :
    ∑ d ∈ J, d * (T d).card ≤ v.natDegree := by
  let F (i : Sigma Vec) := monicPoly i.1 i.2
  have hi : Function.Injective F := by
    rintro ⟨d,c⟩ ⟨e,t⟩ h
    change monicPoly d c = monicPoly e t at h
    have he := congrArg natDegree h
    rw [crtDeg, crtDeg] at he
    subst e
    rw [show c = t from crtInj d (add_left_cancel h)]
  have h (i : Sigma Vec) (hi : i ∈ J.sigma T) :
      i.2 ∈ ir i.1 ∧ F i ∣ v := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hi
    obtain ⟨h₃,h₄⟩ := hT i.1 h₁ i.2 h₂
    exact ⟨mem_filter.mpr ⟨mem_univ _,h₃⟩,h₄⟩
  have hp : (∏ i ∈ J.sigma T, F i) ∣ v := by
    refine prod_dvd_of_coprime ?_ (fun i h' => (h i h').2)
    intro i h₁ j h₂ hij
    exact cop_diff (h i h₁).1 (h j h₂).1 (fun he => hij (hi he))
  have hd := natDegree_le_of_dvd hp hv
  rw [natDegree_prod_of_monic _ F (fun i _ => crtMonic _ _), sum_sigma] at hd
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hd
  intro d _
  simp only [F, crtDeg, sum_const, smul_eq_mul, mul_comm]

theorem rep_bound (N : ℕ) (x y : P) (hne : x^3 - X*y^3 ≠ 0) :
    repDeg N (x^3 - X*y^3) ≤ (EuclideanDomain.gcd x y).natDegree := by
  have hg : EuclideanDomain.gcd x y ≠ 0 := by
    intro h
    obtain ⟨rfl,rfl⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h
    exact hne (by simp)
  unfold repDeg
  refine factor_sum _ _ _ hg ?_
  intro d _ c hc
  obtain ⟨hi,hs⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc).2
  have hy : monicPoly d c ∣ y^3 := by
    simpa only [map_sub, PT.derivCube, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
       zero_sub, dvd_neg] using PT.derivDvd hs
  have hx := (dvd_sub_left (dvd_mul_of_dvd_right hy X)).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs)
  exact ⟨hi,EuclideanDomain.dvd_gcd (hi.prime.dvd_of_dvd_pow hx) (hi.prime.dvd_of_dvd_pow hy)⟩

theorem row_le (N : ℕ) (J : Finset ℕ) (v : P) (hv : v.natDegree = N) (hN : 0 < N)
    (hj : ∀ d ∈ J, N < 4*d) (D : ℕ) (hd : 0 < D) (hm : 1 / (D:ℝ) ≤ mass J) :
    0 ≤ row J v ∧ row J v ≤ 3*(D:ℝ) := by
  let T (d : ℕ) := @Finset.filter (Vec d)
    (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v) (Classical.decPred _) univ
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hv
    omega
  have hdeg := factor_sum J T v hv0 (fun _ _ _ hc => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc).2)
  have hcnt : ∑ d ∈ J, (T d).card ≤ 3 := by
    have hl : (N+1) * ∑ d ∈ J, (T d).card ≤ 4 * ∑ d ∈ J, d * (T d).card := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun d h => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (hj d h)
    have hlt : (N+1) * ∑ d ∈ J, (T d).card < (N+1)*4 := by omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
  have hc : ∑ d ∈ J, ct d v ≤ 3 := by
    change ∑ d ∈ J, ((T d).card : ℝ) ≤ 3
    exact_mod_cast hcnt
  have hp : 0 < mass J := lt_of_lt_of_le (by positivity) hm
  have hm' : 1 / mass J ≤ (D:ℝ) := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mp hm
  unfold row
  have hn : 0 ≤ ∑ d ∈ J, ct d v := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  exact ⟨mul_nonneg (by positivity) hn,
    (mul_le_mul hm' hc hn (by positivity)).trans_eq (mul_comm _ _)⟩

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

lemma tailInj (k l : ℕ) (Q W : P) (hq : Q ≠ 0) : Function.Injective (U k l Q W) := by
  have hpow (a b : P) (h : a^3 = b^3) : a = b := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 3)
    rw [sub_pow_char, h, sub_self]
  intro x y h
  have he := mul_left_cancel₀ (pow_ne_zero 3 hq) (add_left_cancel h)
  have hy := congrArg derivative he
  simp only [map_sub, PT.derivCube, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
    zero_sub, neg_inj] at hy
  rw [hy] at he
  exact Prod.ext (crtInj k (hpow _ _ (sub_left_inj.mp he))) (crtInj l (hpow _ _ hy))

lemma tailNonzero {M : ℕ} {v : P} (h3 : ¬3 ∣ M) (ha : Adm M v) : v ≠ 0 := by
  have hc : (v - derivative (X^M)).coeff (M-1) = 0 := by
    rcases ha.1 with h|h
    · rw [h, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt h
  intro hv
  rw [hv, coeff_sub, coeff_zero, derivative_X_pow, coeff_C_mul_X_pow, ite_eq_left rfl,
    zero_sub, neg_eq_zero] at hc
  exact h3 ((ZMod.natCast_eq_zero_iff _ _).mp hc)

theorem tail (M H k l K : ℕ) (Q W : P) (hM : 1 ≤ M) (h3 : ¬3 ∣ M)
    (hs : (2*M)/3 ≤ k+l+K) (hq : Q ≠ 0) (ha : ∀ x, Adm M (U k l Q W x))
    (hrep : ∀ (N : ℕ) (x y : P), x^3 - X*y^3 ≠ 0 →
      repDeg N (x^3 - X*y^3) ≤ (EuclideanDomain.gcd x y).natDegree) :
    density (fun x => H < repDeg (M-1) (U k l Q W x)) ≤
      2 * (3:ℝ)^K * (3:ℝ)^(-(H:ℤ)) := by
  let s := (M+2)/3
  let R (p : Vec s × Vec s) := poly s p.1 ^ 3 - X * poly s p.2 ^ 3
  let A := @filter (Vec s × Vec s) (fun p => Adm M (R p)) (Classical.decPred _) univ
  let B := @filter (Vec s × Vec s) (fun p =>
    H ≤ (EuclideanDomain.gcd (poly s p.1) (poly s p.2)).natDegree) (Classical.decPred _) A
  obtain ⟨hr,hc,hg,_⟩ := PT.g2 M H hM h3
  change A.card = 3 ^ (M-s) at hc
  change (B.card : ℝ) ≤ (3/2:ℝ) * A.card * (3:ℝ)^(-(H:ℤ)) at hg
  have hex (x : Vec k × Vec l) : ∃ p ∈ A, U k l Q W x = R p :=
    hr _ (ha x)
  choose f hf he using hex
  have hi : Function.Injective f := fun x y h => tailInj k l Q W hq
    ((he x).trans ((congrArg R h).trans (he y).symm))
  let S := @filter (Vec k × Vec l) (fun x => H < repDeg (M-1) (U k l Q W x))
    (Classical.decPred _) univ
  have hB : S.card ≤ B.card := by
    refine card_le_card_of_injOn f ?_ hi.injOn
    intro x hx
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf x, ?_⟩
    have h := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2
    have hn := tailNonzero h3 (ha x)
    rw [he x] at h hn
    exact h.le.trans (hrep _ _ _ hn)
  have hA : (A.card : ℝ) ≤ (3:ℝ)^K * Fintype.card (Vec k × Vec l) := by
    rw [hc, Fintype.card_prod]
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold s; omega)
  unfold density
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (B.card:ℝ) := by exact_mod_cast hB
    _ ≤ _ := hg
    _ ≤ 2 * ((3:ℝ)^K * Fintype.card (Vec k × Vec l)) * (3:ℝ)^(-(H:ℤ)) := by
      gcongr
      norm_num
    _ = _ := by ring

end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

def IsGood (C n r k l : ℕ) (h W : P) (π : Vec r) (x : Vec k × Vec l) :=
  let u := U k l (QstarOf C) W x
  PairOk n (n+r-1) (H₀ C n) (a₀ C n r) (b₀ C n r) u (u + shift r h π)

lemma ave_eq {k l : ℕ} (f : Vec k × Vec l → ℝ) :
    avg f = (∑ x, f x) / (Fintype.card (Vec k × Vec l):ℝ) := by
  simp [avg,den,Vec,ZMod.card,pow_add]

lemma shifted (k l : ℕ) (Q W t : P) (x : Vec k × Vec l) :
    U k l Q W x + t = U k l Q (W+t) x := add_right_comm W _ t

set_option maxHeartbeats 1600000 in
theorem positive (C K : ℕ) (h : P) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → Axis C n r → ¬3 ∣ n+r →
      ∀ (k l : ℕ) (W : P), Box C K n r k l W →
        ∀ π : Vec r, 3/4*β ≤ Z C n r k l h W π →
          β/(10*(D₀ C:ℝ)) ≤ density (IsGood C n r k l h W π) := by
  let Q := QstarOf C
  have hq : Q ≠ 0 := qstar_ne C
  obtain ⟨n₁,hpar⟩ := pars C Q.natDegree h.natDegree
  obtain ⟨n₂,hband⟩ := mass_band C
  obtain ⟨n₃,htau⟩ := small C K
  obtain ⟨n₄,hbad⟩ := upper C K hC
  refine ⟨n₁+n₂+n₃+n₄,?_⟩
  rintro n r hn hr h3 k l W ⟨hs,ht,hu,hw,hmax⟩ π hz
  obtain ⟨hn1,hr4,_,he,hH,hcut⟩ := hpar n r (by omega) hr
  obtain ⟨hm,hj⟩ := hband n r (by omega) hr
  let T := shift r h π
  let u := U k l Q W
  let v := U k l Q (W+T)
  let N := n+r-1
  let J := J₀ C n r
  let g := G₀ C W
  have hdeg : 0 < N := by omega
  have hd : 0 < D₀ C := by unfold D₀; positivity
  have hwt : Adm (n+r) (W + T) := admShift _ r W h hw he π
  have huA : ∀ x, Adm (n+r) (u x) := admU _ k l Q W hw hmax
  have hvA : ∀ x, Adm (n+r) (v x) := admU _ k l Q (W+T) hwt hmax
  have hdu : ∀ x, (u x).natDegree = N := degU n r k l Q W h3 hw.1 hmax
  have hdv : ∀ x, (v x).natDegree = N := degU n r k l Q (W+T) h3 hwt.1 hmax
  refine weight (D₀ C) (τ C K n) (fun x => F C n r W (u x)) (fun x => row J (v x))
    (fun x => Bad C n r (v x)) (fun x => H₀ C n < repDeg N (u x))
    (fun x => H₀ C n < repDeg N (v x)) _ hd (htau n (by omega))
    (fun _ => F_ind _ _ _ _ _) (fun x => row_le N J _ (hdv x) hdeg hj _ hd hm)
    (tail (n+r) _ k l K Q W (by omega) h3 hs hq huA rep_bound)
    (tail (n+r) _ k l K Q (W+T) (by omega) h3 hs hq hvA rep_bound) ?_ ?_ ?_
  · unfold Z at hz
    rw [ave_eq] at hz
    simp only [shifted] at hz
    exact hz
  · rw [← ave_eq]
    exact hbad n r (by omega) hr h3 k l (W+T) ⟨hs,ht,hu,hwt,hmax⟩
  intro x hf hnb hnu hnv
  have hrU := le_of_not_gt hnu
  have hrV := le_of_not_gt hnv
  have hbig : (bigSimpleDeg N (a₀ C n r) (v x) : ℝ) ≤ b₀ C n r :=
    le_of_not_gt (fun hgt => hnb ⟨hrV,hgt⟩)
  have hsm : event (N-g.natDegree) (u x/g) := by
    unfold F at hf
    split at hf
    · assumption
    · norm_num at hf
  have hg : g ∣ Q^3 := EuclideanDomain.gcd_dvd_right _ _
  have hgu : g ∣ u x := dvd_add (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hg _)
  have hzg : g.natDegree ≤ 3*Q.natDegree := by
    simpa only [natDegree_pow] using natDegree_le_of_dvd hg (pow_ne_zero 3 hq)
  obtain ⟨hzU,ha⟩ := anchor N n (H₀ C n) (a₀ C n r) _ g (hdu x)
    (tailNonzero h3 (huA x)) hgu hrU hH (hcut g.natDegree hzg) hsm
  unfold IsGood
  simp only [shifted]
  refine ⟨hrU,hrV,?_,ha⟩
  change (bigSimpleDeg N (a₀ C n r) (u x):ℝ) + (bigSimpleDeg N (a₀ C n r) (v x):ℝ) ≤ _
  rwa [hzU,Nat.cast_zero,zero_add]
end AB

namespace AB
open Polynomial Finset SG SS SX Filter Topology
open scoped Classical

/-- Uniform per-box density with an exponentially small exceptional set of squarefree axes.
The lower bound is 7 / (100000 * 10^30 * (C+1)), independent of the box, n and r. -/
theorem perBox (C K : ℕ) (h : P) (hC : 1 ≤ C) (hh : h ≠ 0) :
    ∃ (c A : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < A ∧
      ∀ n r : ℕ, n₀ ≤ n → Axis C n r → ¬3 ∣ n+r →
        ∀ (k l : ℕ) (W : P), Box C K n r k l W →
          failProb r (fun π => shift r h π = 0 ∨
            density (IsGood C n r k l h W π) < β/(10*(D₀ C:ℝ))) ≤ A * (3:ℝ)^(-c*(n:ℝ)) := by
  obtain ⟨c,A,n₁,hc,ha,hz⟩ := corr C K h hC hh
  obtain ⟨d,n₂,hd,hzero⟩ := zero_shift C h hh
  obtain ⟨n₃,hgood⟩ := positive C K h hC
  obtain ⟨n₄,hpar⟩ := pars C 0 0
  refine ⟨min c d,1+A,n₁+n₂+n₃+n₄,lt_min hc hd,by positivity,?_⟩
  intro n r hn hr h3 k l W hw
  obtain ⟨_,hr4,hrn,_⟩ := hpar n r (by omega) hr
  refine le_trans ?_ (combine n c d A ha)
  refine le_trans ?_ (add_le_add (hzero n r (by omega) hr hr4 hrn)
      (hz n r (by omega) hr h3 k l W hw))
  apply union_bound
  intro π hπ
  exact hπ.imp_right fun hsmall =>
    lt_of_not_ge fun hlarge => hsmall.not_ge (hgood n r (by omega) hr h3 k l W hw π hlarge)
end AB

namespace CH
open Finset
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]

noncomputable def hat (f : A → ℝ) (ψ : AddChar A ℂ) : ℂ :=
  𝔼 x, (f x : ℂ) * conj (ψ x)

omit [AddCommGroup A] in
lemma conjAvg (f : A → ℂ) :
    conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

lemma conjHat (f : A → ℝ) (ψ : AddChar A ℂ) :
    conj (hat f ψ) = 𝔼 x, (f x : ℂ) * ψ x := by
  simp only [hat, conjAvg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

lemma synthHat (f : A → ℝ) (x : A) :
    ∑ ψ : AddChar A ℂ, hat f ψ * ψ x = (f x : ℂ) := by
  classical
  have h (y : A) : ∑ ψ : AddChar A ℂ, conj (ψ y) * ψ x =
      if x = y then (Fintype.card A : ℂ) else 0 := by
    simp_rw [mul_comm (conj _), ← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv,
      ← AddChar.map_sub_eq_div, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [hat, expect_mul, mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← mul_sum, h, mul_comm (↑(f _) : ℂ)]
  exact expect_boole_mul (fun y => (f y : ℂ)) x

lemma parsevalHat (f : A → ℝ) :
    ∑ ψ : AddChar A ℂ, ‖hat f ψ‖ ^ 2 = 𝔼 x, (f x) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow,
    ← Complex.mul_conj', conjHat, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (hat f _) (↑(f x) : ℂ), ← mul_sum, synthHat, pow_two]

theorem hat_shift (f : A → ℝ) (y : A) (ψ : AddChar A ℂ) :
    hat (fun x => f (x + y)) ψ = ψ y * hat f ψ := by
  simp_rw [add_comm _ y]
  rw [hat, hat, mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  have hu : ψ y * conj (ψ y) = 1 := by
    rw [Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow]
  change (f (y+x) : ℂ) * conj (ψ x) = ψ y * ((f (y+x) : ℂ) * conj (ψ (y+x)))
  rw [AddChar.map_add_eq_mul, map_mul, mul_left_comm (ψ y), ← mul_assoc (ψ y), hu, one_mul]

variable {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype X] [Nonempty X]
open scoped Classical

theorem hat_sub (f g : G → ℝ) (χ : AddChar G ℂ) :
    hat (fun y => f y - g y) χ = hat f χ - hat g χ := by
  simp only [hat, Complex.ofReal_sub, sub_mul, expect_sub_distrib]

theorem variation (f : G → ℝ) (g : I → G → ℝ) (s : I → X → G) (ε : ℝ)
    (hε : 0 ≤ ε) (hf : ∀ y, |f y| ≤ 1)
    (hg : ∀ (i : I) (χ : AddChar G ℂ), hat (g i) χ ≠ 0 → hat (g i) χ = hat f χ)
    (hs : ∀ χ : AddChar G ℂ,
      (𝔼 i : I, if hat (g i) χ ≠ 0 ∧ ∃ x, χ (s i x) ≠ 1 then (1:ℝ) else 0) ≤ ε) :
    (𝔼 i : I, 𝔼 y : G, 𝔼 x : X, (g i (y + s i x) - g i y)^2) ≤ 4 * ε := by
  let a (i : I) (χ : AddChar G ℂ) : ℝ :=
    if hat (g i) χ ≠ 0 ∧ ∃ x, χ (s i x) ≠ 1 then 1 else 0
  have hpoint (i : I) (x : X) :
      (𝔼 y : G, (g i (y + s i x) - g i y)^2) ≤
      ∑ χ : AddChar G ℂ, a i χ * (4 * ‖hat f χ‖^2) := by
    rw [← parsevalHat (fun y => g i (y + s i x) - g i y)]
    refine sum_le_sum fun χ _ => ?_
    rw [hat_sub (fun y => g i (y + s i x)) (g i), hat_shift, ← sub_one_mul]
    unfold a
    split
    · next h =>
        rw [hg i χ h.1, one_mul, norm_mul, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hn := norm_sub_le (χ (s i x)) 1
        rw [AddChar.norm_apply, norm_one] at hn
        nlinarith [norm_nonneg (χ (s i x) - 1)]
    · next h =>
        by_cases he : hat (g i) χ = 0
        · simp [he]
        · have hu : χ (s i x) = 1 := by
            by_contra hu
            exact h ⟨he, x, hu⟩
          simp [hu]
  calc
    _ ≤ 𝔼 i : I, ∑ χ : AddChar G ℂ, a i χ * (4 * ‖hat f χ‖^2) := by
      refine expect_le_expect fun i _ => ?_
      rw [expect_comm]
      exact expect_le univ_nonempty fun x _ => hpoint i x
    _ ≤ ∑ χ : AddChar G ℂ, ε * (4 * ‖hat f χ‖^2) := by
      rw [expect_sum_comm]
      refine sum_le_sum fun χ _ => ?_
      rw [← expect_mul]
      exact mul_le_mul_of_nonneg_right (hs χ) (by positivity)
    _ = 4 * ε * (𝔼 y, (f y)^2) := by
      rw [← mul_sum, ← mul_sum, parsevalHat]
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      refine expect_le univ_nonempty fun y _ => ?_
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf y) 2

end CH

namespace CH
open Finset
open scoped Classical BigOperators

variable {G V : Type} [AddCommGroup G] [Fintype G] [Module (ZMod 3) G]
    [AddCommGroup V] [Module (ZMod 3) V]

noncomputable def proj (T : G →ₗ[ZMod 3] V) (f : G → ℝ) (y : G) :=
  𝔼 z : (LinearMap.ker T), f (y + z.val)

theorem proj_prop (T : G →ₗ[ZMod 3] V) (f : G → ℝ) :
    (𝔼 y, proj T f y) = (𝔼 y, f y) ∧
    (∀ χ : AddChar G ℂ, hat (proj T f) χ ≠ 0 →
      hat (proj T f) χ = hat f χ ∧ ∀ z, T z = 0 → χ z = 1) := by
  constructor
  · unfold proj
    rw [expect_comm]
    calc
      _ = 𝔼 _ : LinearMap.ker T, 𝔼 y, f y := by
        refine expect_congr rfl fun z _ => ?_
        exact Fintype.expect_equiv (Equiv.addRight z.val) _ _ (fun _ => rfl)
      _ = _ := Fintype.expect_const _
  intro χ h
  have ht (z : G) (hz : T z = 0) : χ z = 1 := by
    have hinv : (fun y => proj T f (y + z)) = proj T f := by
      funext y
      unfold proj
      let k : LinearMap.ker T := ⟨z, LinearMap.mem_ker.mpr hz⟩
      refine Fintype.expect_equiv (Equiv.addLeft k) _ _ fun v => ?_
      exact congrArg f (add_assoc y z v.val)
    apply mul_right_cancel₀ h
    rw [← hat_shift (proj T f) z χ, hinv, one_mul]
  refine ⟨?_, ht⟩
  calc
    _ = 𝔼 z : LinearMap.ker T, hat (fun y => f (y + z.val)) χ := by
      simp only [hat, proj, Complex.ofReal_expect, expect_mul]
      rw [expect_comm]
    _ = 𝔼 _ : LinearMap.ker T, hat f χ := by
      refine expect_congr rfl fun z _ => ?_
      rw [hat_shift, ht z.val (LinearMap.mem_ker.mp z.property), one_mul]
    _ = _ := Fintype.expect_const _

theorem proj_avg (T : G →ₗ[ZMod 3] V) (f : G → ℝ) (y : G) :
    proj T f y = 𝔼 z ∈ (univ : Finset G).filter (fun z => T z = T y), f z := by
  unfold proj
  refine expect_bij (fun v _ => y + v.val) ?_ (fun _ _ => rfl) ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _, by rw [map_add, LinearMap.mem_ker.mp v.property, add_zero]⟩
  · intro a _ b _ h
    exact Subtype.ext (add_left_cancel h)
  · intro z hz
    have he : T (z - y) = 0 := by rw [map_sub, (mem_filter.mp hz).2, sub_self]
    exact ⟨⟨z - y, LinearMap.mem_ker.mpr he⟩, mem_univ _, add_sub_cancel _ _⟩

end CH

namespace CH
variable {G V : Type} [AddCommGroup G] [Module (ZMod 3) G] [AddCommGroup V] [Module (ZMod 3) V]

theorem factor (T : G →ₗ[ZMod 3] V) (χ : AddChar G ℂ)
    (h : ∀ y, T y = 0 → χ y = 1) :
    ∃ ξ : V →ₗ[ZMod 3] ZMod 3, ∀ y, ξ (T y) = 0 ↔ χ y = 1 := by
  have hr := Complex.isPrimitiveRoot_exp 3 (by decide)
  let ψ := AddChar.zmodChar 3 hr.pow_eq_one
  have hi : Function.Injective ψ := by
    intro a b hab
    exact ZMod.val_injective 3 (hr.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab)
  have hm (x : G) : ∃ a, ψ a = χ x := by
    have hc : χ x ^ 3 = 1 := by
      rw [← χ.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod 3),
        ZMod.natCast_self, zero_smul, χ.map_zero_eq_one]
    obtain ⟨j,hj,he⟩ := hr.eq_pow_of_pow_eq_one hc
    refine ⟨(j : ZMod 3), ?_⟩
    rwa [AddChar.zmodChar_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  choose m hm using hm
  let a : G →+ ZMod 3 := {
    toFun := m
    map_zero' := hi (by rw [hm, χ.map_zero_eq_one, ψ.map_zero_eq_one])
    map_add' := fun x y => hi (by rw [hm, χ.map_add_eq_mul, ψ.map_add_eq_mul, hm, hm]) }
  let f := a.toZModLinearMap 3
  have hf (x : G) : f x = 0 ↔ χ x = 1 := by
    change m x = 0 ↔ χ x = 1
    rw [← hi.eq_iff, hm, ψ.map_zero_eq_one]
  have hk : T.ker ≤ f.ker := fun x hx => (hf x).mpr (h x hx)
  obtain ⟨ξ, hξ⟩ := ((T.ker.liftQ f hk).comp T.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨ξ, fun y => ?_⟩
  have he := LinearMap.congr_fun hξ (T.quotKerEquivRange (Submodule.Quotient.mk y))
  rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.quotKerEquivRange_apply_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] at he
  rw [he, hf]
end CH

namespace CH
open SG AB Polynomial Finset
open scoped Classical

theorem pol_add (n : ℕ) (y z : Vec n) :
    poly n (y+z) = poly n y + poly n z := by
  simp only [poly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

noncomputable def T (n r : ℕ) (π : Vec r) : Vec n →ₗ[ZMod 3] P where
  toFun y := derivative (monicPoly r π * poly n y)
  map_add' y z := by rw [pol_add, mul_add, map_add]
  map_smul' c y := by
    have h : poly n (c • y) = c • poly n y := by
      simp only [poly, Pi.smul_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul,
        Finset.mul_sum, mul_assoc]
    rw [h, mul_smul_comm, map_smul]
    rfl

noncomputable def origin (n r : ℕ) (π : Vec r) (y : Vec n) :=
  derivative (monicPoly r π * monicPoly n y)

theorem affine (n r : ℕ) (π : Vec r) (y z : Vec n) :
    origin n r π (y + z) = origin n r π y + T n r π z := by
  have h : monicPoly n (y + z) = monicPoly n y + poly n z := by
    rw [monicPoly, pol_add, ← add_assoc]
    rfl
  rw [origin, h, mul_add, map_add]
  rfl

theorem exists_ker_vec (n r : ℕ) (π : Vec r) (hπ : π ∈ SG.sq r)
    (x : Vec ((n-2*r+2)/3)) :
    ∃ v : Vec n, poly n v = monicPoly r π ^ 2 * poly _ x ^ 3 ∧ T n r π v = 0 := by
  have low : ConicFiber.Low n (monicPoly r π ^ 2 * poly _ x ^ 3) := by
    rcases crtSmall _ x with h|h
    · left
      rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero]
    right
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow, natDegree_pow, crtDeg]
    omega
  obtain ⟨v,hv⟩ := ConicFiber.repr_low low
  refine ⟨v,hv.symm,?_⟩
  have eq := (ConicFiber.ker (crtMonic r π) (crtDeg r π)
    ((mem_filter.mp hπ).2) _ 0 (ConicFiber.low_pol n v) (Or.inl rfl)).mpr
      ⟨x, by rw [sub_zero]; exact hv.symm⟩
  rw [mul_zero, map_zero] at eq
  exact eq

theorem lifts (C L : ℕ) : ∃ K n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → 2*r < n → ¬3 ∣ n+r →
    ∃ k : ℕ, (∀ W : P, Adm (n+r) W → Box C K n r k k W) ∧
    ∀ π : Vec r, π ∈ SG.sq r → ∃ s : Vec k × Vec k → Vec n,
      ∀ x, T n r π (s x) = SG.U k k (QstarOf C) 0 x ∧
        (T n r π (s x) = 0 ∨ (T n r π (s x)).natDegree < n+r-1) ∧
        (∀ i : ℕ, i % 3 = 2 → (T n r π (s x)).coeff i = 0) ∧
        QstarOf C ∣ T n r π (s x) ∧
        (T n r π (s x) = 0 ∨ (T n r π (s x)).natDegree + L ≤ n+r-1) := by
  let Q := QstarOf C
  refine ⟨2*Q.natDegree + L + 4, 3*Q.natDegree + L + 1, ?_⟩
  intro n r hn hr _
  let k := (n+r-1-L)/3 - Q.natDegree
  have hmax : 3*Q.natDegree+3*max k k ≤ n+r-1 := by rw [max_self]; omega
  have hmax' : 3*Q.natDegree+3*max k k ≤ n+r-L-1 := by rw [max_self]; omega
  refine ⟨k,fun W hw => ⟨by omega,by omega,by omega,hw,hmax⟩,?_⟩
  intro π hπ
  let W := origin n r π 0
  have hw : Adm (n+r) W := ConicFiber.good_out (crtMonic r π) (crtDeg r π) (0 : Vec n)
  have lift (x : Vec k × Vec k) : ∃ y : Vec n, T n r π y = U k k Q 0 x := by
    obtain ⟨y,hy⟩ := ConicFiber.onto hr (crtMonic r π) (crtDeg r π)
      ((mem_filter.mp hπ).2) _ (admU _ _ _ _ _ hw hmax x)
    change origin n r π y = U k k Q W x at hy
    have h := affine n r π 0 y
    rw [zero_add, hy] at h
    refine ⟨y,add_left_cancel (a := W) ?_⟩
    rw [U, zero_add]
    exact h.symm
  choose s hs using lift
  refine ⟨s,fun x => ⟨hs x,?_⟩⟩
  rw [hs x]
  let M := n+r-L
  have hw' : Adm M (derivative (X^M)) := by simp [Adm]
  have a := admU _ _ _ _ _ hw' hmax' x
  have ah : U k k Q (derivative (X^M)) x - derivative (X^M) = U k k Q 0 x := by
    rw [U,U,zero_add,add_sub_cancel_left]
  simp only [Adm,ah] at a
  refine ⟨a.1.imp_right (fun h => by omega), a.2, ?_, a.1.imp_right (fun h => by omega)⟩
  rw [U,zero_add]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _

end CH

namespace CH
open SG AB Finset
open scoped Classical BigOperators

theorem origin_adm (n r : ℕ) (π : Vec r) (y : Vec n) : Adm (n+r) (origin n r π y) :=
  ConicFiber.good_out (crtMonic r π) (crtDeg r π) y

theorem origin_move {n r : ℕ} (hn : 2*r < n) (π : Vec r) (hπ : π ∈ SG.sq r)
    (f : P → ℝ) {u v : P} (hu : Adm (n+r) u) (hv : Adm (n+r) v) :
    (𝔼 y : Vec n, f (origin n r π y + u - v)) = 𝔼 y : Vec n, f (origin n r π y) := by
  have onto (w : P) (hw : Adm (n+r) w) : ∃ y, origin n r π y = w :=
    ConicFiber.onto hn (crtMonic r π) (crtDeg r π) ((mem_filter.mp hπ).2) _ hw
  obtain ⟨a,rfl⟩ := onto u hu
  obtain ⟨b,rfl⟩ := onto v hv
  have pivot (x : Vec n) : origin n r π x = origin n r π 0 + T n r π x := by
    simpa only [zero_add] using affine n r π 0 x
  refine Fintype.expect_equiv (Equiv.addRight (a-b)) _ _ fun y => ?_
  change _ = f (origin n r π (y+(a-b)))
  rw [affine,map_sub,pivot a,pivot b]
  rw [add_sub_assoc, add_sub_add_left_eq_sub]

theorem origin_exchange {n r : ℕ} (hn : 2*r < n) (π τ : Vec r)
    (hπ : π ∈ SG.sq r) (hτ : τ ∈ SG.sq r) (f : P → ℝ) :
    (𝔼 y : Vec n, f (origin n r π y)) = 𝔼 y : Vec n, f (origin n r τ y) := by
  let v := origin n r π 0
  have hv : Adm (n+r) v := origin_adm _ _ _ _
  calc
    _ = 𝔼 z : Vec n, 𝔼 y : Vec n, f (origin n r π y + origin n r τ z - v) := by
      simp_rw [origin_move hn π hπ f (origin_adm n r τ _) hv, Fintype.expect_const]
    _ = 𝔼 y : Vec n, 𝔼 z : Vec n, f (origin n r τ z + origin n r π y - v) := by
      rw [expect_comm]
      simp_rw [add_comm (origin n r π _) (origin n r τ _)]
    _ = _ := by
      simp_rw [origin_move hn τ hτ f (origin_adm n r π _) hv, Fintype.expect_const]

theorem transfer {n r : ℕ} (hn : 2*r < n) (hs : (SG.sq r).Nonempty)
    (B : Vec r → P → Prop) (e : ℝ) (hB : ∀ W, Adm (n+r) W → failProb r (fun π => B π W) ≤ e) :
    (𝔼 π : ↥(SG.sq r), 𝔼 y : Vec n, if B π.val (origin n r π.val y) then (1:ℝ) else 0) ≤ e := by
  obtain ⟨τ,hτ⟩ := hs
  calc
    _ = 𝔼 π : ↥(SG.sq r), 𝔼 y : Vec n, if B π.val (origin n r τ y) then (1:ℝ) else 0 := by
      refine expect_congr rfl fun π _ => ?_
      exact origin_exchange hn π.val τ π.property hτ (fun W => if B π.val W then 1 else 0)
    _ ≤ _ := by
      rw [expect_comm]
      refine expect_le univ_nonempty fun y _ => ?_
      refine le_trans (le_of_eq ?_) (hB _ (origin_adm n r τ y))
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,
        sum_coe_sort (SG.sq r) (fun π => if B π (origin n r τ y) then (1:ℝ) else 0),
        failProb,card_filter]
      simp

end CH

namespace CH
open Finset
open scoped Classical BigOperators

variable {X G I : Type} [Fintype X] [Nonempty X]

lemma localCmp (p : X → Prop) (bad : Prop) (f : X → ℝ) (u d M : ℝ)
    (hd : d ≤ 1) (hu : |u| ≤ 1)
    (hp : ¬ bad → d ≤ 𝔼 x, if p x then (1:ℝ) else 0)
    (hf : ¬ bad → ∀ x, p x → |f x| ≤ M) :
    d*u^2 ≤ 2*M^2 + 2*(𝔼 x, (f x-u)^2) + if bad then 1 else 0 := by
  have hv : 0 ≤ 𝔼 x, (f x-u)^2 := expect_nonneg fun _ _ => sq_nonneg _
  by_cases hb : bad
  · rw [ite_eq_left hb]
    have h := mul_le_mul_of_nonneg_right hd (sq_nonneg u)
    nlinarith [sq_abs u, abs_nonneg u, sq_nonneg M]
  rw [ite_eq_right hb, add_zero]
  refine (mul_le_mul_of_nonneg_right (hp hb) (sq_nonneg u)).trans ?_
  rw [expect_mul, mul_expect, ← Fintype.expect_const (ι := X) (2*M^2), ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  split
  · rename_i hx
    have hx' := hf hb x hx
    have hs : (f x)^2 ≤ M^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx' _
    nlinarith [sq_nonneg (2*f x-u)]
  · simp only [zero_mul]
    positivity

variable [Fintype G] [Nonempty G] [Fintype I] [Nonempty I]

theorem compare (g : I → G → ℝ) (w : I → G → X → ℝ)
    (p : I → G → X → Prop) (bad : I → G → Prop) (a d M r q : ℝ)
    (hd : d ≤ 1) (hd' : 0 ≤ d) (hg : ∀ i y, |g i y| ≤ 1)
    (ha : ∀ i, (𝔼 y, g i y) = a)
    (hp : ∀ i y, ¬ bad i y → d ≤ 𝔼 x, if p i y x then (1:ℝ) else 0)
    (hw : ∀ i y, ¬ bad i y → ∀ x, p i y x → |w i y x| ≤ M)
    (hr : (𝔼 i, 𝔼 y, if bad i y then (1:ℝ) else 0) ≤ r)
    (hq : (𝔼 i, 𝔼 y, 𝔼 x, (w i y x - g i y)^2) ≤ q) :
    d*a^2 ≤ 2*M^2 + 2*q + r := by
  have hh (i : I) : a^2 ≤ 𝔼 y, (g i y)^2 := by
    simpa only [mul_one,one_pow,Fintype.expect_const,ha] using
      expect_mul_sq_le_sq_mul_sq univ (g i) (fun _ => (1:ℝ))
  have hb (i : I) : d*a^2 ≤ 2*M^2 + 2*(𝔼 y, 𝔼 x, (w i y x-g i y)^2) +
       (𝔼 y, if bad i y then 1 else 0) := by
    refine (mul_le_mul_of_nonneg_left (hh i) hd').trans ?_
    rw [mul_expect, mul_expect, ← Fintype.expect_const (ι := G) (2*M^2),
      ← expect_add_distrib, ← expect_add_distrib]
    exact expect_le_expect fun y _ =>
      localCmp _ _ _ _ _ _ hd (hg i y) (hp i y) (hw i y)
  have hl := expect_le_expect (s := (univ : Finset I)) (fun i _ => hb i)
  simp only [Fintype.expect_const, expect_add_distrib, ← mul_expect] at hl
  linarith
end CH

namespace CH
open Finset SG AB Polynomial
open scoped Classical BigOperators

def Direction (C L n r : ℕ) (u : P) : Prop :=
  (u = 0 ∨ u.natDegree < n+r-1) ∧ (∀ i : ℕ, i % 3 = 2 → u.coeff i = 0) ∧
    QstarOf C ∣ u ∧ (u = 0 ∨ u.natDegree+L ≤ n+r-1)

def Common (n r : ℕ) (π : Vec r) (ξ : P →ₗ[ZMod 3] ZMod 3) (τ : Vec r) : Prop :=
  ∀ x : Vec ((n-2*r+2)/3),
    ξ (derivative (monicPoly r π * monicPoly r τ ^ 2 * poly _ x ^ 3)) = 0

def Rank (C L n r : ℕ) (ε : ℝ) : Prop :=
  ∀ π : Vec r, π ∈ SG.sq r → ∀ ξ : P →ₗ[ZMod 3] ZMod 3,
    (∃ u : P, Direction C L n r u ∧ ξ u ≠ 0) →
      (((SG.sq r).filter (Common n r π ξ)).card : ℝ) / ((SG.sq r).card:ℝ) ≤ ε

theorem rank :
  ∃ (c A : ℝ) (t : ℕ), 0 < c ∧ 0 < A ∧ 1 ≤ t ∧
    ∀ C : ℕ, 1 ≤ C → ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → 100*r ≤ n →
      10*C ≤ r → ¬3 ∣ n+r → Rank C (t*C) n r (A*(3:ℝ)^(-c*(C:ℝ))) := by
  obtain ⟨c,A,t,hc,hA,ht,he⟩ :=
    Conjectures.TwinPrimes.F3ConicParsevalThreeRankAndLaurent.2.2
  refine ⟨c,A,t,hc,hA,ht,fun C hC => ?_⟩
  obtain ⟨n₀,hn⟩ := he C hC
  refine ⟨n₀,?_⟩
  intro n r h hr hcr h3 π hp ξ hx
  obtain ⟨u,⟨h₁,h₂,h₃,h₄⟩,hu⟩ := hx
  have hn' := hn n r h hr hcr h3 π hp ξ ⟨u,⟨h₁,h₂⟩,h₃,h₄,hu⟩
  exact hn'

abbrev Idx (r : ℕ) := ↥(SG.sq r)
noncomputable def sm (n r : ℕ) (f : Vec n → ℝ) (π : Idx r) :=
  proj (T n r π.val) f

theorem vary {C L n r : ℕ} {X : Type} [Fintype X] [Nonempty X] [Nonempty (Idx r)]
    (f : Vec n → ℝ) (s : Idx r → X → Vec n) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ y, |f y| ≤ 1) (hs : ∀ π x, Direction C L n r (T n r π.val (s π x)))
    (hr : Rank C L n r ε) :
    (𝔼 π : Idx r, 𝔼 y : Vec n, 𝔼 x : X, (sm n r f π (y + s π x) - sm n r f π y)^2)
      ≤ 4 * ε := by
  apply variation f _ _ _ hε hf (fun π χ h => ((proj_prop _ f).2 χ h).1)
  intro χ
  let E (τ : Idx r) := hat (sm n r f τ) χ ≠ 0 ∧ ∃ x, χ (s τ x) ≠ 1
  by_cases h : ∃ π, E π
  · obtain ⟨π,hπ,x,hx⟩ := h
    obtain ⟨ξ,hξ⟩ := factor (T n r π.val) χ (((proj_prop _ f).2 χ hπ).2)
    have hv := hr π.val π.property ξ ⟨_,hs π x,fun e => hx ((hξ _).mp e)⟩
    have hk (τ : Idx r) (he : E τ) : Common n r π.val ξ τ.val := by
      intro a
      obtain ⟨v,hv,h0⟩ := exists_ker_vec n r τ.val τ.property a
      rw [mul_assoc, ← hv]
      exact (hξ v).mpr (((proj_prop (T n r τ.val) f).2 χ he.1).2 v h0)
    calc
      _ ≤ 𝔼 τ : Idx r, if Common n r π.val ξ τ.val then (1:ℝ) else 0 := by
        apply expect_le_expect
        intro τ _
        split
        · next he => rw [ite_eq_left (hk τ he)]
        · split <;> norm_num
      _ ≤ ε := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.sum_coe_sort (SG.sq r) (fun τ => if Common n r π.val ξ τ then (1:ℝ) else 0)]
        simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hv
  refine expect_le univ_nonempty fun π _ => ?_
  split
  · next e => exact (h ⟨π,e⟩).elim
  exact hε
end CH

namespace CH
open Filter Topology AB

theorem bound_limit (a : ℕ → ℝ) (c A : ℝ) (hc : 0 < c) (_hA : 0 < A)
    (hb : ∀ C : ℕ, 1 ≤ C → ∃ (b B d D : ℝ) (n₀ : ℕ), 0 < b ∧ 0 < B ∧ 0 < d ∧ 0 < D ∧
      ∀ n : ℕ, n₀ ≤ n →
        β/(10*(D₀ C:ℝ)) * (a n)^2 ≤ 2*(B * (3:ℝ)^(-b*(n:ℝ)))^2 +
          2*(4*(A * (3:ℝ)^(-c*(C:ℝ)))) + D * (3:ℝ)^(-d*(n:ℝ))) :
    Tendsto a atTop (𝓝 0) := by
  have decay (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n : ℕ => (3:ℝ)^(-s*(n:ℝ))) atTop (𝓝 0) := by
    have hl : (3:ℝ)^(-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
    simpa only [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
      using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hl
  have hl : (3:ℝ)^(-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hc)
  have lin : Tendsto (fun C : ℕ => (C:ℝ) * (3:ℝ)^(-c*(C:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), pow_one]
      using tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hl
  have small := (lin.add (decay c hc)).const_mul (10 * 10^30 * (2*4*A))
  rw [add_zero, mul_zero] at small
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < β := by norm_num [β]
  obtain ⟨C,hC,hsmall⟩ := ((eventually_ge_atTop 1).and
    (small.eventually_lt_const (show 0 < β*ε^2 by positivity))).exists
  obtain ⟨b,B,d,D,n₀,hb',_,hd,_,hn⟩ := hb C hC
  have hdC : 0 < 10 * (D₀ C:ℝ) := by unfold D₀; positivity
  have htail : 2*(4*(A * (3:ℝ)^(-c*(C:ℝ)))) < β/(10*(D₀ C:ℝ)) * ε^2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hdC]
    refine lt_of_eq_of_lt ?_ hsmall
    unfold D₀
    push_cast
    ring
  have hend := ((((decay b hb').const_mul B).pow 2).const_mul 2).add
    (tendsto_const_nhds (x := 2*(4*(A * (3:ℝ)^(-c*(C:ℝ)))))) |>.add
      ((decay d hd).const_mul D)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero] at hend
  filter_upwards [eventually_ge_atTop n₀, hend.eventually_lt_const htail] with n hne hlt
  have hs := lt_of_mul_lt_mul_left ((hn n hne).trans_lt hlt) (div_pos hp hdC).le
  simpa only [Real.dist_eq, sub_zero, abs_of_pos he] using sq_lt_sq.mp hs
end CH

namespace CH
open Finset SG AB Polynomial
open scoped Classical BigOperators

noncomputable def corrFn (μ : P → ℤ) (h : P) (n : ℕ) (y : Vec n) : ℝ :=
  (μ (monicPoly n y) : ℝ) * (μ (monicPoly n y + h) : ℝ)

theorem corr_le (μ : P → ℤ) (hμ : ConicGoodFibre.IsMu μ) (h : P) (n : ℕ) (y : Vec n) :
    |corrFn μ h n y| ≤ 1 := by
  rw [corrFn, abs_mul, ConicGoodFibre.mu_eq μ hμ, ConicGoodFibre.mu_eq μ hμ]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ConicGoodFibre.mu_abs _)).trans (ConicGoodFibre.mu_abs _)

theorem proj_normalized (n r : ℕ) (hr : 2*r < n) (π : Vec r) (hπ : π ∈ SG.sq r)
    (f : Vec n → ℝ) (y : Vec n) :
    proj (T n r π) f y = ((3:ℝ)^((n-2*r+2)/3))⁻¹ *
      ∑ z ∈ @Finset.filter (Vec n) (fun z => origin n r π z = origin n r π y)
        (Classical.decPred _) Finset.univ, f z := by
  let S := @Finset.filter (Vec n) (fun z => origin n r π z = origin n r π y)
    (Classical.decPred _) Finset.univ
  have hf : @Finset.filter (Vec n) (fun z => T n r π z = T n r π y) (Classical.decPred _) univ = S := by
    ext z
    have h (v : Vec n) : origin n r π v = origin n r π 0 + T n r π v := by
      simpa only [zero_add] using affine n r π 0 v
    simp only [S, mem_filter, mem_univ, true_and]
    rw [h z,h y, add_right_inj]
  have hu : Adm (n+r) (origin n r π y) := ConicFiber.good_out (crtMonic r π) (crtDeg r π) y
  obtain ⟨_,_,_,_,he⟩ := ConicGoodFibre.vectorize (monicPoly r π) (origin n r π y) n r
    (crtMonic r π) (crtDeg r π) (mem_filter.mp hπ).2 hr hu (fun _ => 1)
  change ((3:ℝ)^((n-2*r+2)/3))⁻¹ * (∑ _ ∈ S, (1:ℝ)) =
    (𝔼 _ : Vec ((n-2*r+2)/3), (1:ℝ)) at he
  rw [Fintype.expect_const, sum_const, nsmul_eq_mul, mul_one] at he
  have hc : (S.card:ℝ) = (3:ℝ)^((n-2*r+2)/3) := by
    have hv := congrArg (fun a : ℝ => (3:ℝ)^((n-2*r+2)/3) * a) he
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at hv
  rw [proj_avg, hf, Finset.expect_eq_sum_div_card, hc, div_eq_mul_inv, mul_comm]

theorem bw (μ : P → ℤ) (hμ : ConicGoodFibre.IsMu μ) (C : ℕ) (h : P)
    (hC : 1 ≤ C) (hh : h ≠ 0) :
    ∃ (c A : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < A ∧ ∀ n r : ℕ,
      n₀ ≤ n → Axis C n r → ¬3 ∣ n+r → 2*r < n →
      ∀ π : Vec r, π ∈ SG.sq r → shift r h π ≠ 0 → ∀ y : Vec n,
      (let u := origin n r π y
       PairOk n (n+r-1) (H₀ C n) (a₀ C n r) (b₀ C n r) u (u + shift r h π)) →
      |proj (T n r π) (corrFn μ h n) y| ≤ A * (3:ℝ)^(-c*(n:ℝ)) := by
  obtain ⟨c,A,n₀,hc,ha,hbw⟩ :=
    Conjectures.TwinPrimes.F3ConicGoodFibreBombieriWeil μ hμ C h hC hh
  refine ⟨c,A,n₀,hc,ha,?_⟩
  intro n r hn hr h3 he π hπ hd y hy
  have hu : Adm (n+r) (origin n r π y) := ConicFiber.good_out (crtMonic r π) (crtDeg r π) y
  rw [proj_normalized n r he π hπ]
  exact hbw n r hn hr h3 (monicPoly r π) (origin n r π y) (crtMonic r π)
    (crtDeg r π) (mem_filter.mp hπ).2 hd hu hy.1 hy.2.1 hy.2.2.1 hy.2.2.2

end CH

namespace CH
open Finset SG AB Polynomial Filter Topology
open scoped Classical BigOperators

theorem index (C : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ r : ℕ, Axis C n r ∧ ¬3 ∣ n+r ∧ 100*r ≤ n ∧ 10*C ≤ r ∧ 2*r < n ∧
      (SG.sq r).Nonempty := by
  let D := 10^32*(C+1)
  have hD : 200 ≤ D := by unfold D; omega
  refine ⟨(10*C+4)*D,?_⟩
  intro n hn
  let a := n/D
  have ha : 10*C+4 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr hn
  have hu : a*200 ≤ n :=
    (Nat.mul_le_mul_left a hD).trans (Nat.div_mul_le_self n D)
  obtain ⟨r,hr,h3⟩ : ∃ r, (r = a ∨ r = a+1) ∧ ¬3 ∣ n+r := by
    by_cases h : 3 ∣ n+a
    · exact ⟨a+1, Or.inr rfl, by omega⟩
    exact ⟨a, Or.inl rfl,h⟩
  refine ⟨r,hr,h3,by omega,by omega,by omega,?_⟩
  have hp := SG.sq_lb r (by omega)
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at hp
  exact (not_lt.mpr hp) (by positivity)

lemma mass_le (C : ℕ) : β / (10*(D₀ C:ℝ)) ≤ 1 := by
  rw [div_le_iff₀ (by unfold D₀; positivity)]
  have he : (1:ℝ) ≤ D₀ C := by exact_mod_cast (by unfold D₀; omega : 1 ≤ D₀ C)
  unfold β
  linarith

lemma density_avg {I : Type} [Fintype I] (p : I → Prop) :
    density p = 𝔼 x, if p x then (1:ℝ) else 0 := by
  rw [density,Fintype.expect_eq_sum_div_card,card_filter]
  simp

set_option maxHeartbeats 1600000 in
theorem chowla (μ : P → ℤ) (hm : ConicGoodFibre.IsMu μ) (h : P) (hh : h ≠ 0) :
    Tendsto (fun n => 𝔼 y, corrFn μ h n y) atTop (𝓝 0) := by
  obtain ⟨c,A,t,hc,hA,_,hR⟩ := rank
  apply bound_limit _ c A hc hA
  intro C hC
  obtain ⟨K,n₁,hk⟩ := lifts C (t*C)
  obtain ⟨n₂,hI⟩ := index C
  obtain ⟨n₃,hr⟩ := hR C hC
  obtain ⟨b,B,n₄,hb,hB,hbw⟩ := bw μ hm C h hC hh
  obtain ⟨d,D,n₅,hd,hD,hper⟩ := perBox C K h hC hh
  refine ⟨b,B,d,D,n₁+n₂+n₃+n₄+n₅,hb,hB,hd,hD,?_⟩
  intro n hn
  obtain ⟨r,hax,h3,hrn,hcr,he,hsq⟩ := hI n (by omega)
  have : Nonempty (Idx r) := hsq.to_subtype
  obtain ⟨k,hbox,hs⟩ := hk n r (by omega) he h3
  choose s hs using fun π : Idx r => hs π.val π.property
  let f := corrFn μ h n
  let g := sm n r f
  let p (π : Idx r) (y : Vec n) := IsGood C n r k k h (origin n r π.val y) π.val
  let fail (π : Vec r) (W : P) := shift r h π = 0 ∨
    density (IsGood C n r k k h W π) < β/(10*(D₀ C:ℝ))
  have hf : ∀ y, |f y| ≤ 1 := corr_le μ hm h n
  have hv := vary f s _ (by positivity : 0 ≤ A * (3:ℝ)^(-c*(C:ℝ))) hf
    (fun π x => (hs π x).2) (hr n r (by omega) hrn hcr h3)
  have ht := transfer he hsq fail _ (fun W hw =>
    hper n r (by omega) hax h3 k k W (hbox W hw))
  refine CH.compare g (fun π y x => g π (y + s π x)) p
    (fun π y => fail π.val (origin n r π.val y)) _ _ _ _ _ (mass_le C)
    (by unfold β D₀; positivity) ?_ (fun π => (proj_prop (T n r π.val) f).1) ?_ ?_ ht hv
  · intro π y
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => hf _)
  · intro π y hne
    rw [← density_avg]
    exact le_of_not_gt (fun hlt => hne (Or.inr hlt))
  intro π y hne x hx
  apply hbw n r (by omega) hax h3 he π.val π.property (fun heq => hne (Or.inl heq))
  have heq : origin n r π.val (y+s π x) =
      U k k (QstarOf C) (origin n r π.val y) x := by
    rw [affine,(hs π x).1,U,zero_add]
    rfl
  rw [heq]
  exact hx

end CH

namespace CH
open Finset
open scoped Classical BigOperators

variable {G : Type} [Fintype G]

noncomputable def prob (R : G → G → Prop) (S : G → Prop) (y : G) : ℝ :=
  ((univ.filter (fun z => R y z ∧ S z)).card : ℝ) / ((univ.filter (fun z => R y z)).card : ℝ)

noncomputable def goodWt (a p : ℝ) (s : Prop) : ℝ :=
  @ite ℝ (a ≤ p ∧ s) (Classical.propDecidable _) p⁻¹ 0
lemma wt_eq (a p : ℝ) (s : Prop) :
    goodWt a p s = if a ≤ p ∧ s then p⁻¹ else 0 := by
  unfold goodWt
  split <;> simp_all
noncomputable def miss (a p : ℝ) : ℝ := if p < a then 1 else 0

omit [Fintype G] in
lemma eq_row {R : G → G → Prop} (hr : Equivalence R) {y z : G} (h : R y z) :
    R y = R z := by
  funext t
  exact propext ⟨hr.trans (hr.symm h), hr.trans h⟩

lemma ray_avg {K : Type} [Field K] [CharZero K] (R : G → G → Prop)
    (hr : Equivalence R) (f : G → K) :
    (𝔼 y : G, 𝔼 z ∈ univ.filter (R y), f z) = 𝔼 y, f y := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  congr 1
  simp_rw [expect_eq_sum_div_card, sum_div, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  have hz : (univ.filter (R z)).Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hr.refl z⟩⟩
  refine Eq.trans ?_ (expect_const hz (f z))
  rw [expect_eq_sum_div_card, sum_div, sum_filter]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases h : R y z
  · rw [ite_eq_left h, ite_eq_left (hr.symm h), eq_row hr h]
  · rw [ite_eq_right h, ite_eq_right (mt hr.symm h)]

theorem weights [Nonempty G] (R : G → G → Prop) (hr : Equivalence R) (S : G → Prop)
    (a : ℝ) (ha : 0 < a) :
    let g := fun y => goodWt a (prob R S y) (S y)
    let f := fun y => g y - (1-miss a (prob R S y))
    (𝔼 y, g y) ≤ 1 ∧ (𝔼 y, (f y)^2) ≤ a⁻¹ ∧
      ∀ b : G → ℂ, (∀ y z, R y z → b y = b z) → (𝔼 y, (f y : ℂ) * b y) = 0 := by
  intro g f
  let m := fun y => 1 - miss a (prob R S y)
  have hm (y : G) : m y ≤ 1 := by unfold m miss; split <;> norm_num
  have hp {y z : G} (h : R y z) : prob R S z = prob R S y := by
    unfold prob
    rw [eq_row hr h]
  have hne (y : G) : (univ.filter (R y)).Nonempty :=
    ⟨y,mem_filter.mpr ⟨mem_univ _,hr.refl y⟩⟩
  have hg (y : G) : (𝔼 z ∈ univ.filter (R y), g z) = m y := by
    refine Eq.trans (expect_congr rfl (g := fun z => goodWt a (prob R S y) (S z))
      (fun z hz => by unfold g; rw [hp (mem_filter.mp hz).2])) ?_
    by_cases h : a ≤ prob R S y
    · have hpos := ha.trans_le h
      have hmean : (𝔼 z ∈ univ.filter (R y), if S z then (1:ℝ) else 0) = prob R S y := by
        rw [expect_eq_sum_div_card, sum_boole, filter_filter]
        rfl
      rw [show m y = 1 by simp [m,miss,not_lt.mpr h]]
      refine Eq.trans ?_ (mul_inv_cancel₀ hpos.ne')
      rw [← hmean, expect_mul]
      simp [wt_eq, h, hmean, ite_mul]
    · simp [m,miss,wt_eq,h,not_le.mp h]
  have hf (y : G) : (𝔼 z ∈ univ.filter (R y), f z) = 0 := by
    refine Eq.trans (expect_congr rfl (g := fun z => g z - m y)
      (fun z hz => by unfold f m; rw [hp (mem_filter.mp hz).2])) ?_
    rw [expect_sub_distrib, hg, expect_const (hne y), sub_self]
  refine ⟨?_,?_,?_⟩
  · rw [← ray_avg R hr g]
    exact expect_le univ_nonempty fun y _ => (hg y).le.trans (hm y)
  · rw [← ray_avg R hr (fun y => (f y)^2)]
    refine expect_le univ_nonempty (fun y _ => ?_)
    calc
      _ ≤ (𝔼 z ∈ univ.filter (R y), (a⁻¹ * g z - (2 * m y) * f z)) := by
        refine expect_le_expect (fun z hz => ?_)
        have hsq : (g z)^2 ≤ a⁻¹ * g z := by
          unfold g goodWt
          split
          · next h =>
              have hpos := ha.trans_le h.1
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hpos ha).mpr h.1) (by positivity)
          · simp
        have he : f z = g z - m y := by unfold f m; rw [hp (mem_filter.mp hz).2]
        rw [he]
        nlinarith [sq_nonneg (m y)]
      _ = a⁻¹ * m y := by rw [expect_sub_distrib, ← mul_expect, ← mul_expect, hg, hf, mul_zero, sub_zero]
      _ ≤ a⁻¹ := mul_le_of_le_one_right (by positivity) (hm y)
  · intro b hb
    rw [← ray_avg R hr (fun y => (f y : ℂ) * b y)]
    refine expect_eq_zero (fun y _ => ?_)
    refine Eq.trans (expect_congr rfl (g := fun z => (f z : ℂ) * b y)
      (fun z hz => by rw [hb y z (mem_filter.mp hz).2])) ?_
    rw [← expect_mul, ← Complex.ofReal_expect, hf, Complex.ofReal_zero, zero_mul]

end CH

namespace CH
open Finset
open scoped BigOperators Classical

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]

theorem schur (f : I → G → ℝ) (ε d : ℝ) (he : 0 ≤ ε)
    (h : ∀ χ : AddChar G ℂ, (𝔼 i, if hat (f i) χ ≠ 0 then (1:ℝ) else 0) ≤ ε)
    (hf : ∀ i, (𝔼 y, (f i y)^2) ≤ d) :
    (𝔼 y, (𝔼 i, f i y)^2) ≤ ε*d := by
  have hm (χ : AddChar G ℂ) :
      hat (fun y => 𝔼 i, f i y) χ = 𝔼 i, hat (f i) χ := by
    simp only [hat, Complex.ofReal_expect, expect_mul]
    rw [expect_comm]
  rw [← parsevalHat (fun y => 𝔼 i, f i y)]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ε * (𝔼 i, ‖hat (f i) χ‖^2) := by
      refine sum_le_sum fun χ _ => ?_
      rw [hm]
      let a (i : I) : ℝ := if hat (f i) χ ≠ 0 then 1 else 0
      have ha (i : I) : a i ^ 2 = a i := by unfold a; split <;> norm_num
      have hm' (i : I) : a i * ‖hat (f i) χ‖ = ‖hat (f i) χ‖ := by
        unfold a
        by_cases hi : hat (f i) χ = 0 <;> simp [hi]
      have hcs := expect_mul_sq_le_sq_mul_sq univ a (fun i => ‖hat (f i) χ‖)
      simp only [ha, hm'] at hcs
      refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
      exact hcs.trans (mul_le_mul_of_nonneg_right (h χ) (expect_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, ← expect_sum_comm]
      refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => ?_) he
      rw [parsevalHat]
      exact hf i

omit [AddCommGroup G] in
theorem mix (g f b : I → G → ℝ) (d q : ℝ)
    (hb : ∀ i y, b i y = 0 ∨ b i y = 1)
    (hg : ∀ i y, f i y = g i y - (1 - b i y))
    (hd : (𝔼 y, (𝔼 i, f i y)^2) ≤ d)
    (hq : (𝔼 i, 𝔼 y, b i y) ≤ q) :
    (𝔼 y, (1 - (𝔼 i, g i y))^2) ≤ 2*(d + q) := by
  rw [expect_comm] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hd hq) (by norm_num : (0:ℝ) ≤ 2))
  rw [← expect_add_distrib, mul_expect]
  refine expect_le_expect fun y _ => ?_
  have h₀ : 0 ≤ 𝔼 i, b i y := expect_nonneg fun i _ => by rcases hb i y with h|h <;> simp [h]
  have h₁ : (𝔼 i, b i y) ≤ 1 := expect_le univ_nonempty fun i _ => by
    rcases hb i y with h|h <;> simp [h]
  have hf : (𝔼 i, f i y) = (𝔼 i, g i y) - (1 - 𝔼 i, b i y) := by
    simp only [hg, expect_sub_distrib, Fintype.expect_const]
  have he : 1 - (𝔼 i, g i y) = (𝔼 i, b i y) - (𝔼 i, f i y) := by rw [hf]; ring
  rw [he]
  nlinarith [sq_nonneg ((𝔼 i, b i y) + (𝔼 i, f i y)), mul_le_of_le_one_right h₀ h₁]

end CH

namespace CH
open SG Polynomial AB Finset
open scoped Classical BigOperators

noncomputable def aset (N : ℕ) := @Finset.filter (Vec N)
  (fun c => ∀ i : Fin N, i.val % 3 = 2 → c i = 0) (Classical.decPred _) Finset.univ

noncomputable def toA (n r : ℕ) (c : Vec (n+r-1)) : P := derivative (X^(n+r)) + poly (n+r-1) c

theorem aset_iff (n r : ℕ) (w : P) :
    Adm (n+r) w ↔ ∃ c ∈ aset (n+r-1), toA n r c = w := by
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨c,e⟩ := ConicFiber.repr_low (n := n+r-1) (f := w - derivative (X^(n+r))) h
    refine ⟨c,(@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i hi
      rw [← ConicFiber.coef _ c i,← e]
      exact hc _ hi
    change derivative (X^(n+r)) + ConicFiber.pol _ c = w
    rw [← e,add_sub_cancel]
  rintro ⟨c,hc,rfl⟩
  simp only [Adm,toA,add_sub_cancel_left]
  refine ⟨crtSmall _ _,?_⟩
  intro i hi
  by_cases h : i < n+r-1
  · exact (ConicFiber.coef _ c ⟨i,h⟩).trans (((@mem_filter _ _ (Classical.decPred _) _ _).mp hc).2 _ hi)
  exact ConicFiber.low_iff.mp (ConicFiber.low_pol _ c) i (not_lt.mp h)

theorem cnt {n r : ℕ} (hn : 2*r < n) (π : Vec r) (hπ : π ∈ SG.sq r) (S : P → Prop) :
    ((univ.filter (fun y : Vec n => S (origin n r π y))).card:ℝ) =
      ((@Finset.filter (Vec (n+r-1)) (fun c => S (toA n r c)) (Classical.decPred _)
        (aset (n+r-1))).card:ℝ) * (3:ℝ)^((n-2*r+2)/3) := by
  let A := @Finset.filter (Vec (n+r-1)) (fun c => S (toA n r c)) (Classical.decPred _)
    (aset (n+r-1))
  let B := A.image (toA n r)
  have hB (w : P) : w ∈ B ↔ Adm (n+r) w ∧ S w := by
    rw [aset_iff]
    constructor
    · intro hw
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
      exact ⟨⟨c,(mem_filter.mp hc).1,rfl⟩,(mem_filter.mp hc).2⟩
    rintro ⟨⟨c,hc,rfl⟩,h⟩
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,h⟩,rfl⟩
  have hA : B.card = A.card := card_image_of_injective _ (fun _ _ e =>
    shpoly_inj _ (add_left_cancel e))
  have e : univ.filter (fun y : Vec n => S (origin n r π y)) =
      univ.filter (fun y : Vec n => origin n r π y ∈ B) := by
    apply filter_congr
    intro y _
    have hy : Adm (n+r) (origin n r π y) :=
      ConicFiber.good_out (crtMonic r π) (crtDeg r π) y
    rw [hB,and_iff_right hy]
  rw [e,← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ B, (3:ℝ)^((n-2*r+2)/3) := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨_,_,_,_,he⟩ := ConicGoodFibre.vectorize (monicPoly r π) w n r
        (crtMonic r π) (crtDeg r π) (mem_filter.mp hπ).2 hn ((hB w).mp hw).1 (fun _ => 1)
      let s := @Finset.filter (Vec n) (fun z => origin n r π z = w)
        (Classical.decPred _) univ
      change ((3:ℝ)^((n-2*r+2)/3))⁻¹ * (∑ _ ∈ s, (1:ℝ)) =
        (𝔼 _ : Vec ((n-2*r+2)/3), (1:ℝ)) at he
      rw [Fintype.expect_const, sum_const, nsmul_eq_mul, mul_one] at he
      have hv := congrArg (fun a : ℝ => (3:ℝ)^((n-2*r+2)/3) * a) he
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at hv
      have ef : univ.filter (fun z => origin n r π z = w) = s :=
        by ext; simp only [s,mem_filter]
      rw [ef]
      exact hv
    _ = _ := by rw [sum_const, nsmul_eq_mul, hA]

theorem ratio {n r : ℕ} (hn : 2*r < n) (π : Vec r) (hπ : π ∈ SG.sq r) (S R : P → Prop) :
    ((univ.filter (fun y : Vec n => S (origin n r π y))).card:ℝ) /
    ((univ.filter (fun y : Vec n => R (origin n r π y))).card:ℝ) =
    ((@Finset.filter (Vec (n+r-1)) (fun c => S (toA n r c)) (Classical.decPred _) (aset (n+r-1))).card:ℝ) /
    ((@Finset.filter (Vec (n+r-1)) (fun c => R (toA n r c)) (Classical.decPred _) (aset (n+r-1))).card:ℝ) := by
  rw [cnt hn π hπ S,cnt hn π hπ R,mul_div_mul_right _ _ (by positivity)]

theorem dist {n r : ℕ} (hn : 2*r < n) (π : Vec r) (hπ : π ∈ SG.sq r) (S : P → Prop) :
    ((univ.filter (fun y : Vec n => S (origin n r π y))).card:ℝ) / (3:ℝ)^n =
    ((@Finset.filter (Vec (n+r-1)) (fun c => S (toA n r c)) (Classical.decPred _) (aset (n+r-1))).card:ℝ) /
    ((aset (n+r-1)).card:ℝ) := by
  simpa only [filter_true,card_univ,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat] using ratio hn π hπ S (fun _ => True)

end CH

namespace CH
open Finset Polynomial SG AB
open scoped BigOperators Classical

def ray (N L : ℕ) (Q u v : P) : Prop :=
  Q ∣ (u-v) ∧ (u-v = 0 ∨ (u-v).natDegree + L ≤ N)

theorem rayEq {G : Type} (N L : ℕ) (Q : P) (a : G → P) :
    Equivalence (fun y z => ray N L Q (a y) (a z)) := by
  constructor
  · intro x
    simp [ray]
  · intro x y h
    unfold ray at *
    rw [← neg_sub, natDegree_neg, neg_eq_zero, dvd_neg]
    exact h
  · intro x y z h k
    unfold ray at *
    rw [← sub_add_sub_cancel (a x) (a y) (a z)]
    refine ⟨dvd_add h.1 k.1,?_⟩
    rcases h.2 with hx|hx
    · rw [hx,zero_add]
      exact k.2
    rcases k.2 with hy|hy
    · rw [hy,add_zero]
      exact Or.inr hx
    right
    have he := natDegree_add_le (a x - a y) (a y - a z)
    omega

def rnk (n r L : ℕ) (Q : P) (ε : ℝ) : Prop :=
  ∀ π : Vec r, π ∈ SG.sq r → ∀ ξ : P →ₗ[ZMod 3] ZMod 3,
    (∃ u : P, ((u = 0 ∨ u.natDegree < n+r-1) ∧ (∀ i : ℕ, i % 3 = 2 → u.coeff i = 0)) ∧
     Q ∣ u ∧ (u = 0 ∨ u.natDegree+L ≤ n+r-1) ∧ ξ u ≠ 0) →
      (((SG.sq r).filter (Common n r π ξ)).card : ℝ) / ((SG.sq r).card:ℝ) ≤ ε

theorem support {n r L : ℕ} {Q : P} {ε : ℝ} (hε : 0 ≤ ε) (hr : rnk n r L Q ε)
    (f : Idx r → Vec n → ℝ)
    (hinv : ∀ π y z, origin n r π.val y = origin n r π.val z → f π y = f π z)
    (hmean : ∀ π (b : Vec n → ℂ),
      (∀ y z, ray (n+r-1) L Q (origin n r π.val y) (origin n r π.val z) → b y = b z) →
        (𝔼 y, (f π y : ℂ) * b y) = 0)
    (χ : AddChar (Vec n) ℂ) :
    (𝔼 π : Idx r, if hat (f π) χ ≠ 0 then (1:ℝ) else 0) ≤ ε := by
  have hf (π : Idx r) (hp : hat (f π) χ ≠ 0) (z : Vec n) (hz : T n r π.val z = 0) :
      χ z = 1 := by
    have h : (fun y => f π (y+z)) = f π := by
      funext y
      apply hinv
      rw [affine,hz,add_zero]
    apply mul_right_cancel₀ hp
    rw [← hat_shift, h, one_mul]
  by_cases h : ∃ π, hat (f π) χ ≠ 0
  · obtain ⟨π,hπ⟩ := h
    obtain ⟨ξ,hξ⟩ := factor _ χ (hf π hπ)
    have hD := hr π.val π.property ξ
    have hv : (((SG.sq r).filter (Common n r π.val ξ)).card:ℝ) / ((SG.sq r).card:ℝ) ≤ ε := by
      apply hD
      by_contra hnone
      apply hπ
      apply hmean
      intro y z hh
      have lo : ∀ a, ConicFiber.Low (n+r-1)
          (origin n r π.val a - derivative (X^(n+r))) := fun a => (origin_adm _ _ π.val a).1
      have eq : origin n r π.val y - origin n r π.val z = T n r π.val (y-z) := by
        have h' := affine n r π.val z (y-z)
        rw [add_sub_cancel] at h'
        rw [h', add_sub_cancel_left]
      have ht := ConicFiber.low_sub (lo y) (lo z)
      rw [sub_sub_sub_cancel_right] at ht
      have hi (i : ℕ) (hi : i % 3 = 2) :
          (origin n r π.val y - origin n r π.val z).coeff i = 0 := by
        rw [← sub_sub_sub_cancel_right _ _ (derivative (X^(n+r))),coeff_sub,
          (origin_adm _ _ π.val y).2 i hi, (origin_adm _ _ π.val z).2 i hi, sub_zero]
      have hz : ξ (origin n r π.val y - origin n r π.val z) = 0 :=
        by_contra fun hn => hnone ⟨_,⟨ht,hi⟩,hh.1,hh.2,hn⟩
      have hz0 : χ z ≠ 0 := fun h0 => by simpa [h0] using AddChar.norm_apply χ z
      rw [eq, hξ, AddChar.map_sub_eq_div, div_eq_one_iff_eq hz0] at hz
      rw [hz]
    have hk (τ : Idx r) (he : hat (f τ) χ ≠ 0) : Common n r π.val ξ τ.val := by
      intro a
      obtain ⟨v,hv,h0⟩ := exists_ker_vec n r τ.val τ.property a
      rw [mul_assoc, ← hv]
      exact (hξ v).mpr (hf τ he v h0)
    calc
      _ ≤ 𝔼 τ : Idx r, if Common n r π.val ξ τ.val then (1:ℝ) else 0 := by
        apply expect_le_expect
        intro τ _
        split
        · next he => rw [ite_eq_left (hk τ he)]
        · split <;> norm_num
      _ ≤ ε := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.sum_coe_sort
          (SG.sq r) (fun τ => if Common n r π.val ξ τ then (1:ℝ) else 0)]
        simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hv
  have he (π : Idx r) : hat (f π) χ = 0 := not_ne_iff.mp (not_exists.mp h π)
  simp [he,hε]

end CH

namespace CH
open Finset SG AB
open scoped Classical BigOperators

noncomputable def pRay (n r L : ℕ) (Q : P) (S : Vec r → P → Prop) (π : Vec r) (u : P) : ℝ :=
  ((@Finset.filter (Vec (n+r-1))
    (fun z => ray (n+r-1) L Q u (toA n r z) ∧ S π (toA n r z)) (Classical.decPred _)
    (aset (n+r-1))).card:ℝ) /
  ((@Finset.filter (Vec (n+r-1)) (fun z => ray (n+r-1) L Q u (toA n r z)) (Classical.decPred _)
    (aset (n+r-1))).card:ℝ)

noncomputable def wtRay (n r L : ℕ) (Q : P) (S : Vec r → P → Prop) (a : ℝ) (y : Vec n) : ℝ :=
  (∑ π ∈ SG.sq r, goodWt a (pRay n r L Q S π (origin n r π y)) (S π (origin n r π y))) /
  ((SG.sq r).card:ℝ)

noncomputable def missRay (n r L : ℕ) (Q : P) (S : Vec r → P → Prop) (a : ℝ) (π : Vec r) : ℝ :=
  ((@Finset.filter (Vec (n+r-1))
    (fun z => pRay n r L Q S π (toA n r z) < a) (Classical.decPred _) (aset (n+r-1))).card:ℝ) /
    ((aset (n+r-1)).card:ℝ)

lemma vec_mean (n : ℕ) (f : Vec n → ℝ) :
    (𝔼 y, f y) = (∑ y, f y) / (3:ℝ)^n := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Vec,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

lemma idx_mean (r : ℕ) (f : Vec r → ℝ) :
    (𝔼 π : Idx r, f π.val) = (∑ π ∈ SG.sq r, f π) / ((SG.sq r).card:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.sum_coe_sort _ f]

set_option maxHeartbeats 1100000 in
theorem assembly (n r L : ℕ) (Q : P) (a ε : ℝ)
    (hn : 2*r < n) (ha : 0 < a) (he : 0 ≤ ε) (hs : 1 ≤ (SG.sq r).card)
    (hr : rnk n r L Q ε) (S : Vec r → P → Prop) :
    ((∑ y, wtRay n r L Q S a y) / (3:ℝ)^n ≤ 1) ∧
    ((∑ y, (1-wtRay n r L Q S a y)^2) / (3:ℝ)^n ≤
      2*((ε + ((SG.sq r).card:ℝ)⁻¹)/a + (∑ π ∈ SG.sq r, missRay n r L Q S a π) /
      ((SG.sq r).card:ℝ))) := by
  have : Nonempty (Idx r) := (card_pos.mp hs).to_subtype
  let u (π : Idx r) := origin n r π.val
  let p := pRay n r L Q S
  let g (π : Idx r) (y : Vec n) := goodWt a (p π.val (u π y)) (S π.val (u π y))
  let b (π : Idx r) (y : Vec n) := miss a (p π.val (u π y))
  let f (π : Idx r) (y : Vec n) := g π y - (1 - b π y)
  have hw (π : Idx r) :
      (𝔼 y, g π y) ≤ 1 ∧ (𝔼 y, (f π y)^2) ≤ a⁻¹ ∧
        ∀ l : Vec n → ℂ, (∀ y z, ray (n+r-1) L Q (u π y) (u π z) → l y = l z) →
          (𝔼 y, (f π y : ℂ) * l y) = 0 := by
    let R (y z : Vec n) := ray (n+r-1) L Q (u π y) (u π z)
    let S' (y : Vec n) := S π.val (u π y)
    have hp (y : Vec n) : prob R S' y = p π.val (u π y) := by
      refine Eq.trans ?_ (ratio hn π.val π.property (fun v => ray (n+r-1) L Q (u π y) v ∧ S π.val v)
        (ray (n+r-1) L Q (u π y)))
      unfold prob
      congr 3
      ext z
      simp only [R, S', u, mem_filter, mem_univ, true_and]
    have ht := weights R (rayEq _ _ _ (u π)) S' a ha
    dsimp only at ht
    simp only [hp] at ht
    exact ht
  have heq (y : Vec n) : wtRay n r L Q S a y = 𝔼 π, g π y :=
    (idx_mean r (fun π => goodWt a (p π (origin n r π y)) (S π (origin n r π y)))).symm
  rw [← vec_mean, ← vec_mean, ← idx_mean]
  simp only [heq]
  constructor
  · rw [expect_comm]
    exact expect_le univ_nonempty fun π _ => (hw π).1
  have hb (π : Idx r) : (𝔼 y, b π y) = missRay n r L Q S a π.val := by
    refine Eq.trans ?_ (CH.dist hn π.val π.property (fun w => p π.val w < a))
    rw [vec_mean, Finset.card_filter]
    simp [b,miss,u]
  refine mix g f b _ _ (fun π y => by unfold b miss; split <;> simp) (fun _ _ => rfl) ?_
    (expect_le_expect fun π _ => le_of_eq (hb π))
  have hinv (π : Idx r) (y z : Vec n) (h : origin n r π.val y = origin n r π.val z) :
      f π y = f π z := by simp only [f,g,b,u,h]
  have ht := schur f ε a⁻¹ he (support he hr f hinv (fun π => (hw π).2.2))
    (fun π => (hw π).2.1)
  rw [div_eq_mul_inv]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

end CH

set_option maxHeartbeats 1300000 in

theorem Conjectures.TwinPrimes.F3ConicL2ReductionAndMainTheorem : ((
  let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly k c;
  (∀ (n r cTop : ℕ) (Qstar : Polynomial (ZMod 3)) (c₀ ε : ℝ),
    2 * r < n → ¬(3 ∣ n + r) → Qstar ≠ 0 → 0 < c₀ → 0 ≤ ε →
    let N : ℕ := n + r - 1;
    let m : ℕ := (n - 2 * r + 2) / 3;
    let isV : Polynomial (ZMod 3) → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let Aset : Finset (Fin N → ZMod 3) :=
      @Finset.filter (Fin N → ZMod 3)
        (fun c => ∀ i : Fin N, (i : ℕ) % 3 = 2 → c i = 0)
        (Classical.decPred _) Finset.univ;
    let toA : (Fin N → ZMod 3) → Polynomial (ZMod 3) := fun c =>
      Polynomial.derivative (Polynomial.X ^ (n + r)) + poly N c;
    let Omega : Finset (Fin r → ZMod 3) :=
      @Finset.filter (Fin r → ZMod 3) (fun c => Squarefree (monicPoly r c))
        (Classical.decPred _) Finset.univ;
    let sameRay : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Prop := fun U₁ U₂ =>
      Qstar ∣ (U₁ - U₂) ∧ (U₁ - U₂ = 0 ∨ (U₁ - U₂).natDegree + cTop ≤ N);
    1 ≤ Omega.card →
    (∀ (πc : Fin r → ZMod 3), πc ∈ Omega →
      ∀ (ξ : Polynomial (ZMod 3) →ₗ[ZMod 3] ZMod 3),
        (∃ U : Polynomial (ZMod 3), isV U ∧ Qstar ∣ U ∧
          (U = 0 ∨ U.natDegree + cTop ≤ N) ∧ ξ U ≠ 0) →
        (((@Finset.filter (Fin r → ZMod 3)
            (fun τc => ∀ x : Fin m → ZMod 3,
              ξ (Polynomial.derivative (monicPoly r πc * monicPoly r τc ^ 2 * poly m x ^ 3)) = 0)
            (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ)) ≤ ε) →
    ∀ (S : (Fin r → ZMod 3) → Polynomial (ZMod 3) → Prop),
      let pπ : (Fin r → ZMod 3) → Polynomial (ZMod 3) → ℝ := fun πc U =>
        ((@Finset.filter (Fin N → ZMod 3) (fun uc => sameRay U (toA uc) ∧ S πc (toA uc))
            (Classical.decPred _) Aset).card : ℝ) /
          ((@Finset.filter (Fin N → ZMod 3) (fun uc => sameRay U (toA uc))
            (Classical.decPred _) Aset).card : ℝ);
      let gπ : (Fin r → ZMod 3) → Polynomial (ZMod 3) → ℝ := fun πc U =>
        @ite ℝ (c₀ ≤ pπ πc U ∧ S πc U) (Classical.propDecidable _) (pπ πc U)⁻¹ 0;
      let W : (Fin n → ZMod 3) → ℝ := fun fc =>
        (∑ πc ∈ Omega, gπ πc (Polynomial.derivative (monicPoly r πc * monicPoly n fc))) /
          (Omega.card : ℝ);
      ((∑ fc : Fin n → ZMod 3, W fc) / ((3 : ℝ) ^ n) ≤ 1) ∧
      ((∑ fc : Fin n → ZMod 3, (1 - W fc) ^ 2) / ((3 : ℝ) ^ n) ≤
        2 * ((ε + (Omega.card : ℝ)⁻¹) / c₀ +
          (∑ πc ∈ Omega,
            ((@Finset.filter (Fin N → ZMod 3) (fun uc => pπ πc (toA uc) < c₀)
                (Classical.decPred _) Aset).card : ℝ) / (Aset.card : ℝ)) / (Omega.card : ℝ)))) ∧
  (∀ (mu : Polynomial (ZMod 3) → ℤ),
    (∀ f : Polynomial (ZMod 3),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0))) →
    ∀ (h : Polynomial (ZMod 3)), h ≠ 0 →
      Filter.Tendsto
        (fun n : ℕ =>
          ((3 : ℝ) ^ n)⁻¹ *
            ∑ c : Fin n → ZMod 3,
              (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ))
        Filter.atTop (nhds 0))
)) := by
  intro _poly _monic
  constructor
  · intro n r L Q a ε hn _hn _hq ha he _N _m _isV _A _toA _Ω _same hs hr S _p _g _W
    exact CH.assembly n r L Q a ε hn ha he hs hr S
  intro μ hm h hh
  refine (CH.chowla μ hm h hh).congr' (Filter.Eventually.of_forall fun n => ?_)
  rw [CH.vec_mean,div_eq_mul_inv,mul_comm]
  rfl
