import Mathlib
import Conjectures.TwinPrimes.FqChar3ConicEulerCancelAndPrimePowerRankV2
import Conjectures.TwinPrimes.FqChar3ConicSelbergBadRow1AndSmoothnessV2
import Conjectures.TwinPrimes.FqChar3ConicParsevalThreeRankAndLaurent
import Conjectures.TwinPrimes.FqChar3ConicGoodFibreBombieriWeil
import Conjectures.TwinPrimes.FqChar3ConicLiouvilleCubeAlignmentV2

section
noncomputable section
namespace CMain
open Polynomial Finset
open scoped Classical

abbrev Vec (K : Type) (d : ℕ) := Fin d → K
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
def pol (d : ℕ) (c : Vec K d) : K[X] := ∑ i : Fin d, C (c i) * X ^ (i:ℕ)
def mon (d : ℕ) (c : Vec K d) : K[X] := X^d + pol d c
def axis (K : Type) [Field K] [Fintype K] (r : ℕ) : Finset (Vec K r) :=
  @Finset.filter (Vec K r) (fun c => Squarefree (mon r c)) (Classical.decPred _) univ
def rep (N : ℕ) (v : K[X]) : ℕ :=
  ∑ d ∈ range (N+1), d * (@Finset.filter (Vec K d)
    (fun c => Irreducible (mon d c) ∧ mon d c ^ 2 ∣ v) (Classical.decPred _) univ).card
def bigDeg (N a : ℕ) (v : K[X]) : ℕ :=
  ∑ d ∈ range (N+1), if a < d then d * (@Finset.filter (Vec K d)
    (fun c => Irreducible (mon d c) ∧ mon d c ∣ v ∧ ¬mon d c ^ 2 ∣ v)
    (Classical.decPred _) univ).card else 0
def okPair (n N : ℕ) (u v : K[X]) : Prop :=
  let H := n / 10^42
  let a := n / 3 - 5*H
  rep N u ≤ H ∧ rep N v ≤ H ∧ (bigDeg N a u:ℝ) + (bigDeg N a v:ℝ) ≤ 2*(a:ℝ) - H ∧
  ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p ∣ u ∧ ¬p^2 ∣ u ∧ (9:ℝ)/100*n ≤ p.natDegree
def width (n r : ℕ) : ℕ := (n+r)/3 - n/10^46
def box (k : ℕ) (S W : K[X]) (x : Vec K k × Vec K k) :=
  W + S^3 * (pol k x.1 ^ 3 - X * pol k x.2 ^ 3)
def sh (r : ℕ) (h : K[X]) (π : Vec K r) := derivative (mon r π * h)
def dens {ι : Type} [Fintype ι] (p : ι → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card ι
def rate (n : ℕ) : ℝ := -(1/10^43 : ℝ) * (n:ℝ)
def posBox (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ n₀ : ℕ,
    ∀ (n r : ℕ) (h S W : K[X]), n₀ ≤ n →
    (r = n / 10^42 ∨ r = n / 10^42+1) →
    h ≠ 0 → 10*h.natDegree ≤ n → S.Monic → 10^48 * S.natDegree ≤ 2*n →
    W ≠ 0 → W.natDegree ≤ n+r-1+3*S.natDegree →
    (∀ i : ℕ, i % 3 = 2 → W.coeff i = 0) →
    3*S.natDegree + 3*width n r ≤ W.natDegree →
    ((((axis K r).filter fun π => sh r h π = 0 ∨
      dens (fun x => let U := box (width n r) S W x; okPair n W.natDegree U (U + sh r h π)) < c).card : ℝ)
      / (axis K r).card) ≤ A * (Fintype.card K : ℝ)^(rate n)
end CMain
end
end

section
-- Adapted from Part AB of the Goldbach-Proofs contributors' Apache-2.0
-- F3ConicL2ReductionAndMainTheorem; see the two-point Chowla assembly at
-- https://github.com/429349613/fq-char3-two-point-chowla/tree/9247f3c8 .
-- We use a moving linear width loss, a variable common modulus, arbitrary
-- finite fields of characteristic three and a uniformly bounded shift degree.
-- In particular no divisibility hypothesis on the modulus by Qstar is needed:
-- the moving Selberg score and the explicit gcd fibers control the two tails.

noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def β : ℝ := 7/10000
abbrev D₀ : ℕ := 10^40
abbrev H₀ (n : ℕ) : ℕ := n / 10^42
abbrev a₀ (n : ℕ) : ℕ := n/3 - 5 * H₀ n
def b₀ (n : ℕ) : ℝ := 2 * (a₀ n : ℝ) - (H₀ n : ℝ)
def J₀ (n : ℕ) := band D₀ n n
def gg (Q W : K[X]) := GCDMonoid.gcd W (Q^3)
def F (Q W u : K[X]) : ℝ :=
  if SX.event (W.natDegree - (gg Q W).natDegree) (u / gg Q W) then 1 else 0
def Bad (n N : ℕ) (v : K[X]) :=
    rep N v ≤ H₀ n ∧ b₀ n < (bigDeg N (a₀ n) v : ℝ)
def Axis (n r : ℕ) := r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1
def fitting (n r k : ℕ) (Q W : K[X]) : Prop :=
    Axis n r ∧ k = width n r ∧ Q.Monic ∧ 10 ^ 48 * Q.natDegree ≤ 2 * n ∧
    W ≠ 0 ∧ W.natDegree ≤ n+r-1+3*Q.natDegree ∧
    (∀ i : ℕ, i % 3 = 2 → W.coeff i = 0) ∧
    3*Q.natDegree+3*k ≤ W.natDegree

omit [Fintype K] [CharP K 3] in
theorem F_ind (Q W u : K[X]) : F Q W u = 0 ∨ F Q W u = 1 := by
  unfold F
  split <;> simp

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma basic {n r k : ℕ} {Q W : K[X]} (hn : 10^45 ≤ n) (hb : fitting n r k Q W) :
    3*n ≤ 4*W.natDegree ∧ 10*W.natDegree ≤ 11*n ∧ 3*n ≤ 10*k ∧
      5*(n+r-1+3*Q.natDegree) ≤ 18*k := by
  obtain ⟨hr, hk, _, hs, _, hd, _, hm⟩ := hb
  unfold Axis at hr
  unfold width at hk
  omega

lemma band_deg {n d : ℕ} (hd : d ∈ J₀ n) :
    3*n ≤ 10*d ∧ 3*d ≤ n := by
  obtain ⟨hl, hu⟩ := (mem_filter.mp hd).2
  norm_num [D₀] at hl hu
  have hn : (0:ℝ) ≤ n := by positivity
  constructor
  · exact_mod_cast (show 3*(n:ℝ) ≤ 10*d by linarith)
  · exact_mod_cast (show 3*(d:ℝ) ≤ n by linarith)

lemma band_eq {n N : ℕ} (hn : 3*n ≤ 4*N) : band D₀ n N = J₀ n := by
  ext d
  constructor
  · intro hd
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hd
    have hd' : d ≤ n := by
      norm_num [D₀] at hl hu
      exact_mod_cast (show (d:ℝ) ≤ (n:ℝ) by linarith [show (0:ℝ) ≤ n by positivity])
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hu⟩
  · intro hd
    have h := (band_deg hd).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hd).2⟩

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

lemma band_mass {n : ℕ} (hn : 10^45 ≤ n) :
    1 / (D₀:ℝ) ≤ mass (K := K) (J₀ n) := by
  let D := D₀
  let J := J₀ n
  have hn' : 0 < n := by omega
  have h₃ : 3 ≤ (1/(D:ℝ))*n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (show 3 * D ≤ n by unfold D D₀; omega)
  have hc : (1/(D:ℝ))*n ≤ (J.card:ℝ)+1 := card_band D n n (by unfold D D₀; norm_num) le_rfl
  change 1 / (D:ℝ) ≤ mass (K := K) J
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
  calc
    _ ≤ (J.card:ℝ) * 3 := by linarith only [h₃,hc]
    _ = ∑ _d ∈ J, (3:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*(n:ℝ) * mass (K := K) J := by
      rw [mass,mul_sum]
      refine sum_le_sum fun d h => ?_
      obtain ⟨hl,hn3⟩ := band_deg h
      have ht : 1 ≤ 2*(d:ℝ)*wt (K := K) d := by
        unfold wt
        rw [zpow_neg,zpow_natCast,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
        exact ir_lb d (by omega)
      have ht' : 3*(d:ℝ) ≤ n := by exact_mod_cast hn3
      linarith only [ht,mul_le_mul_of_nonneg_right ht' (by unfold wt; positivity : 0 ≤ wt (K := K) d)]


end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

open SX SS2

set_option maxHeartbeats 1500000 in
theorem low_density (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    ∃ n₀ : ℕ, ∀ (n r k : ℕ) (Q W : K[X]), n₀ ≤ n → fitting n r k Q W →
      β ≤ (∑ x, F Q W (U k k Q W x)) / den (K := K) k k := by
  obtain ⟨M, hM⟩ := uniform_smooth K
  refine ⟨2 * M + 10 ^ 45, ?_⟩
  intro n r k Q W hn hb
  obtain ⟨hr,hk,hQ,hs,_,hhi,_,hlo⟩ := hb
  unfold width at hk
  unfold Axis at hr
  let g := gg Q W
  let D := W.natDegree - g.natDegree
  have hq := hQ.ne_zero
  have hg : g.natDegree ≤ 3 * Q.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_le_of_dvd (GCDMonoid.gcd_dvd_right _ _) (pow_ne_zero _ hq)
  have hD : D = W.natDegree - g.natDegree := rfl
  have hsize : Q.natDegree ≤ D / 10 ^ 20 := by omega
  have hcut : 10 * (D / 10 ^ 20) ≤ D := by omega
  have hpos : 0 < D := by omega
  have havg := hM D k k Q W (by omega) (by omega) hq hsize
  have hu := SS2.degU k k Q W (by omega)
  let V (x : Vec K k × Vec K k) := U k k Q W x / g
  refine havg.trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by unfold den; positivity))
  obtain ⟨hv, he⟩ := reduced k k W.natDegree Q W hq hu (by omega) x
  have ht := same_score D (D / 10 ^ 20) (V x) (U k k Q W x) hcut
    (fun p hp hd => he p hp (hsize.trans_lt hd))
  rw [← ht]
  exact pointwise D _ (V x) hpos hv point

set_option maxHeartbeats 1200000 in
theorem high_failure {n r k : ℕ} {Q W : K[X]} (hn : 10^45 ≤ n)
    (hb : fitting n r k Q W) :
    ((∑ x, if Bad n W.natDegree (U k k Q W x) then row (J₀ n) (U k k Q W x) else 0)
      / den (K := K) k k) < β / 4 := by
  obtain ⟨hlow, _⟩ := basic hn hb
  obtain ⟨hr,hk,hQ,hs,_,hhi,_,hlo⟩ := hb
  unfold width at hk
  let gap := 2 * (n / 10 ^ 46) + 2
  let M := 1000 * H₀ n
  let N := W.natDegree
  let J := J₀ n
  obtain ⟨hq,hm,hj⟩ := params gap n r k k Q.natDegree N
    (by unfold gap; omega) hr hs (by unfold gap; omega) (by omega) (by omega) (by unfold N; omega) hhi
  rw [band_eq hlow] at hj
  have hp : 0 < mass (K := K) J := lt_of_lt_of_le (by unfold D₀; positivity) (band_mass hn)
  rw [show β / 4 = (7 / 40000 : ℝ) by norm_num [β]]
  refine upper M N (a₀ n) k k (b₀ n) Q W J (Bad n N)
    hm hp (degU k k Q W (by omega)) (fun _ h => h.2) ?_ ?_
  · intro d hd
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hj d hd
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro d hd x hx
  obtain ⟨hlow',_,_,_,hsize⟩ := hj d hd
  have hg : Good M 7 Q (monicPoly d x) := by
    refine ⟨crtMonic d x,(crtPrime hx).squarefree,crtCop hx hQ.ne_zero ?_,?_⟩
    · exact hq.trans ((Nat.le_mul_of_pos_right M (by positivity : 0 < 2^84)).trans_lt hlow')
    intro j hj e he y hy
    apply crtCop hx (crtMonic e y).ne_zero
    rw [crtDeg]
    exact (bhi hj he).trans hlow'
  rw [exact_prod M k k Q W hQ.ne_zero hq 7 le_rfl _ hg, w, crtDeg]
  rw [crtDeg]
  exact hsize


end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

private lemma factor_sum (J : Finset ℕ) (T : ∀ d, Finset (Vec K d)) (v : K[X]) (hv : v ≠ 0)
    (hT : ∀ d ∈ J, ∀ c ∈ T d, Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v) :
    ∑ d ∈ J, d * (T d).card ≤ v.natDegree := by
  let F (i : Sigma (Vec K)) := monicPoly i.1 i.2
  have hi : Function.Injective F := by
    rintro ⟨d,c⟩ ⟨e,t⟩ h
    change monicPoly d c = monicPoly e t at h
    have he := congrArg natDegree h
    rw [crtDeg, crtDeg] at he
    subst e
    rw [show c = t from EQ.monicPoly_injective d h]
  have h (i : Sigma (Vec K)) (hi : i ∈ J.sigma T) :
      i.2 ∈ ir (K := K) i.1 ∧ F i ∣ v := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hi
    obtain ⟨h₃,h₄⟩ := hT i.1 h₁ i.2 h₂
    exact ⟨mem_filter.mpr ⟨mem_univ _,h₃⟩,h₄⟩
  have hp : (∏ i ∈ J.sigma T, F i) ∣ v := by
    refine prod_dvd_of_coprime ?_ (fun i h' => (h i h').2)
    intro i h₁ j h₂ hij
    exact SS2.cop_diff (h i h₁).1 (h j h₂).1 (fun he => hij (hi he))
  have hd := natDegree_le_of_dvd hp hv
  rw [natDegree_prod_of_monic _ F (fun i _ => crtMonic _ _), sum_sigma] at hd
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hd
  intro d _
  simp only [F, crtDeg, sum_const, smul_eq_mul, mul_comm]

theorem rep_bound (N : ℕ) (x y : K[X]) (hne : x^3 - X*y^3 ≠ 0) :
    rep N (x^3 - X*y^3) ≤ (GCDMonoid.gcd x y).natDegree := by
  have hg : GCDMonoid.gcd x y ≠ 0 := by
    intro h
    obtain ⟨rfl,rfl⟩ := (gcd_eq_zero_iff _ _).mp h
    exact hne (by simp)
  unfold rep
  refine factor_sum _ _ _ hg ?_
  intro d _ c hc
  obtain ⟨hi,hs⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc).2
  have hy : mon d c ∣ y^3 := by
    simpa only [map_sub, EQ.Rank.derivCube, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
       zero_sub, dvd_neg] using EQ.Rank.derivDvd hs
  have hx := (dvd_sub_left (dvd_mul_of_dvd_right hy X)).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs)
  exact ⟨hi,GCDMonoid.dvd_gcd (hi.prime.dvd_of_dvd_pow hx) (hi.prime.dvd_of_dvd_pow hy)⟩

theorem row_le (N : ℕ) (J : Finset ℕ) (v : K[X]) (hv : v.natDegree = N) (hN : 0 < N)
    (hj : ∀ d ∈ J, N < 4*d) (D : ℕ) (hd : 0 < D) (hm : 1 / (D:ℝ) ≤ mass (K := K) J) :
    0 ≤ row J v ∧ row J v ≤ 3*(D:ℝ) := by
  let T (d : ℕ) := @Finset.filter (Vec K d)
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
  have hp : 0 < mass (K := K) J := lt_of_lt_of_le (by positivity) hm
  have hm' : 1 / mass (K := K) J ≤ (D:ℝ) := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mp hm
  unfold row
  have hn : 0 ≤ ∑ d ∈ J, ct d v := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  exact ⟨mul_nonneg (by positivity) hn,
    (mul_le_mul hm' hc hn (by positivity)).trans_eq (mul_comm _ _)⟩

end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

open EQ.Seven

def tau : ℝ := β / (36 * (D₀ : ℝ))

lemma tail (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    ∃ n₀ : ℕ, ∀ (n r k : ℕ) (S V₀ : K[X]), n₀ ≤ n → fitting n r k S V₀ →
      dens (fun z => H₀ n < rep V₀.natDegree (U k k S V₀ z)) ≤ tau := by
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨Ctail, _, _, _, havg⟩ := avg _ hq
  let v := (Fintype.card K : ℝ)^(-(1/8:ℝ))
  have hv0 : 0 ≤ v := by unfold v; positivity
  have hv1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  have hvlim : Tendsto (fun d : ℕ => Ctail * v ^ d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv1).const_mul Ctail
  obtain ⟨m, hsmall⟩ := eventually_atTop.mp
    (hvlim.eventually (gt_mem_nhds (by norm_num [tau, β, D₀] : 0 < tau)))
  refine ⟨10^45 + m * 10 ^ 42, ?_⟩
  intro n r k S V₀ hn hb
  have hn' : 10 ^ 45 ≤ n := by omega
  obtain ⟨hlow, _, _, hsize⟩ := basic hn' hb
  obtain ⟨_, _, hS, hs, _, hdeg, hv₁, hmax⟩ := hb
  obtain ⟨A₀, B₀, he₀⟩ := EQ.Rank.represent_any V₀ hv₁
  obtain ⟨T, A, B, M, hT, _, hM, hA, hB, hcop⟩ := base_change A₀ B₀ S hS.ne_zero
  have hc : V₀ = T ^ 3 * (A ^ 3 - X * B ^ 3) := by rw [he₀, hA, hB]; ring
  have htS : T ∣ S := ⟨M, hM⟩
  let Ω := (Fin k → K) × (Fin k → K)
  let X₁ : Ω → K[X] := fun z => A + M * EQ.poly k z.1
  let X₂ : Ω → K[X] := fun z => B + M * EQ.poly k z.2
  let U : Ω → K[X] := fun z => EQ.poly k z.1 ^ 3 - X * EQ.poly k z.2 ^ 3
  let V : Ω → K[X] := fun z => V₀ + S ^ 3 * U z
  let D : Ω → K[X] := fun z => GCDMonoid.gcd (X₁ z) (X₂ z)
  let mot : Ω → ℝ := fun z => moment (V z / GCDMonoid.gcd V₀ (S ^ 3))
  have hpos : 0 < V₀.natDegree := by omega
  have hpt : ∀ z, (D z).Monic ∧ 5 * (D z).natDegree ≤ 6 * k ∧ 5 * (D z).natDegree ≤ 6 * k ∧
      (n / 10 ^ 42 < rep V₀.natDegree (V z) → n / 10 ^ 42 ≤ 5 * (D z).natDegree) ∧
      mot z ≤ 4 * ((D z).natDegree : ℝ) := by
    intro z
    have hV : (V z).natDegree = V₀.natDegree := EQ.Seven.degree_eq k k S V₀ (by omega) z
    have hv : V z ≠ 0 := by
      intro he
      rw [he, natDegree_zero] at hV
      exact hpos.ne hV
    have he : V₀ + S ^ 3 * U z = T ^ 3 * (X₁ z ^ 3 - X * X₂ z ^ 3) := by
      unfold X₁ X₂ U
      rw [hc, hM, add_pow_char, add_pow_char]
      ring
    obtain ⟨hmn, hdd, hh, hmo⟩ := bounds EQ.Rank.main3 V₀ S T (X₁ z) (X₂ z) (U z) hT htS hS.ne_zero
      ⟨_, hc⟩ he hv
    have hdeg' : 3 * (D z).natDegree ≤ V₀.natDegree := hdd.trans hV.le
    have hD : 5 * (D z).natDegree ≤ 6 * k := by omega
    refine ⟨hmn, hD, hD, ?_, hmo⟩
    have he' : V z = (T * X₁ z)^3 - X * (T * X₂ z)^3 := he.trans (by ring)
    have hne' : (T * X₁ z)^3 - X * (T * X₂ z)^3 ≠ 0 := he' ▸ hv
    have hrep := rep_bound V₀.natDegree (T * X₁ z) (T * X₂ z) hne'
    rw [← he', gcd_mul_left T (X₁ z) (X₂ z)] at hrep
    have hrep' := hrep.trans natDegree_mul_le
    rw [natDegree_normalize] at hrep'
    have hts := natDegree_le_of_dvd htS hS.ne_zero
    change rep V₀.natDegree (V z) ≤ T.natDegree + (D z).natDegree at hrep'
    omega
  have hf := fibers A B M D (fun z => ⟨(hpt z).1, hcop _ _, gcd_dvd_left _ _,
    gcd_dvd_right _ _, (hpt z).2.1, (hpt z).2.2.1⟩)
  have ht := (havg (n / 10 ^ 42) ((Fintype.card K : ℝ) ^ (k + k)) (by positivity)
    (fun z => (D z).natDegree) mot (fun z => H₀ n < rep V₀.natDegree (V z))
    (fun z => (hpt z).2.2.2.1) (fun z => (hpt z).2.2.2.2) hf).1
  have hden : Fintype.card (FqPairing.Vec K k × FqPairing.Vec K k) = Fintype.card K ^ (k + k) := by
    simp [FqPairing.Vec,pow_add]
  unfold dens
  rw [hden, Nat.cast_pow]
  refine ht.trans ?_
  have hsm := (hsmall (n / 10 ^ 42) (by omega)).le
  unfold v at hsm
  rw [← Real.rpow_mul_natCast (by positivity)] at hsm
  have heq : -(1/8:ℝ) * ↑(n / 10 ^ 42 : ℕ) = -(↑(n / 10 ^ 42 : ℕ) / 8 : ℝ) := by ring
  rwa [heq] at hsm

end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

theorem anchor (N n H a : ℕ) (u g : K[X]) (hN : u.natDegree = N) (hu : u ≠ 0)
    (hd : g ∣ u) (hr : rep N u ≤ H) (hH : (H:ℝ) < 9/100*(n:ℝ))
    (hp : let z := g.natDegree
          9/100*(n:ℝ) ≤ 1/10*((N-z:ℕ):ℝ) ∧ 33/100*((N-z:ℕ):ℝ) ≤ (a:ℝ) ∧
          z ≤ a ∧ (z:ℝ) ≤ 1/10*((N-z:ℕ):ℝ))
    (hs : SX.event (N-g.natDegree) (u/g)) :
    bigDeg N a u = 0 ∧ ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p ∣ u ∧
      ¬ p^2 ∣ u ∧ (9:ℝ)/100*n ≤ p.natDegree := by
  obtain ⟨hl,ha,hg,_⟩ := hp
  have hg0 := ne_zero_of_dvd_ne_zero hu hd
  have he := EuclideanDomain.mul_div_cancel' hg0 hd
  constructor
  · have limit (p : K[X]) (hm : p.Monic) (hi : Irreducible p) (hv : p ∣ u) : p.natDegree ≤ a := by
      rw [← he] at hv
      rcases hi.prime.dvd_mul.mp hv with h | h
      · exact (natDegree_le_of_dvd h hg0).trans hg
      exact Nat.cast_le.mp ((hs.2 p hm hi h).trans ha)
    unfold bigDeg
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
    let R (d : ℕ) := @Finset.filter (Vec K d) (fun c =>
      Irreducible (monicPoly d c) ∧ (monicPoly d c)^2 ∣ u) (Classical.decPred _) univ
    have hc : 0 < (R p.natDegree).card := by
      refine card_pos.mpr ⟨(fun i => p.coeff i), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ _, ?_⟩⟩
      rw [← ir_repr _ p hm rfl]
      exact ⟨hi,h2⟩
    have hmem : p.natDegree ∈ range (N+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((natDegree_le_of_dvd hpu hu).trans_eq hN))
    have hh : p.natDegree ≤ rep N u := (Nat.le_mul_of_pos_right _ hc).trans
      (single_le_sum (f := fun d => d*(R d).card) (fun _ _ => Nat.zero_le _) hmem)
    exact (hH.trans_le hlarge).not_ge (Nat.cast_le.mpr (hh.trans hr))


theorem weight {ι : Type} [Fintype ι] [Nonempty ι] (D : ℕ) (τ : ℝ) (f g : ι → ℝ)
    (bad largeU largeV ok : ι → Prop) [DecidablePred bad] (hd : 0 < D) (hτ : 6 * (D:ℝ) * τ ≤ β/6)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 3*(D:ℝ))
    (hl : dens largeU ≤ τ) (hr : dens largeV ≤ τ)
    (hz : (3:ℝ)/4 * β ≤ (∑ x, f x*g x) / (Fintype.card ι : ℝ))
    (hb : (∑ x, if bad x then g x else 0) / (Fintype.card ι : ℝ) < β/4)
    (hi : ∀ x, f x = 1 → ¬bad x → ¬largeU x → ¬largeV x → ok x) :
    β / (10 * (D:ℝ)) ≤ dens ok := by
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
  have hmean (p : ι → Prop) : (∑ x, m p x) / (Fintype.card ι : ℝ) = 3 * D * dens p := by
    unfold m dens
    rw [← mul_sum, sum_boole, mul_div_assoc]
  have hsum := hz.trans
    (div_le_div_of_nonneg_right (sum_le_sum fun x _ => hx x) (by positivity))
  simp only [sum_add_distrib, add_div, hmean] at hsum
  have hc : 0 ≤ 3 * (D:ℝ) := by positivity
  have hβ : 0 ≤ β := by unfold β; norm_num
  apply (div_le_iff₀ (by positivity : 0 < 10 * (D:ℝ))).mpr
  linarith only [hsum, hb, hτ, hβ, mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hr hc]

end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def failProb (r : ℕ) (p : Vec K r → Prop) :=
    (((sq (K := K) r).filter p).card : ℝ) / ((sq (K := K) r).card : ℝ)

omit [DecidableEq K] [CharP K 3] in
lemma union_bound (r : ℕ) (p q b : Vec K r → Prop) (hb : ∀ x, b x → p x ∨ q x) :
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

lemma zero_prob (n r : ℕ) (h : K[X]) (hh : h ≠ 0) (hr : 4 ≤ r) (hrn : r ≤ n)
    (he : 128*(n:ℝ)^2 * (Fintype.card K : ℝ)^((r+2)/3:ℕ) ≤
      (Fintype.card K : ℝ)^r * (Fintype.card K : ℝ)^(rate n)) :
    failProb r (fun π => shift r h π = 0) ≤ (Fintype.card K : ℝ)^(rate n) := by
  have hf := fibre r h hh 0 (sq (K := K) r)
  have hs := sq_lb (K := K) r hr
  have hp : (0:ℝ) < (sq (K := K) r).card := pos_of_mul_pos_right
    (((by positivity : 0 < (Fintype.card K : ℝ)^r).trans_le hs)) (by positivity)
  have hh' : (0:ℝ) < 2*r := by positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hrn
  unfold failProb
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hh'
  calc
    _ ≤ 2*(r:ℝ)*(Fintype.card K : ℝ)^((r+2)/3:ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hf) hh'.le
    _ ≤ 128*(n:ℝ)^2 * (Fintype.card K : ℝ)^((r+2)/3:ℕ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := he
    _ ≤ 2*(r:ℝ) * ((sq (K := K) r).card : ℝ) * (Fintype.card K : ℝ)^(rate n) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

def Z (n r k : ℕ) (h Q W : K[X]) (π : Vec K r) :=
    (∑ x, F Q W (U k k Q W x) * row (J₀ n) (U k k Q W x + shift r h π)) / den (K := K) k k

set_option maxHeartbeats 1700000 in
lemma corr (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    ∃ n₀ : ℕ, ∀ (n r k : ℕ) (h Q W : K[X]), n₀ ≤ n → fitting n r k Q W →
      h ≠ 0 → 10*h.natDegree ≤ n →
      β ≤ (∑ x, F Q W (U k k Q W x)) / den (K := K) k k →
      failProb r (fun π => shift r h π = 0 ∨ Z n r k h Q W π < (3:ℝ)/4 * β)
        ≤ 10001 * (Fintype.card K : ℝ)^(rate n) := by
  let D := D₀
  have hd : 100 ≤ D := by unfold D D₀; norm_num
  have hdp : (0:ℝ)<D := by exact_mod_cast (by omega : 0 < D)
  let c : ℝ := 1 / (1000 * (D:ℝ))
  let ε := 1 / (4*(D:ℝ))
  obtain ⟨L,hL,hOff⟩ := second (K := K) ε (by unfold ε; positivity)
  obtain ⟨n₀,habs⟩ := absorb (K := K) D (by omega) L hL
  refine ⟨n₀ + 10^45, ?_⟩
  intro n r k h Q W hn hb hh hhdeg ha
  obtain ⟨hr,hk,hmQ,hQdeg,_,_,_,_⟩ := hb
  unfold Axis at hr
  unfold width at hk
  let gap := 2 * (n / 10 ^ 46) + 2
  have heq : 10^42=100*D := by unfold D D₀; norm_num
  have hgap : 100*D*(gap+10) ≤ n := by rw [← heq]; unfold gap; omega
  have hr' : r = n / (100 * D) ∨ r = n / (100 * D) + 1 := by rwa [← heq]
  obtain ⟨hr4,hrn,hcard,hmem,hB,hx⟩ :=
    band_params D n (n+r-1) r k k gap Q.natDegree 0 hd hgap hr' rfl
      (by unfold gap; omega) (by omega) (by omega) hQdeg (by omega)
  have heJ : band D n (n+r-1) = J₀ n := band_eq (by omega)
  rw [heJ] at hcard hmem hB hx
  let J := J₀ n
  have hB' : ∀ d ∈ J, Q.natDegree < d ∧ r+h.natDegree < d ∧ 2*d+2 < 3*min k k := by
    intro d h'
    have hl := (band_deg h').1
    exact ⟨(hB d h').1, by omega, (hB d h').2.2⟩
  have hm : 1 ≤ 2*(n:ℝ)*mass (K := K) J := mass_lb (K := K) n J hmem
  have hp : 0 < mass (K := K) J := pos_of_mul_pos_right
    (by linarith only [hm] : 0 < 2*(n:ℝ)*mass (K := K) J) (by positivity)
  obtain ⟨he,hend⟩ := habs n (by omega)
  let E : ℝ := -(1/(D:ℝ))*(n:ℝ)
  have hsize := small_total (K := K) n J (L*(Fintype.card K : ℝ)^E) (by positivity) hcard hm
    (by rw [← mul_assoc]; exact he)
  let f := fun x : Vec K k × Vec K k => F Q W (U k k Q W x)
  let a := (∑ x, f x)/den (K := K) k k
  have hal : β ≤ a := ha
  let S := (sq (K := K) r).filter (fun π => Z n r k h Q W π < (3:ℝ)/4 * β)
  have hbad : ∀ u ∈ S, (∑ x, f x * row J (U k k Q W x + shift r h u))/den (K := K) k k < 3/4*a := by
    intro u hu
    exact (mem_filter.mp hu).2.trans_le (mul_le_mul_of_nonneg_left hal (by norm_num))
  have hx' := evaluate k k r h Q W J f a S (fun x => F_ind _ _ _) rfl ha hbad hmQ.ne_zero hh
    hB' ε L E hL hOff hx hsize hp
  have hen := hend r (by omega) hrn
  have hrate : -c * (n:ℝ) = rate n := by unfold c D D₀ rate; norm_num
  have hfinal := row_finish n r S J a c hr4 hrn ha hm hx' hen
  rw [hrate] at hfinal
  have hzero := zero_prob n r h hh hr4 hrn (by rw [← hrate]; exact hen)
  have hbad' : failProb r (fun π => Z n r k h Q W π < (3:ℝ)/4 * β) ≤
      10000 * (Fintype.card K : ℝ)^(rate n) := by
    refine hfinal.trans ?_
    have ha' : 0 < a := lt_of_lt_of_le (by norm_num [β]) hal
    rw [div_le_iff₀ ha', mul_right_comm (10000 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by unfold β at hal; linarith only [hal]) (by positivity)
  refine (union_bound _ _ _ _ (fun _ hx => hx)).trans ((add_le_add hzero hbad').trans_eq ?_)
  ring

end CMain.Per
end


noncomputable section
namespace CMain.Per
open Polynomial Finset FqPairing Filter Topology
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

theorem fits_shift {n r k : ℕ} {Q W : K[X]} (hn : 10^45 ≤ n) (hb : fitting n r k Q W)
    (h : K[X]) (hh : 10*h.natDegree ≤ n) (π : Vec K r) :
    fitting n r k Q (W + shift r h π) ∧ (W + shift r h π).natDegree = W.natDegree := by
  have hn' := (basic hn hb).1
  obtain ⟨hr,hk,hq,hs,_,hhi,had,hlo⟩ := hb
  have hlt : (shift r h π).natDegree < W.natDegree := by
    refine (natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt ?_)
    refine natDegree_mul_le.trans_lt ?_
    rw [crtDeg]
    unfold Axis at hr
    omega
  have he := natDegree_add_eq_left_of_natDegree_lt hlt
  refine ⟨⟨hr,hk,hq,hs,?_,he.le.trans hhi,?_,hlo.trans he.ge⟩,he⟩
  · intro hz
    rw [hz, natDegree_zero] at he
    omega
  · intro i hi
    have hz : (i:K) + 1 = 0 := by
      rw [← Nat.cast_one (R := K), ← Nat.cast_add, CharP.cast_eq_zero_iff K 3]
      omega
    rw [coeff_add, had i hi, shift, coeff_derivative, hz, mul_zero, zero_add]

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma cut_params {n r k : ℕ} {Q W : K[X]} (hn : 10^45 ≤ n) (hb : fitting n r k Q W)
    (z : ℕ) (hz : z ≤ 3*Q.natDegree) :
    (H₀ n:ℝ) < 9/100*(n:ℝ) ∧ 9/100*(n:ℝ) ≤ 1/10*((W.natDegree-z:ℕ):ℝ) ∧
    33/100*((W.natDegree-z:ℕ):ℝ) ≤ (a₀ n:ℝ) ∧
    z ≤ a₀ n ∧ (z:ℝ) ≤ 1/10*((W.natDegree-z:ℕ):ℝ) := by
  obtain ⟨hr,hk,_,hs,_,hhi,_,hlo⟩ := hb
  unfold width at hk
  unfold Axis at hr
  have ha : 100 * H₀ n < 9 * n := by unfold H₀; omega
  have hb : 9*n ≤ 10 * (W.natDegree-z) := by omega
  have hc : 33 * (W.natDegree-z) ≤ 100 * a₀ n := by unfold a₀ H₀; omega
  have hd : z ≤ a₀ n := by unfold a₀ H₀; omega
  have he : 10 * z ≤ W.natDegree-z := by omega
  refine ⟨?_,?_,?_,hd,?_⟩
  · linarith only [show 100 * (H₀ n:ℝ) < 9 * (n:ℝ) by exact_mod_cast ha]
  · linarith only [show 9*(n:ℝ) ≤ 10 * ((W.natDegree-z:ℕ):ℝ) by exact_mod_cast hb]
  · linarith only [show 33 * ((W.natDegree-z:ℕ):ℝ) ≤ 100 * (a₀ n:ℝ) by exact_mod_cast hc]
  · linarith only [show 10 * (z:ℝ) ≤ ((W.natDegree-z:ℕ):ℝ) by exact_mod_cast he]

set_option maxHeartbeats 1500000 in
lemma positive (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    ∃ n₀ : ℕ, ∀ (n r k : ℕ) (h Q W : K[X]), n₀ ≤ n → fitting n r k Q W →
      10*h.natDegree ≤ n → ∀ π : Vec K r, (3:ℝ)/4 * β ≤ Z n r k h Q W π →
      β/(10*(D₀:ℝ)) ≤ dens (fun x => let u := U k k Q W x
        okPair n W.natDegree u (u + shift r h π)) := by
  obtain ⟨m, ht⟩ := tail K
  refine ⟨m + 10^45, ?_⟩
  intro n r k h Q W hn hb hh π hz
  have hn' : 10^45 ≤ n := by omega
  obtain ⟨hv,hdeg⟩ := fits_shift hn' hb h hh π
  let u := U k k Q W
  let v := U k k Q (W + shift r h π)
  let N := W.natDegree
  let J := J₀ n
  let g := gg Q W
  have eqv (x : Vec K k × Vec K k) : v x = u x + shift r h π := by
    unfold v u U
    abel
  obtain ⟨hlow,hup,_⟩ := basic hn' hb
  have hN : 0 < N := by unfold N; omega
  have hd : 0 < D₀ := by norm_num [D₀]
  have hU : ∀ x, (u x).natDegree = N :=
    SS2.degU k k Q W (by simpa only [max_self] using hb.2.2.2.2.2.2.2)
  have hV : ∀ x, (v x).natDegree = N := fun x =>
    (SS2.degU k k Q _ (by simpa only [max_self] using hv.2.2.2.2.2.2.2) x).trans hdeg
  have hJ : ∀ d ∈ J, N < 4*d := by
    intro d hd'
    have := (band_deg hd').1
    unfold N
    omega
  have hτ : 6 * (D₀:ℝ) * tau ≤ β/6 := by norm_num [D₀,tau,β]
  have htv := ht n r k Q _ (by omega) hv
  rw [hdeg] at htv
  refine weight D₀ tau (fun x => F Q W (u x)) (fun x => row J (v x))
    (fun x => Bad n N (v x)) (fun x => H₀ n < rep N (u x))
    (fun x => H₀ n < rep N (v x)) _ hd hτ
    (fun _ => F_ind _ _ _) (fun x => row_le N J _ (hV x) hN hJ _ hd (band_mass hn'))
    (ht n r k Q W (by omega) hb) htv ?_ ?_ ?_
  · simp only [eqv]
    unfold Z den at hz
    simpa only [Fintype.card_prod, Vec, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, pow_add, FqPairing.Vec] using hz
  · have hbad := high_failure hn' hv
    rw [hdeg] at hbad
    unfold den at hbad
    simpa only [Fintype.card_prod, Vec, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, pow_add, FqPairing.Vec] using hbad
  intro x hf hnb hnu hnv
  have hrU := le_of_not_gt hnu
  have hrV := le_of_not_gt hnv
  have hbig : (bigDeg N (a₀ n) (v x):ℝ) ≤ b₀ n := le_of_not_gt (fun hgt => hnb ⟨hrV,hgt⟩)
  have hsm : SX.event (N-g.natDegree) (u x/g) := by
    unfold F at hf
    split at hf
    · assumption
    · norm_num at hf
  have hg : g ∣ Q^3 := GCDMonoid.gcd_dvd_right _ _
  have hgu : g ∣ u x := dvd_add (GCDMonoid.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hg _)
  have hzg : g.natDegree ≤ 3*Q.natDegree := by
    simpa only [natDegree_pow] using natDegree_le_of_dvd hg (pow_ne_zero 3 hb.2.2.1.ne_zero)
  have hu0 : u x ≠ 0 := by
    intro h
    have he := hU x
    rw [h, natDegree_zero] at he
    omega
  obtain ⟨hh', hc⟩ := cut_params hn' hb g.natDegree hzg
  obtain ⟨hzU,ha⟩ := anchor N n (H₀ n) (a₀ n) _ g (hU x) hu0 hgu hrU hh' hc hsm
  change okPair n N (u x) (u x + shift r h π)
  rw [← eqv]
  refine ⟨hrU,hrV,?_,ha⟩
  change (bigDeg N (a₀ n) (u x):ℝ) + (bigDeg N (a₀ n) (v x):ℝ) ≤ _
  rwa [hzU,Nat.cast_zero,zero_add]

end CMain.Per
end


noncomputable section
namespace CMain
open Polynomial Finset FqPairing Per
open scoped Classical

theorem perBox (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : posBox K := by
  obtain ⟨m,hα⟩ := low_density K
  obtain ⟨p,hz⟩ := corr K
  obtain ⟨l,ho⟩ := Per.positive K
  refine ⟨β / (10*(D₀:ℝ)),10001,by norm_num [β,D₀],by norm_num,m+p+l,?_⟩
  intro n r h Q W hn hr hh hhdeg hQ hQdeg hw hd hw₁ hw₂
  let k := width n r
  have hb : fitting n r k Q W := ⟨hr,rfl,hQ,hQdeg,hw,hd,hw₁,hw₂⟩
  have ha := hα n r k Q W (by omega) hb
  refine le_trans ?_ (hz n r k h Q W (by omega) hb hh hhdeg ha)
  unfold failProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro π hπ
  obtain ⟨hp,hbad⟩ := mem_filter.mp hπ
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hp, hbad.imp_right (fun hsm => ?_)⟩
  exact lt_of_not_ge fun hlarge => hsm.not_ge (ho n r k h Q W (by omega) hb hhdeg π hlarge)

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def banded (p : K[X]) : Prop := ∀ i : ℕ, i % 3 = 2 → p.coeff i = 0

def row (N : ℕ) (W : K[X]) : Prop := W ≠ 0 ∧ W.natDegree = N ∧ banded W

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma row_space (K : Type) [Field K] [Fintype K] (N : ℕ) :
    ∃ T : Finset K[X], (∀ p, p ∈ T ↔ row N p) ∧
      T.card ≤ (Fintype.card K)^(2*((N+3)/3)) := by
  let s := (N+3)/3
  let f : K[X] → Vec K s × Vec K s :=
    fun p => (fun i => p.coeff (3*i.val), fun i => p.coeff (3*i.val+1))
  have h : Set.InjOn f {p | row N p} := by
    intro p hp q hq he
    change row N p at hp
    change row N q at hq
    ext i
    by_cases hi : N < i
    · rw [coeff_eq_zero_of_natDegree_lt (hp.2.1.trans_lt hi),
          coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt hi)]
    let j : Fin s := ⟨i/3,by unfold s; omega⟩
    rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h0|h1|h2
    · rw [show i = 3*j.val by unfold j; dsimp; omega]
      exact congrArg (fun a => a.1 j) he
    · rw [show i = 3*j.val+1 by unfold j; dsimp; omega]
      exact congrArg (fun a => a.2 j) he
    · rw [hp.2.2 i h2,hq.2.2 i h2]
  have ht : {p : K[X] | row N p}.Finite := Set.Finite.of_finite_image (Set.toFinite _) h
  refine ⟨ht.toFinset,fun _ => ht.mem_toFinset,?_⟩
  have h' : Set.InjOn f (↑ht.toFinset) := by simpa using h
  have hb := card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) h'
  simpa [Vec,s,two_mul,pow_add] using hb

omit [Fintype K] [DecidableEq K] in
lemma derivative_banded (P : K[X]) : banded (derivative P) := by
  intro i hi
  rw [coeff_derivative, ← Nat.cast_add_one]
  rw [(CharP.cast_eq_zero_iff K 3 (i+1)).mpr (by omega),mul_zero]

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma banded.add {p q : K[X]} (hp : banded p) (hq : banded q) : banded (p+q) := by
  intro i hi
  rw [coeff_add,hp i hi,hq i hi,add_zero]

omit [Fintype K] [DecidableEq K] in
lemma box_banded (k : ℕ) (S : K[X]) (x : Vec K k × Vec K k) :
    banded (S^3 * (pol k x.1 ^ 3 - X * pol k x.2 ^ 3)) := by
  have he : (2 : K) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    convert CharP.cast_eq_zero K 3 using 1
    norm_num
  let P := S^3 * (X * pol k x.1 ^ 3 + X^2 * pol k x.2 ^ 3)
  convert derivative_banded P using 1
  unfold P
  rw [derivative_mul,EQ.Rank.derivCube,zero_mul,zero_add,map_add,derivative_mul,
    derivative_mul,derivative_X,EQ.Rank.derivCube,EQ.Rank.derivCube,derivative_pow,derivative_X]
  norm_num
  left
  rw [he,map_neg,map_one]
  ring


lemma box_inj (k : ℕ) (S W : K[X]) (hs : S ≠ 0) : Function.Injective (box k S W) := by
  intro x y he
  unfold box at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 hs) (add_left_cancel he)
  have hd := congrArg (derivative (R:=K)) h
  simp only [map_sub,EQ.Rank.derivCube,derivative_mul,derivative_X,one_mul,mul_zero, add_zero,zero_sub,neg_inj] at hd
  have h2 : x.2 = y.2 := Fibre.inj_pol k (Fibre.cube_inj hd)
  rw [h2] at h
  exact Prod.ext (Fibre.inj_pol k (Fibre.cube_inj (sub_left_inj.mp h))) h2

omit [Fintype K] [DecidableEq K] in
lemma box_shift (k : ℕ) (S W : K[X]) (x y : Vec K k × Vec K k) :
    box k S (box k S W x) y = box k S W (x+y) := by
  have h1 : pol k (x.1+y.1) = pol k x.1 + pol k y.1 := CH.pol_add _ _ _
  have h2 : pol k (x.2+y.2) = pol k x.2 + pol k y.2 := CH.pol_add _ _ _
  simp only [box,Prod.fst_add,Prod.snd_add,h1,h2,add_pow_char _ _ 3]
  ring

lemma box_deg (k : ℕ) (S : K[X]) (x : Vec K k × Vec K k) (hk : 1 ≤ k) :
    (S^3 * (pol k x.1 ^ 3 - X * pol k x.2 ^ 3)).natDegree < 3*S.natDegree+3*k := by
  have hdeg (z : Vec K k) : (pol k z).natDegree < k := by
    rcases (show pol k z = 0 ∨ (pol k z).natDegree < k from Fibre.low_pol _ _) with he|he
    · rw [he,natDegree_zero]; exact hk
    exact he
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow]
  refine Nat.add_lt_add_left ?_ _
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  refine max_lt ?_ ?_
  · rw [natDegree_pow]; have := hdeg x.1; omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X,natDegree_pow]; have := hdeg x.2; omega

lemma box_row {k N : ℕ} {S W : K[X]} (hw : row N W) (hk : 1 ≤ k)
    (hl : 3*S.natDegree + 3*k ≤ N) (x : Vec K k × Vec K k) : row N (box k S W x) := by
  have h : (box k S W x).natDegree = N :=
    (natDegree_add_eq_left_of_natDegree_lt ((box_deg k S x hk).trans_le (hl.trans_eq hw.2.1.symm))).trans hw.2.1
  refine ⟨?_,h,hw.2.2.add (box_banded k S x)⟩
  intro he
  rw [he,natDegree_zero] at h
  omega


lemma dens_shift {X : Type} [Fintype X] [AddGroup X] (f : X → Prop) (x : X) :
    dens (fun y => f (x+y)) = dens f := by
  unfold dens
  rw [← sum_boole, ← sum_boole]
  exact congrArg (· / (Fintype.card X:ℝ)) (Equiv.sum_comp (Equiv.addLeft x) (fun z => if f z then (1:ℝ) else 0))

def fault (n r k N : ℕ) (h S W : K[X]) (c : ℝ) (π : Vec K r) : Prop :=
  sh r h π = 0 ∨
    dens (fun x => let U := box k S W x; okPair n N U (U + sh r h π)) < c

omit [DecidableEq K] in
lemma fault_move (n r k N : ℕ) (h S W : K[X]) (c : ℝ) (π : Vec K r)
    (z : Vec K k × Vec K k) :
    fault n r k N h S (box k S W z) c π ↔ fault n r k N h S W c π := by
  unfold fault
  simp only [box_shift]
  rw [dens_shift (fun x => okPair n N (box k S W x) (box k S W x + sh r h π)) z]

lemma charge {A B : Type} (X : Finset A) (T : Finset B)
    (p : A → Prop) (b : B → A → Prop) (M : ℕ) (E : ℝ)
    (hb : ∀ i ∈ X, p i → M ≤ (T.filter (fun w => b w i)).card)
    (ht : ∀ w ∈ T, ((X.filter (b w)).card:ℝ) ≤ E) :
    ((X.filter p).card:ℝ) * M ≤ (T.card:ℝ)*E := by
  calc
    _ = ∑ _i ∈ X.filter p, (M:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ X.filter p, ((T.filter (fun w => b w i)).card:ℝ) :=
      sum_le_sum fun i hi => by
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        exact_mod_cast hb i hi hp
    _ ≤ ∑ i ∈ X, ((T.filter (fun w => b w i)).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ = ∑ w ∈ T, ((X.filter (b w)).card:ℝ) := by
      simp_rw [← sum_boole]
      rw [sum_comm]
    _ ≤ ∑ _w ∈ T, E := sum_le_sum ht
    _ = _ := by rw [sum_const,nsmul_eq_mul]


def misses (n r N : ℕ) (h S : K[X]) (c : ℝ) (π : Vec K r) : Prop :=
  ∃ W, row N W ∧ fault n r (width n r) N h S W c π

lemma axis_pos (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] (r : ℕ) :
    0 < (axis K r).card := by
  have ho : Fintype.card K ^ r ≤ 2*(axis K r).card := Rank.omega_card (K:=K) r
  have he : 0 < Fintype.card K ^ r := by positivity
  omega

lemma miss_count (n r N : ℕ) (h S : K[X]) (hs : S ≠ 0) (hk : 1 ≤ width n r)
    (hl : 3*S.natDegree + 3*width n r ≤ N)
    (c E : ℝ) (he : 0 ≤ E)
    (hb : ∀ W, row N W →
      (((axis K r).filter (fault n r (width n r) N h S W c)).card:ℝ) / (axis K r).card ≤ E) :
    (((axis K r).filter (misses n r N h S c)).card:ℝ) / (axis K r).card *
      (Fintype.card K : ℝ)^(2*width n r) ≤ (Fintype.card K : ℝ)^(2*((N+3)/3))*E := by
  obtain ⟨T,ht,hc⟩ := row_space K N
  have hx : (0:ℝ) < (axis K r).card := by exact_mod_cast axis_pos K r
  have hH := charge (axis K r) T (misses n r N h S c)
    (fun W π => fault n r (width n r) N h S W c π)
    (Fintype.card K ^ (2*width n r)) (E * (axis K r).card)
    (by
      rintro π _ ⟨W,hw,he⟩
      have ht' : Set.MapsTo (box (width n r) S W)
          (↑(univ : Finset (Vec K (width n r) × Vec K (width n r))))
          ↑(T.filter (fun V => fault n r (width n r) N h S V c π)) :=
        fun x _ => mem_filter.mpr ⟨(ht _).mpr (box_row hw hk hl x),
          (fault_move _ _ _ _ _ _ _ _ _ _).mpr he⟩
      simpa [Vec,two_mul,pow_add] using card_le_card_of_injOn _ ht' (box_inj _ _ _ hs).injOn)
    (fun W hw => (div_le_iff₀ hx).mp (hb W ((ht W).mp hw)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hx, mul_assoc]
  push_cast at hH
  exact hH.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))


def atten (n : ℕ) : ℝ := -(1/10^44 : ℝ) * (n:ℝ)

lemma attenuate (q x A : ℝ) (n k z : ℕ) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (h : x * q^k ≤ q^z * (A * q^(rate n))) (hz : 10^45 * z ≤ 10^45 * k + n) :
    x ≤ A * q^(atten n) := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hz' : (10:ℝ)^45 * z ≤ 10^45 * k + n := by exact_mod_cast hz
  apply le_of_mul_le_mul_right _ (pow_pos hq' k)
  apply h.trans
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, mul_left_comm, mul_assoc, ← Real.rpow_add hq',
    ← Real.rpow_add hq']
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.rpow_le_rpow_of_exponent_le hq
  unfold rate atten
  linarith

theorem uniform_box (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (hp : posBox K) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ n₀ : ℕ,
      ∀ (n r N : ℕ) (h S : K[X]), n₀ ≤ n →
      (r = n / 10^42 ∨ r = n / 10^42+1) →
      h ≠ 0 → 10*h.natDegree ≤ n → S.Monic → 10^48 * S.natDegree ≤ 2*n →
      N ≤ n+r-1+3*S.natDegree → 3*S.natDegree + 3*width n r ≤ N →
      (((axis K r).filter (misses n r N h S c)).card:ℝ) / (axis K r).card ≤
        A * (Fintype.card K : ℝ)^(atten n) := by
  obtain ⟨c,A,hc,hA,n₀,hu⟩ := hp
  refine ⟨c,A,hc,hA,max n₀ (10^50),?_⟩
  intro n r N h S hn hr hh hd hs hsd hupp hlo
  have hk : 1 ≤ width n r := by unfold width; omega
  refine attenuate _ _ _ n (2*width n r) (2*((N+3)/3))
    (by exact_mod_cast Fintype.card_pos (α:=K)) hA.le
    (miss_count n r N h S hs.ne_zero hk hlo c _ (by positivity) ?_) ?_
  · rintro W ⟨hw,he,hb⟩
    subst N
    unfold fault
    have hv := hu n r h S W (le_of_max_le_left hn) hr hh hd hs hsd hw hupp hb hlo
    exact le_trans (le_of_eq (by congr 3; ext π; simp only [mem_filter])) hv
  · unfold width
    omega

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

lemma dense_translate {A B : Type} [Fintype B] [Nonempty B] (S : Finset A)
    (hs : S.Nonempty) (f : A → B → Prop) (g : A → Prop) (c : ℝ)
    (hp : ∀ y ∈ S, c ≤ dens (f y))
    (ht : ∀ x : B, ∃ e : A → A, Function.Injective e ∧
      ∀ y ∈ S, e y ∈ S ∧ (f y x → g (e y))) :
    c ≤ ((S.filter g).card : ℝ) / S.card := by
  have hs' : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hb : (0:ℝ) < Fintype.card B := by positivity
  rw [le_div_iff₀ hs']
  apply le_of_mul_le_mul_left _ hb
  calc
    _ = ∑ _y ∈ S, c * (Fintype.card B : ℝ) := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ y ∈ S, ((univ.filter (f y)).card : ℝ) :=
      sum_le_sum fun y hy => (le_div_iff₀ hb).mp (hp _ hy)
    _ = ∑ x : B, ((S.filter fun y => f y x).card:ℝ) := by
      simp_rw [← sum_boole]
      rw [sum_comm]
    _ ≤ ∑ _x : B, ((S.filter g).card:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨e,hinj,h⟩ := ht x
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn e ?_ hinj.injOn
      intro y hy
      obtain ⟨hy,hf⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(h y hy).1,(h y hy).2 hf⟩
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]


lemma ray_translate (m r k L : ℕ) (Q : K[X]) (hk : 1 ≤ k)
    (hlo : 3*Q.natDegree + 3*k + L ≤ m+r-1)
    (x : Vec K k × Vec K k) :
    ∃ e : Vec K (m+r-1) → Vec K (m+r-1), Function.Injective e ∧
    ∀ y ∈ CH.aset (K:=K) (m+r-1),
      e y ∈ CH.aset (K:=K) (m+r-1) ∧
      CH.toA m r (e y) = box k Q (CH.toA m r y) x ∧
      CH.ray (m+r-1) L Q (CH.toA m r y) (CH.toA m r (e y)) := by
  let P := Q^3 * (pol k x.1 ^ 3 - X*pol k x.2 ^ 3)
  have hd : P.natDegree < 3*Q.natDegree + 3*k := box_deg _ _ _ hk
  obtain ⟨z,hz⟩ := Fibre.repr_low (show Fibre.Low (m+r-1) P from Or.inr (by omega))
  change P = Rank.poly (m+r-1) z at hz
  refine ⟨fun y => y+z, add_left_injective z, ?_⟩
  intro y hy
  have hA : CH.toA m r (y+z) = CH.toA m r y + P := by
    rw [CH.toA,CH.toA,CH.pol_add,hz,add_assoc]
  refine ⟨?_,hA,?_⟩
  · simp only [CH.aset,mem_filter,mem_univ,true_and] at hy ⊢
    intro i hi
    have hp : P.coeff i.val = 0 := box_banded k Q x _ hi
    rw [hz] at hp
    have hc : (Rank.poly (m+r-1) z).coeff i.val = z i := Fibre.coef _ _ _
    change y i + z i = 0
    rw [hy i hi,zero_add,← hc,hp]
  · rw [hA]
    have h : CH.toA m r y - (CH.toA m r y + P) = -P := by abel
    rw [CH.ray,h,natDegree_neg]
    exact ⟨dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self Q (by decide : 3 ≠ 0)) _),Or.inr (by omega)⟩

lemma ray_lower (m r k L : ℕ) (Q : K[X]) (hk : 1 ≤ k)
    (hlo : 3*Q.natDegree + 3*k + L ≤ m+r-1)
    (G : Vec K r → K[X] → Prop) (π : Vec K r) (c : ℝ)
    (h : ∀ y ∈ CH.aset (K:=K) (m+r-1), c ≤ dens (fun x => G π (box k Q (CH.toA m r y) x))) :
    ∀ y ∈ CH.aset (K:=K) (m+r-1), c ≤ CH.pRay m r L Q G π (CH.toA m r y) := by
  intro y hy
  let R := CH.ray (m+r-1) L Q
  let A := CH.aset (K:=K) (m+r-1)
  let T := A.filter (fun z => R (CH.toA m r y) (CH.toA m r z))
  have he : Equivalence R := CH.rayEq _ _ _ id
  have ht : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,he.refl _⟩⟩
  have hh := dense_translate T ht (fun z x => G π (box k Q (CH.toA m r z) x))
    (fun z => G π (CH.toA m r z)) c (fun z hz => h _ (mem_filter.mp hz).1)
    (by
      intro x
      obtain ⟨e,hei,hel⟩ := ray_translate m r k L Q hk hlo x
      refine ⟨e,hei,?_⟩
      intro z hz
      obtain ⟨hz,hr⟩ := mem_filter.mp hz
      obtain ⟨hz',ha,hb⟩ := hel z hz
      exact ⟨mem_filter.mpr ⟨hz',he.trans hr hb⟩,fun hG => by rw [ha]; exact hG⟩)
  unfold T at hh
  rw [filter_filter] at hh
  unfold CH.pRay
  apply hh.trans_eq
  congr 3
  ext z
  simp only [mem_filter,A,R]

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def good (n r N : ℕ) (T h : K[X]) (B : Vec K r → K[X]) (π : Vec K r) (U : K[X]) : Prop :=
  let W := T^3*U + B π
  sh r h π ≠ 0 ∧ okPair n N W (W + sh r h π)

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma move_scale (k : ℕ) (Q T B U : K[X]) (x : Vec K k × Vec K k) :
    T^3 * (box k Q U x) + B = box k (T*Q) (T^3 * U+B) x := by
  unfold box
  ring

lemma ray_ok (n m r N L : ℕ) (T h Q : K[X]) (B : Vec K r → K[X]) (π : Vec K r)
    (c : ℝ) (hp : ¬ misses n r N h (T*Q) c π)
    (hk : 1 ≤ width n r) (hl : 3*Q.natDegree+3*width n r+L ≤ m+r-1)
    (hw : ∀ U : K[X], Fibre.Good (m+r) U → row N (T^3*U + B π)) :
    ∀ y ∈ CH.aset (K:=K) (m+r-1),
      c ≤ CH.pRay m r L Q (good n r N T h B) π (CH.toA m r y) := by
  apply ray_lower m r _ L Q hk hl
  intro y hy
  let U := CH.toA m r y
  have hu : Fibre.Good (m+r) U := (CH.aset_iff _ _ _).mpr ⟨y,hy,rfl⟩
  have hn : ¬ fault n r (width n r) N h (T*Q) (T^3*U+B π) c π :=
    fun hf => hp ⟨_,hw U hu,hf⟩
  obtain ⟨hne,hd⟩ := not_or.mp hn
  rw [not_lt] at hd
  simpa only [good, move_scale, Ne, hne, not_false_eq_true, true_and] using hd

lemma miss_bound (n m r N L : ℕ) (T h Q : K[X]) (B : Vec K r → K[X])
    (c : ℝ) (hk : 1 ≤ width n r) (hl : 3*Q.natDegree+3*width n r+L ≤ m+r-1)
    (hw : ∀ π ∈ axis K r, ∀ U : K[X], Fibre.Good (m+r) U → row N (T^3*U + B π)) :
    (∑ π ∈ Rank.omegaSet (K:=K) r, CH.missRay m r L Q (good n r N T h B) c π) ≤
      ((axis K r).filter (misses n r N h (T*Q) c)).card := by
  rw [← sum_boole]
  apply sum_le_sum
  intro π hπ
  unfold CH.missRay
  split
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)
  · rename_i hp
    have hh := ray_ok n m r N L T h Q B π c hp hk hl (hw π hπ)
    rw [filter_eq_empty_iff.mpr (fun y hy => not_lt.mpr (hh _ hy)),card_empty,
      Nat.cast_zero,zero_div]


def eps (K : Type) [Fintype K] (C : ℕ) : ℝ :=
  4*(Fintype.card K:ℝ)*(Fintype.card K:ℝ)^(-((C:ℝ)/120))

lemma rank_bound (m r C : ℕ) (hc : 1 ≤ C) (hr : 10*C ≤ r) (hm : 100*r ≤ m) :
    CH.rnk (K:=K) m r (60*C) (Rank.star C) (eps K C) := by
  intro π hπ ξ hξ
  have hmπ : Rank.mono r π ∈ Rank.mons r := mem_image.mpr ⟨π,mem_univ _,rfl⟩
  have hs : Squarefree (Rank.mono r π) := (mem_filter.mp hπ).2
  exact Rank.ratio_estimate _ (Rank.q_lower (K:=K)) (by omega : C/18 ≤ r)
    (Rank.pool_card (m:=(m-2*r+2)/3) (ξ:=ξ) (π:=Rank.mono r π) rfl hc hr hm hmπ hs hξ)
    (Rank.omega_card (K:=K) r)

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

lemma absE {I : Type} [Fintype I] (f : I → ℝ) :
    |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ Fintype.card I from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma errE {I : Type} [Fintype I] [Nonempty I] (f W : I → ℝ)
    (hf : ∀ i, |f i| ≤ 1) :
    |𝔼 i, f i| ≤ |𝔼 i, W i * f i| + Real.sqrt (𝔼 i, (1-W i)^2) := by
  have h1 : (𝔼 i, f i^2) ≤ 1 := by
    apply le_trans _ (Fintype.expect_const (ι:=I) (1:ℝ)).le
    apply expect_le_expect
    intro i _
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  have h2 := expect_mul_sq_le_sq_mul_sq univ (fun i => 1-W i) f
  have h3 := h2.trans (mul_le_of_le_one_right (expect_nonneg (fun i _ => sq_nonneg _)) h1)
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq_eq_abs] at h4
  have h5 : (𝔼 i, (1-W i)*f i) = (𝔼 i, f i) - 𝔼 i, W i*f i := by
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by ring
  rw [h5] at h4
  exact (abs_sub_abs_le_abs_sub _ _).trans h4 |> fun h' => by linarith

lemma shiftE {I U : Type} [Fintype I] [AddCommGroup I] [Fintype U] [Nonempty U]
    (f g : I → ℝ) (v : U → I) (E : ℝ)
    (hg : ∀ y, 0 ≤ g y) (hinv : ∀ y x, g (y+v x) = g y)
    (h : ∀ y, g y ≠ 0 → |𝔼 x, f (y+v x)| ≤ E) :
    |𝔼 y, g y*f y| ≤ E * 𝔼 y, g y := by
  have he (x : U) : (𝔼 y, g y*f (y+v x)) = 𝔼 y, g y*f y := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      ← Equiv.sum_comp (Equiv.addRight (v x)) (fun y => g y*f y)]
    simp only [Equiv.coe_addRight, hinv]
  have ha : (𝔼 y, g y*(𝔼 x, f (y+v x))) = 𝔼 y, g y*f y := by
    simp_rw [mul_expect]
    rw [expect_comm]; simp only [he,Fintype.expect_const]
  rw [← ha,mul_expect]
  apply (absE _).trans
  apply expect_le_expect
  intro y _
  by_cases h0 : g y = 0
  · simp [h0]
  rw [abs_mul,abs_of_nonneg (hg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h y h0) (hg _)


lemma mixE {I A : Type} [Fintype I] [Fintype A] (f : I → ℝ)
    (g : A → I → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ π, |𝔼 y, g π y*f y| ≤ E * 𝔼 y, g π y)
    (hw : (𝔼 y, 𝔼 π, g π y) ≤ 1) :
    |𝔼 y, (𝔼 π, g π y)*f y| ≤ E := by
  simp_rw [expect_mul]
  rw [expect_comm]
  apply (absE _).trans
  apply le_trans (expect_le_expect (fun π _ => h π))
  rw [← mul_expect,expect_comm]
  exact mul_le_of_le_one_right hE hw

def projected (m r : ℕ) (F : K[X] → ℝ) (π : Vec K r) (G : K[X]) :=
  𝔼 x : Vec K ((m-2*r+2)/3), F (G + mon r π^2 * pol _ x^3)

def weight (m r L : ℕ) (Q : K[X]) (a : ℝ) (G : Vec K r → K[X] → Prop) (π : Vec K r)
    (y : Vec K m) :=
  CH.goodWt a (CH.pRay m r L Q G π (CH.origin m r π y)) (G π (CH.origin m r π y))

lemma weight_sum (m r L : ℕ) (Q : K[X]) (a : ℝ) (G : Vec K r → K[X] → Prop)
    (π : Vec K r) (hπ : π ∈ axis K r) (F : K[X] → ℝ) (E : ℝ)
    (h : ∀ y : Vec K m, G π (CH.origin m r π y) → |projected m r F π (mon m y)| ≤ E) :
    |𝔼 y, weight m r L Q a G π y * F (mon m y)| ≤ E * 𝔼 y, weight m r L Q a G π y := by
  choose v hv ht using CH.exists_ker_vec m r π hπ
  apply shiftE (fun y => F (mon m y)) _ v
  · intro y
    unfold weight CH.goodWt
    split
    · apply inv_nonneg.mpr
      unfold CH.pRay
      positivity
    · exact le_rfl
  · intro y x
    rw [weight,weight,CH.affine,ht,add_zero]
  intro y hy
  have hg : G π (CH.origin m r π y) := by
    unfold weight CH.goodWt at hy
    split at hy
    · rename_i h'
      exact h'.2
    · contradiction
  have he (x : Vec K ((m-2*r+2)/3)) : mon m (y+v x) = mon m y + mon r π ^ 2 * pol _ x ^ 3 := by
    change X^m + Rank.poly m (y+v x) = X^m + Rank.poly m y + Rank.mono r π^2 * Rank.poly _ x^3
    rw [CH.pol_add,hv,add_assoc]
  simp_rw [he]
  exact h y hg


lemma glue (m r L : ℕ) (Q : K[X]) (c ε δ E : ℝ)
    (hc : 0 < c) (he : 0 ≤ ε) (hE : 0 ≤ E) (hm : 2*r < m) (hr : CH.rnk m r L Q ε)
    (G : Vec K r → K[X] → Prop)
    (hδ : (∑ π ∈ Rank.omegaSet (K:=K) r, CH.missRay m r L Q G c π) /
      (Rank.omegaSet (K:=K) r).card ≤ δ)
    (F : K[X] → ℝ) (hf : ∀ y : Vec K m, |F (mon m y)| ≤ 1)
    (h : ∀ π ∈ axis K r, ∀ y : Vec K m, G π (CH.origin m r π y) →
      |projected m r F π (mon m y)| ≤ E) :
    |𝔼 y : Vec K m, F (mon m y)| ≤ E + Real.sqrt (2*((ε + ((axis K r).card:ℝ)⁻¹)/c + δ)) := by
  let g (π : ↥(Rank.omegaSet (K:=K) r)) := weight m r L Q c G π.val
  let W := CH.wtRay m r L Q G c
  obtain ⟨ha,hb⟩ := CH.assembly m r L Q c ε hm hc he (axis_pos K _) hr G
  rw [← CH.vec_mean] at ha hb
  have hw (y : Vec K m) : W y = (𝔼 π, g π y) :=
    (CH.idx_mean r (fun π => weight m r L Q c G π y)).symm
  apply (errE (fun y => F (mon m y)) W hf).trans
  apply add_le_add
  · unfold W at hw
    simp_rw [hw] at ha
    simp_rw [show W = CH.wtRay m r L Q G c from rfl,hw]
    exact mixE (fun y => F (mon m y)) g E hE (fun π => weight_sum m r L Q c G π π.property F E (h π π.property)) ha
  · apply Real.sqrt_le_sqrt
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hδ _) (by norm_num))

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [Fintype K] [CharP K 3] in
lemma lcm_cost {I : Type} [DecidableEq I] (s : Finset I) (f : I → K[X]) (b : ℕ)
    (hm : ∀ i ∈ s, (f i).Monic) (hd : ∀ i ∈ s, (f i).natDegree ≤ b) :
    (s.lcm f).Monic ∧ (s.lcm f).natDegree ≤ s.card*b := by
  have hn : ∀ i ∈ s, f i ≠ 0 := fun i hi => (hm i hi).ne_zero
  have h := monic_normalize (lcm_ne_zero_iff.mpr hn)
  rw [Finset.normalize_lcm] at h
  refine ⟨h,?_⟩
  have hh : s.lcm f ∣ ∏ i ∈ s, f i := Finset.lcm_dvd (fun i hi => dvd_prod_of_mem f hi)
  apply (natDegree_le_of_dvd hh (prod_ne_zero_iff.mpr hn)).trans
  apply (natDegree_prod_le s f).trans
  simpa using sum_le_sum hd

lemma star_cost (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] (C : ℕ) :
    (Rank.star (K:=K) C).Monic ∧
      (Rank.star (K:=K) C).natDegree ≤ (C+1)*(Fintype.card K^C*(3*C)) := by
  let f (d : ℕ) := (univ : Finset (Vec K d)).lcm (fun c => Rank.mono d c ^ 3)
  have hf (d : ℕ) : (f d).Monic ∧ (f d).natDegree ≤ Fintype.card K^d*(3*d) := by
    simpa [f,Vec] using lcm_cost (univ : Finset (Vec K d)) (fun c => Rank.mono d c ^ 3)
      (3*d) (fun c _ => (Rank.monic_mono c).pow _) (fun c _ => by rw [natDegree_pow,Rank.deg_mono])
  have hh : ∀ d ∈ range (C+1), (f d).natDegree ≤ Fintype.card K^C*(3*C) := by
    intro d hd
    have hdc := Nat.le_of_lt_succ (mem_range.mp hd)
    exact (hf d).2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos hdc)
      (Nat.mul_le_mul_left 3 hdc))
  have ht := lcm_cost (range (C+1)) f _ (fun d _ => (hf d).1) hh
  rw [card_range] at ht
  exact ht

lemma exp_cost (C : ℕ) (hc : 224 ≤ C) : 10^51*(C+1)^2 ≤ 2^C := by
  induction C, hc using Nat.le_induction with
  | base => norm_num
  | succ C hc ih =>
    rw [pow_succ 2 C]
    have he : (C+1+1)^2 ≤ 2*(C+1)^2 := by nlinarith
    exact (Nat.mul_le_mul_left _ he).trans (by nlinarith)

structure Cut (q n C : ℕ) : Prop where
  hn : 10^95 ≤ n
  hc : 224 ≤ C
  hsq : 10^51*(C+1)^2 ≤ q^C
  hlo : q^C*q^C ≤ n
  hup : n ≤ q^(2*C+2)

lemma select_cut (q n : ℕ) (hq : 3 ≤ q) (hn : 10^95 ≤ n) (hl : q^448 ≤ n) :
    ∃ C : ℕ, Cut q n C := by
  let C := Nat.log q n / 2
  have ha := Nat.le_log_of_pow_le (by omega : 1 < q) hl
  have hc : 224 ≤ C := by unfold C; omega
  refine ⟨C,hn,hc,(exp_cost _ hc).trans (Nat.pow_le_pow_left (by omega) _),?_,?_⟩
  · rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega : 0 < q) (by unfold C; omega : C+C ≤ Nat.log q n)).trans
      (Nat.pow_log_le_self _ (by omega))
  · exact (Nat.lt_pow_succ_log_self (by omega : 1 < q) n).le.trans
      (Nat.pow_le_pow_right (by omega) (by unfold C; omega))


lemma Cut.size {q n C : ℕ} (hc : Cut q n C) : 10^51 * C ≤ n := by
  have h1 : 10^51*C ≤ 10^51*(C+1)^2 := Nat.mul_le_mul_left _ (by nlinarith)
  have h2 := hc.hsq
  have hp : 0 < q^C := (show 0 < 10^51*(C+1)^2 by positivity).trans_le h2
  exact h1.trans (h2.trans ((Nat.le_mul_of_pos_right _ hp).trans hc.hlo))

lemma Cut.star {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] {n C : ℕ}
    (hc : Cut (Fintype.card K) n C) :
    10^48 * (Rank.star (K:=K) C).natDegree ≤ n := by
  apply (Nat.mul_le_mul_left (10^48) (star_cost K C).2).trans
  calc
    _ = 10^48 * (C+1) * (3*C) * Fintype.card K^C := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((show 10^48 * (C+1) * (3*C) ≤ 10^51*(C+1)^2 by
      nlinarith).trans hc.hsq)).trans hc.hlo

def decay (n : ℕ) : ℝ := (n:ℝ)^(-(1/500 : ℝ))

lemma Cut.decays {q n C : ℕ} (h : Cut q n C) (hq : 1 < q) :
    (q:ℝ)^(-((C:ℝ)/240)) ≤ decay n := by
  have h₁ : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  have hn : 0 < n := by have := h.hn; omega
  have he : 224 ≤ (C:ℝ) := by exact_mod_cast h.hc
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n:ℝ))
    (by exact_mod_cast h.hup : (n:ℝ) ≤ (q:ℝ)^(2*C+2)) (show -(1/500 : ℝ) ≤ 0 by norm_num))
  rw [← Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le h₁
  push_cast
  linarith

lemma Cut.small {q n C : ℕ} (h : Cut q n C) (hq : 1 < q) :
    ((q:ℝ)^C)⁻¹ ≤ decay n := by
  have h₁ : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [Nat.cast_nonneg (α:=ℝ) C])).trans
    (h.decays hq)

lemma axis_inv (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] (C r : ℕ)
    (hr : 10*C ≤ r) :
    ((axis K r).card:ℝ)⁻¹ ≤ 2*(Fintype.card K:ℝ)^(-((C:ℝ)/120)) := by
  have ho : (Fintype.card K:ℝ)^r ≤ 2*((axis K r).card:ℝ) := by
    exact_mod_cast (show Fintype.card K ^ r ≤ 2 * (axis K r).card from Rank.omega_card r)
  have hp : (0:ℝ) < (axis K r).card := by exact_mod_cast axis_pos K r
  have hq : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  apply le_trans (b:=2*((Fintype.card K:ℝ)^r)⁻¹)
  · rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity),one_mul]
    exact ho
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    have hr' : 10*(C:ℝ) ≤ r := by exact_mod_cast hr
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def pref (q : ℕ) (c A : ℝ) : ℝ :=
  (2:ℝ)^14 + 32 + Real.sqrt (2*((4*(q:ℝ)+2)/c+A))

lemma pref_pos (q : ℕ) (c A : ℝ) : 0 < pref q c A := by
  unfold pref
  positivity

lemma decay_nonneg (n : ℕ) : 0 ≤ decay n := by unfold decay; positivity

lemma Cut.cost {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] {n C : ℕ}
    (h : Cut (Fintype.card K) n C) (r : ℕ) (hr : 10*C ≤ r)
    (c A : ℝ) (hc : 0 < c) (ha : 0 < A) :
    ((2:ℝ)^14+32)/(Fintype.card K : ℝ)^C +
        Real.sqrt (2*((eps K C + ((axis K r).card:ℝ)⁻¹)/c +
          A*(Fintype.card K:ℝ)^(atten n))) ≤
      pref (Fintype.card K) c A * decay n := by
  let q := (Fintype.card K:ℝ)
  let u := q^(-((C:ℝ)/120))
  let B := 2*((4*q+2)/c+A)
  have hq : (1:ℝ) ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α:=K)
  have hq' : 1 < Fintype.card K := Fintype.one_lt_card
  have hu : 0 < q := zero_lt_one.trans_le hq
  have ht : q^(atten n) ≤ u := by
    have hs : 10^51*(C:ℝ) ≤ n := by exact_mod_cast h.size
    apply Real.rpow_le_rpow_of_exponent_le hq
    unfold atten
    linarith
  have hr' : ((axis K r).card:ℝ)⁻¹ ≤ 2*u := axis_inv K C r hr
  have hb : 0 ≤ B := by unfold B; positivity
  have hvar : 2*((eps K C + ((axis K r).card:ℝ)⁻¹)/c + A*q^(atten n)) ≤ B*u := by
    refine le_trans (b:=2*((eps K C + 2*u)/c + A*u)) ?_ ?_
    · gcongr
    · change 2*((4*q*u + 2*u)/c + A*u) ≤ B*u
      unfold B
      exact le_of_eq (by ring)
  unfold pref
  rw [add_mul,div_eq_mul_inv]
  apply add_le_add (mul_le_mul_of_nonneg_left (h.small hq') (by positivity))
  apply (Real.sqrt_le_sqrt hvar).trans
  rw [Real.sqrt_mul hb]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold u
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le,
    show -((C:ℝ)/120) * (1/2) = -((C:ℝ)/240) by ring]
  exact h.decays hq'


lemma Cut.pow {q n C : ℕ} (h : Cut q n C) (hq : 1 < q) :
    1 ≤ (q:ℝ)^C ∧ ((q:ℝ)^C)^(2^15:ℕ) ≤ (q:ℝ)^(n/10^42) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  refine ⟨one_le_pow₀ hq',?_⟩
  rw [← pow_mul]
  have := h.size
  exact pow_le_pow_right₀ hq' (by omega)

lemma pick_axis (n m : ℕ) :
    ∃ r : ℕ, (r = n / 10^42 ∨ r = n / 10^42+1) ∧ ¬ 3 ∣ m+r := by
  by_cases h : 3 ∣ m + n/10^42
  · exact ⟨n/10^42 + 1,Or.inr rfl,by omega⟩
  exact ⟨n/10^42,Or.inl rfl,h⟩

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def Swept (K : Type) [Field K] [Fintype K] (n : ℕ) (c A : ℝ) : Prop :=
  ∀ (r N : ℕ) (h S : K[X]), (r = n / 10^42 ∨ r = n / 10^42+1) →
    h ≠ 0 → 10*h.natDegree ≤ n → S.Monic → 10^48 * S.natDegree ≤ 2*n →
    N ≤ n+r-1+3*S.natDegree → 3*S.natDegree + 3*width n r ≤ N →
    (((axis K r).filter (misses n r N h S c)).card:ℝ) / (axis K r).card ≤
      A * (Fintype.card K : ℝ)^(atten n)

lemma scale_row {m r : ℕ} (hm : 2*r < m) (hr : ¬ 3 ∣ m+r)
    {T : K[X]} (hT : T.Monic) (B : Vec K r → K[X])
    (hB : ∀ π ∈ axis K r, banded (B π) ∧ (B π).natDegree < m+r-1)
    (π : Vec K r) (hπ : π ∈ axis K r) (U : K[X]) (hu : Fibre.Good (m+r) U) :
    row (m + 3*T.natDegree+r-1) (T^3*U + B π) := by
  obtain ⟨h0,hN⟩ := ConicFiberFq.good_high (K:=K) (u:=U) hu hr
  have hs : (T^3*U).natDegree = 3*T.natDegree+(m+r-1) := by
    rw [natDegree_mul (pow_ne_zero 3 hT.ne_zero) h0,natDegree_pow,hN]
  have ⟨hb,hd⟩ := hB π hπ
  obtain ⟨hn,hdeg⟩ := GoodFibreFq.shifted_top (U:=T^3*U) (e:=B π) (by omega)
  refine ⟨hn, by omega, banded.add ?_ hb⟩
  obtain ⟨z,hz⟩ := Fibre.onto hm (Rank.monic_mono π) (Rank.deg_mono π) (mem_filter.mp hπ).2 U hu
  rw [← hz]
  unfold Fibre.out
  rw [← GoodFibreFq.der_cube_mul]
  exact derivative_banded _


lemma towerNumerics {n m t q r C : ℕ}
    (hn : 10^95 ≤ n) (hc : 10^51*C ≤ n)
    (hr : r = n/10^42 ∨ r = n/10^42+1)
    (hm : m ≤ n) (hm' : 10^48*n ≤ 10^48*m + 4*n)
    (_ht : 10^48*t ≤ n) (hq : 10^48*q ≤ n) :
    10*C ≤ r ∧ 2*r < m ∧ 100*r ≤ m ∧
    m+3*t+r-1 ≤ n+r-1+3*(t+q) ∧
    3*(t+q)+3*width n r ≤ m+3*t+r-1 ∧ 1 ≤ width n r ∧
    3*q+3*width n r+60*C ≤ m+r-1 := by
  unfold width
  omega


set_option maxHeartbeats 120000 in
theorem tower {n m r C : ℕ} {c A : ℝ}
    (hc : 0 < c) (ha : 0 < A) (hs : Swept K n c A)
    (cut : Cut (Fintype.card K) n C)
    (hr : r = n/10^42 ∨ r = n/10^42+1) (h3 : ¬ 3 ∣ m+r)
    (hm : m ≤ n) (hm' : 10^48*n ≤ 10^48*m + 4*n)
    (T h : K[X]) (hT : T.Monic) (ht : 10^48*T.natDegree ≤ n)
    (hh : h ≠ 0) (hd : 10*h.natDegree ≤ n)
    (B : Vec K r → K[X]) (hB : ∀ π ∈ axis K r, banded (B π) ∧ (B π).natDegree < m+r-1)
    (F : K[X] → ℝ) (hf : ∀ y : Vec K m, |F (mon m y)| ≤ 1)
    (hp : ∀ π ∈ axis K r, ∀ y : Vec K m,
      let U := T^3 * derivative (mon r π * mon m y) + B π
      let N := m+3*T.natDegree+r-1
      sh r h π ≠ 0 → row N U → okPair n N U (U + sh r h π) →
      |projected m r F π (mon m y)| ≤ ((2:ℝ)^14 + 32)/(Fintype.card K:ℝ)^C) :
    |𝔼 y : Vec K m, F (mon m y)| ≤ pref (Fintype.card K) c A * decay n := by
  let Q : K[X] := Rank.star C
  let N := m+3*T.natDegree+r-1
  have hq : Q.Monic := (star_cost K C).1
  have hsq : 10^48*Q.natDegree ≤ n := cut.star
  have hdq : (T*Q).natDegree = T.natDegree + Q.natDegree := natDegree_mul hT.ne_zero hq.ne_zero
  obtain ⟨hcr,hmr,hml,hupp,hlow,hk,hwid⟩ := towerNumerics
    cut.hn cut.size hr hm hm' ht hsq
  have hw := scale_row hmr h3 hT B hB
  have hh' := hs r N h (T*Q) hr hh hd (hT.mul hq) (by rw [hdq]; exact (Nat.mul_add _ _ _).trans_le ((Nat.add_le_add ht hsq).trans (by rw [two_mul])))
    (by rw [hdq]; exact hupp) (by rw [hdq]; exact hlow)
  have ht' := miss_bound n m r N (60*C) T h Q B c hk hwid hw
  have hδ := (div_le_div_of_nonneg_right ht' (show (0:ℝ) ≤ ((axis K r).card:ℝ) from Nat.cast_nonneg _)).trans hh'
  apply le_trans _ (cut.cost _ hcr c A hc ha)
  apply glue m r (60*C) Q c (eps K C) (A*(Fintype.card K:ℝ)^(atten n)) (((2:ℝ)^14+32)/(Fintype.card K:ℝ)^C) hc (by unfold eps; positivity)
    (by positivity) hmr (rank_bound m r C (by have := cut.hc;omega) hcr hml)
    (good n r N T h B) hδ F hf
  intro π hπ y hy
  exact hp π hπ y hy.1 (hw π hπ _ (CH.origin_adm m r π y)) hy.2

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

lemma mu_abs (μ : K[X] → ℤ) (hm : GoodFibreFq.IsMu μ) (f : K[X]) :
    |(μ f:ℝ)| ≤ 1 := by rw [GoodFibreFq.mu_eq μ hm]; exact GoodFibreFq.mu_abs f

lemma mu_product (μ : K[X] → ℤ) (hm : GoodFibreFq.IsMu μ) (f g : K[X]) :
    |(μ f:ℝ) * μ g| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mu_abs μ hm g)).trans (mu_abs μ hm f)

lemma sh_deg {r : ℕ} (P : K[X]) (π : Vec K r) : (sh r P π).natDegree ≤ r + P.natDegree := by
  unfold sh
  have hd : (mon r π).natDegree = r := Rank.deg_mono π
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (by rw [hd])))

lemma mono_ap {d m n : ℕ} {D R : K[X]} (hd : D.Monic) (hD : D.natDegree = d)
    (hm : m + 3*d = n) (hR : R = 0 ∨ R.natDegree < 3*d) (hn : 0 < n) (y : Vec K m) :
    (D^3 * mon m y + R).Monic ∧ (D^3 * mon m y + R).natDegree = n := by
  have hy : (mon m y).Monic := Rank.monic_mono y
  have hyd : (mon m y).natDegree = m := Rank.deg_mono y
  have hf : (D^3 * mon m y).natDegree = n := by
    rw [natDegree_mul (pow_ne_zero 3 hd.ne_zero) hy.ne_zero,natDegree_pow,hD,hyd]
    omega
  have hr : R.natDegree < (D^3 * mon m y).natDegree := by
    rcases hR with h|h
    · rw [h,natDegree_zero,hf];exact hn
    omega
  exact ⟨((hd.pow 3).mul hy).add_of_left (degree_lt_degree hr),
    (natDegree_add_eq_left_of_natDegree_lt hr).trans hf⟩

lemma mono_row {r n : ℕ} (π : Vec K r) (f : K[X]) (hf : f.Monic) (hfn : f.natDegree = n) :
    ConicFiberFq.Good (n+r) (derivative (mon r π * f)) := by
  obtain ⟨c,hc⟩ := EQ.monic_pair.mpr ⟨hf,hfn⟩
  rw [← hc]
  exact ConicFiberFq.good_out (Rank.monic_mono π) (Rank.deg_mono π) c


lemma innerAP {n C : ℕ} {c A : ℝ} (hc : 0<c) (ha : 0<A) (hs : Swept K n c A)
    (cut : Cut (Fintype.card K) n C)
    (μ : K[X] → ℤ) (hμ : GoodFibreFq.IsMu μ) (h : K[X]) (hh : h ≠ 0) (hd : 100*h.natDegree ≤ 8*n)
    (D R : K[X]) (hD : D.Monic) (hdeg : 10^48*D.natDegree ≤ n)
    (hR : R=0 ∨ R.natDegree < 3*D.natDegree) :
    |𝔼 y : Vec K (n-3*D.natDegree), (μ (D^3 * mon _ y + R) : ℝ) * (μ (D^3 * mon _ y + R + h):ℝ)| ≤
      pref (Fintype.card K) c A * decay n := by
  let m := n-3*D.natDegree
  have hn := cut.hn
  have hnm : m+3*D.natDegree=n := by unfold m; omega
  obtain ⟨r,hr,h3⟩ := pick_axis n m
  have h3' : ¬3 ∣ n+r := by omega
  let F : K[X] → ℝ := fun G => μ (D^3*G+R) * (μ (D^3*G+R+h):ℝ)
  have hrd : R.natDegree ≤ 3*D.natDegree := by
    rcases hR with ht|ht
    · simp [ht]
    exact ht.le
  have hms : 10^48*n ≤ 10^48*m+4*n := by omega
  have hb (π : Vec K r) (_ : π ∈ axis K r) : banded (sh r R π) ∧ (sh r R π).natDegree < m+r-1 :=
      ⟨derivative_banded _,(sh_deg R π).trans_lt (by omega)⟩
  refine tower hc ha hs cut hr h3 (by omega) hms D h hD hdeg hh (by omega) (sh r R) hb F
      (fun _ => mu_product μ hμ _ _) ?_
  intro π _ y U N he _ hp
  let f := D^3*mon m y+R
  obtain ⟨hf,hfn⟩ := mono_ap hD rfl hnm hR (by omega) y
  have hfU : derivative (mon r π * f) = U := by
    unfold f U sh
    rw [mul_add,map_add, mul_left_comm (mon r π) (D^3), GoodFibreFq.der_cube_mul]
  have hN : N = n+r-1 := by unfold N; omega
  rw [hN] at hp
  obtain ⟨hw,hW⟩ := cut.pow Fintype.one_lt_card
  have hu : ConicFiberFq.Good (n+r) U := by rw [←hfU]; exact mono_row π f hf hfn
  have hq := GoodFibreFq.ordinary_pair (GoodFibreFq.mkBudget hn hr) hw hW μ hμ
    (π:=mon r π) (h:=h) (U:=U) (f:=f)
    (Rank.monic_mono π) (Rank.deg_mono π) hD (by omega) hf hfn hfU hd he h3'
    hu ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩ (m:=(m-2*r+2)/3) (by omega)
  have eq (x : K[X]) : D^3*(mon m y + mon r π ^ 2*x^3)+R =
                          f + mon r π^2*(D*x)^3 := by unfold f; ring
  unfold projected F
  simp_rw [eq]
  exact hq

end CMain
end
end

section
noncomputable section
namespace CMain.Peel
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def slice (mu : K[X] → ℤ) (A F : K[X]) : ℝ :=
  if A ^ 2 ∣ F then (mu (F / A ^ 2):ℝ) else 0

def tr (mu : K[X] → ℤ) (L : ℕ) (F : K[X]) : ℝ :=
  ∑ A ∈ CubeProof.box L, slice mu A F

private def hits (n L : ℕ) (F : K[X]) : ℝ :=
  ∑ A ∈ CubeProof.box (n/2), if L < A.natDegree ∧ A ^ 2 ∣ F then (1:ℝ) else 0

private lemma hits_pos (n L : ℕ) (F : K[X]) : 0 ≤ hits n L F :=
  sum_nonneg fun _ _ => by split <;> norm_num

section
variable (mu lam : K[X] → ℤ)
variable (hmu : (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))))
include hmu

private lemma scalar {n : ℕ} (L : ℕ) (F : K[X]) (hF : F ≠ 0) (hn : F.natDegree = n) :
    |(lam F : ℝ)| = 1 ∧ |tr mu L F| ≤ 1 ∧ |(lam F:ℝ) - tr mu L F| ≤ hits n L F := by
  have hlam : |(lam F:ℝ)| = 1 := by
    rw [((hmu F).2 hF).2.2]
    simp [abs_pow]
  obtain ⟨a,hm,ha,hs⟩ := CubeProof.sq_extract hF
  have he : a^2 * (F/a^2) = F := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hm.ne_zero) ha
  have ht : F/a^2 ≠ 0 := ne_zero_of_dvd_ne_zero hF ⟨a^2,by rw [mul_comm,he]⟩
  have hz (b : K[X]) (hb : b ∈ CubeProof.box L) (hne : b ≠ a) : slice mu b F = 0 := by
    have hm' := (CubeProof.mem_box.mp hb).1
    unfold slice
    split
    · rename_i hd
      have he' : b^2 * (F/b^2) = F := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hm'.ne_zero) hd
      have ht' : F/b^2 ≠ 0 := ne_zero_of_dvd_ne_zero hF ⟨b^2,by rw [mul_comm,he']⟩
      rw [((hmu _).2 ht').2.1 ?_,Int.cast_zero]
      intro hs'
      have hba : b ∣ a := CubeProof.sq_forces_dvd hm.ne_zero hs (by rw [he]; exact hd)
      have hab : a ∣ b := CubeProof.sq_forces_dvd hm'.ne_zero hs' (by rw [he']; exact ha)
      exact hne (eq_of_monic_of_associated hm' hm (associated_of_dvd_dvd hba hab))
    · rfl
  refine ⟨hlam, ?_⟩
  by_cases h : a.natDegree ≤ L
  · have hc : tr mu L F = lam F := by
      unfold tr
      rw [sum_eq_single_of_mem a (CubeProof.mem_box.mpr ⟨hm,h⟩) hz]
      unfold slice
      rw [ite_eq_left ha, ((hmu _).2 ht).1 hs, ((hmu _).2 hF).2.2]
      rw [← CubeProof.sign_sq hm.ne_zero ht,he]
    rw [hc,hlam,sub_self,abs_zero]
    exact ⟨le_rfl,hits_pos _ _ _⟩
  · have hc : tr mu L F = 0 := by
      apply sum_eq_zero
      exact fun b hb => hz b hb (fun e => h (CubeProof.mem_box.mp (e ▸ hb)).2)
    rw [hc,sub_zero,hlam,abs_zero]
    refine ⟨zero_le_one, ?_⟩
    have hd := natDegree_le_of_dvd ha hF
    rw [natDegree_pow, hn] at hd
    have hmem : a ∈ CubeProof.box (n/2) := CubeProof.mem_box.mpr ⟨hm, by omega⟩
    unfold hits
    apply le_trans _ (single_le_sum (fun i _ => by split <;> norm_num) hmem)
    rw [ite_eq_left ⟨not_le.mp h,ha⟩]

private lemma pair_err {n : ℕ} (L : ℕ) (F G : K[X]) (hf : F ≠ 0) (hg : G ≠ 0)
    (hf' : F.natDegree = n) (hg' : G.natDegree = n) :
    |(lam F:ℝ)*(lam G:ℝ) - tr mu L F * tr mu L G| ≤ hits n L F + hits n L G := by
  obtain ⟨_,ht,h1⟩ := scalar mu lam hmu L F hf hf'
  obtain ⟨hl,_,h2⟩ := scalar mu lam hmu L G hg hg'
  rw [show (lam F:ℝ)*(lam G:ℝ) - tr mu L F * tr mu L G =
     ((lam F:ℝ) - tr mu L F)*(lam G:ℝ) + tr mu L F*((lam G:ℝ) - tr mu L G) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,hl,mul_one]
  exact add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) ht).trans h2)

end

omit [DecidableEq K] in
private lemma coverage (n L d : ℕ) (A h : K[X]) (ha : A.Monic) (hd : A.natDegree = d) :
    (∑ c : Fin n → K, if L < A.natDegree ∧ A^2 ∣ mon n c + h then (1:ℝ) else 0) ≤
      if L < d then (Fintype.card K:ℝ)^(n-2*d) else 0 := by
  by_cases ht : L < d
  swap
  · simp [hd,ht]
  have hg := EQ.Rank.congr_count n (2*d) (A^2) (ha.pow 2) (by rw [natDegree_pow,hd])
    (X^n+h) 1 isCoprime_one_right
  let f (c : Fin n → K) := A^2 ∣ X^n+h+1*EQ.poly n c
  have hc : (∑ c : Fin n → K, if f c then (1:ℝ) else 0) ≤ (Fintype.card K:ℝ)^(n-2*d) := by
    rw [sum_boole]
    exact_mod_cast hg
  rw [ite_eq_left ht]
  refine le_trans (le_of_eq ?_) hc
  apply sum_congr rfl
  intro c _
  simp only [hd, ht, true_and, f, one_mul, mon]
  rw [add_right_comm]
  rfl

private lemma power_tail (q : ℝ) (hq : 2 ≤ q) (n L : ℕ) (hL : 10*L ≤ n) :
    (∑ d ∈ range (n/2+1), q^d * (if L < d then q^(n-2*d) else 0)) ≤
      q^n * (q^L)⁻¹ := by
  have h0 : 0 < q := by linarith
  have ht : L+1 ≤ n/2+1 := by omega
  let v := fun d : ℕ => q^n * (q^d)⁻¹
  have hv (d : ℕ) : 0 ≤ v d := by unfold v; positivity
  have hs : (∑ d ∈ range (n/2+1), q^d * (if L < d then q^(n-2*d) else 0)) =
      ∑ d ∈ Ico (L+1) (n/2+1), v d := by
    rw [show Ico (L+1) (n/2+1) = (range (n/2+1)).filter (fun d => L < d) from by
      ext d; simp only [mem_Ico,mem_filter,mem_range]; omega]
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases h : L < d
    · simp only [ite_eq_left h,v]
      rw [← pow_add]
      have hd' := mem_range.mp hd
      rw [← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ h0.ne'), ← pow_add,
        show d + (n-2*d) + d = n by omega]
    · simp [h]
  rw [hs]
  have he (d : ℕ) (hd : d ∈ Ico (L+1) (n/2+1)) :
      v d ≤ -v d - -v (d-1) := by
    have he : v (d-1) = q * v d := by
      have hd0 := (mem_Ico.mp hd).1
      unfold v
      have hpow : q^d = q^(d-1)*q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]
      field_simp
    rw [he]
    nlinarith [hv d]
  apply (sum_le_sum he).trans
  have htel (k : ℕ) (hk : L+1 ≤ k) :
      (∑ d ∈ Ico (L+1) k, (-v d - -v (d-1))) = v L - v (k-1) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ih,Nat.add_sub_cancel]
      ring
  rw [htel _ ht]
  exact sub_le_self _ (hv _)

private lemma hits_sum (n L : ℕ) (h : K[X]) (hL : 10*L ≤ n) :
    (∑ c : Fin n → K, hits n L (mon n c + h)) ≤
      (Fintype.card K:ℝ)^n * ((Fintype.card K:ℝ)^L)⁻¹ := by
  have hq : (2:ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  unfold hits
  rw [sum_comm, CubeProof.box_sum]
  apply le_trans _ (power_tail _ hq n L hL)
  apply sum_le_sum
  intro d _
  calc
    _ ≤ ∑ _c : Fin d → K, if L < d then (Fintype.card K:ℝ)^(n-2*d) else 0 :=
      sum_le_sum fun c _ => coverage n L d _ h (CubeProof.mono_monic d c) (CubeProof.mono_deg d c)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

theorem tail (mu lam : K[X] → ℤ)
    (hmu : (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))))
    (n L : ℕ) (h : K[X]) (hL : 10*L ≤ n) (hh : h.natDegree < n) :
    |(Fintype.card K:ℝ) ^ (-(n:ℤ)) * ∑ c : Fin n → K,
      ((lam (mon n c):ℝ)*(lam (mon n c+h):ℝ) - tr mu L (mon n c)*tr mu L (mon n c+h))| ≤
       8*(Fintype.card K : ℝ) ^ (-(L:ℤ)) := by
  let q := (Fintype.card K:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have h1 := hits_sum n L (0:K[X]) hL
  simp only [add_zero] at h1
  have hu : (∑ c : Fin n → K,
      |(lam (mon n c):ℝ)*(lam (mon n c+h):ℝ) - tr mu L (mon n c)*tr mu L (mon n c+h)|)
      ≤ q^n * (q^L)⁻¹ + q^n * (q^L)⁻¹ := by
    apply le_trans _ (add_le_add h1 (hits_sum n L h hL))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro c _
    have hf : (mon n c).natDegree = n := CubeProof.mono_deg n c
    have hg : (mon n c+h).natDegree = n :=
      (natDegree_add_eq_left_of_natDegree_lt (hh.trans_eq hf.symm)).trans hf
    have hg0 : mon n c + h ≠ 0 := by
      intro he
      rw [he, natDegree_zero] at hg
      omega
    exact pair_err mu lam hmu _ _ _ (CubeProof.mono_monic n c).ne_zero hg0 hf hg
  rw [abs_mul,zpow_neg,zpow_natCast,zpow_neg,zpow_natCast,
    abs_of_nonneg (by positivity : 0 ≤ (q^n)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hu)
    (show 0 ≤ (q^n)⁻¹ by positivity)).trans
  change _ ≤ 8*(q^L)⁻¹
  rw [mul_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq.ne'),one_mul]
  linarith [show 0 < (q^L)⁻¹ by positivity]

end CMain.Peel
end
end

section
noncomputable section
namespace CMain.Peel
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma find_shift {I J : K[X]} (hJ : J.Monic) (hcp : IsCoprime I J) (t : K[X]) :
    ∃ α : K[X], J ^ 2 ∣ I ^ 2 * α + t ∧ (α = 0 ∨ α.natDegree < 2*J.natDegree) := by
  obtain ⟨u,v,h⟩ : IsCoprime (I^2) (J^2) := hcp.pow
  let a := -(u*t)
  let α := Polynomial.modByMonic a (J^2)
  refine ⟨α,?_,?_⟩
  · have he : α + J^2 * (a /ₘ J^2) = a := modByMonic_add_div a _
    refine ⟨v*t - I^2*(a /ₘ J^2), ?_⟩
    calc
      _ = I^2*(α + J^2*(a /ₘ J^2)) + (u*I^2 + v*J^2)*t - I^2*J^2*(a /ₘ J^2) := by
        rw [h]
        ring
      _ = _ := by rw [he]; unfold a; ring
  · by_cases hα : α = 0
    · exact Or.inl hα
    right
    have hs : α.degree < (J^2).degree := degree_modByMonic_lt a (hJ.pow _)
    rw [degree_eq_natDegree hα, degree_eq_natDegree (pow_ne_zero _ hJ.ne_zero), natDegree_pow] at hs
    exact_mod_cast hs

omit [Fintype K] in
lemma lcm_degree {A B : K[X]} (ha : A.Monic) (hb : B.Monic) :
    (A * (B / GCDMonoid.gcd A B)).natDegree = (GCDMonoid.lcm A B).natDegree ∧
    (GCDMonoid.lcm A B).natDegree ≤ A.natDegree + B.natDegree := by
  let g := GCDMonoid.gcd A B
  have hg : g.Monic := CubeProof.gcd_monic ha.ne_zero _
  have hm := CubeProof.monic_div hb hg (gcd_dvd_right _ _)
  have hdb := natDegree_mul hg.ne_zero hm.ne_zero
  rw [EuclideanDomain.mul_div_cancel' hg.ne_zero (gcd_dvd_right _ _)] at hdb
  have hn := mul_ne_zero ha.ne_zero hb.ne_zero
  have has : Associated (g * GCDMonoid.lcm A B) (A * B) := gcd_mul_lcm _ _
  have hnl := has.ne_zero_iff.mpr hn
  have he := le_antisymm (natDegree_le_of_dvd has.dvd hn)
    (natDegree_le_of_dvd has.symm.dvd hnl)
  rw [natDegree_mul hg.ne_zero (right_ne_zero_of_mul hnl),
    natDegree_mul ha.ne_zero hb.ne_zero] at he
  rw [natDegree_mul ha.ne_zero hm.ne_zero]
  omega

lemma sum_class (n k : ℕ) (D a : K[X]) (hm : D.Monic)
    (hkn : D.natDegree + k = n) (hd : a.natDegree < n) (f : K[X] → ℝ) :
    (∑ c ∈ univ.filter (fun c : Fin n → K => D ∣ mon n c - a), f (mon n c)) =
    ∑ c : Fin k → K, f (D * mon k c + a) := by
  let T := univ.image (mon (K := K) n)
  have htm (x : K[X]) : x ∈ T ↔ x.Monic ∧ x.natDegree = n := by
    constructor
    · intro hx
      obtain ⟨c,_,rfl⟩ := mem_image.mp hx
      exact ⟨CubeProof.mono_monic n c,CubeProof.mono_deg n c⟩
    · rintro ⟨hx,rfl⟩
      exact mem_image.mpr ⟨_,mem_univ _,CubeProof.mono_spec hx⟩
  have him : (∑ x ∈ T.filter (fun x => D ∣ x - a), f x) =
      ∑ c ∈ univ.filter (fun c : Fin n → K => D ∣ mon n c - a), f (mon n c) := by
    unfold T
    rw [filter_image]
    exact sum_image (g := mon n) (fun _ _ _ _ he => CubeProof.mono_inj n he)
  rw [← him]
  symm
  refine sum_bij (fun c _ => D * mon k c + a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    have hw : (mon k c).Monic := CubeProof.mono_monic _ _
    have he : (D * mon k c).natDegree = n := by
      rw [natDegree_mul hm.ne_zero hw.ne_zero, show (mon k c).natDegree = k from CubeProof.mono_deg k c,hkn]
    have hlt : a.degree < (D * mon k c).degree := degree_lt_degree (hd.trans_eq he.symm)
    refine mem_filter.mpr ⟨(htm _).mpr ⟨(hm.mul hw).add_of_left hlt,?_⟩,?_⟩
    · exact (natDegree_add_eq_left_of_degree_lt hlt).trans he
    · rw [add_sub_cancel_right]
      exact dvd_mul_right _ _
  · intro c _ d _ he
    exact CubeProof.mono_inj k (mul_left_cancel₀ hm.ne_zero (add_right_cancel he))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hxm,hxd⟩ := (htm x).mp h₁
    have hlt := degree_lt_degree (hd.trans_eq hxd.symm)
    have hvm := CubeProof.monic_div (hxm.sub_of_left hlt) hm h₂
    have he := EuclideanDomain.mul_div_cancel' hm.ne_zero h₂
    have hdeg := natDegree_mul hm.ne_zero hvm.ne_zero
    rw [he,natDegree_sub_eq_left_of_natDegree_lt (hd.trans_eq hxd.symm),hxd] at hdeg
    have hd' : ((x-a)/D).natDegree = k := by omega
    have hrep : ∃ c : Fin k → K, mon k c = (x-a)/D := by
      rw [← hd']
      exact ⟨_, CubeProof.mono_spec hvm⟩
    obtain ⟨c,hc⟩ := hrep
    exact ⟨c,mem_univ _,by rw [hc,he,sub_add_cancel]⟩

end CMain.Peel
end

noncomputable section
namespace CMain.Peel
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma slice_of_mul (mu : K[X] → ℤ) {A : K[X]} (ha : A ≠ 0) (x : K[X]) :
    slice mu A (A ^ 2 * x) = (mu x : ℝ) := by
  unfold slice
  rw [ite_eq_left (dvd_mul_right _ _)]
  congr 2
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  exact EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 ha) (dvd_mul_right _ _)

lemma pair_eq (mu : K[X] → ℤ) (n k : ℕ) (A B g I J h α β : K[X])
    (ha : A.Monic) (hb : B.Monic) (hg : g.Monic) (hj : J.Monic)
    (hga : g*I = A) (hgb : g*J = B) (hcp : IsCoprime I J)
    (hbase : A^2*α+h = B^2*β) (hk : 2*(A*J).natDegree + k = n)
    (hsm : α = 0 ∨ α.natDegree < 2*J.natDegree) (hn : 0 < n) :
    (∑ c : Fin n → K, slice mu A (mon n c) * slice mu B (mon n c+h)) =
    ∑ c : Fin k → K, (mu (J^2*mon k c+α):ℝ) * (mu (I^2*mon k c+β):ℝ) := by
  let D := (A*J)^2
  let a := A^2*α
  have hD : D.Monic := (ha.mul hj).pow 2
  have hk' : D.natDegree+k=n := by unfold D; rw [natDegree_pow,hk]
  have hd : a.natDegree<n := by
    rcases hsm with h | h
    · simp [a,h,hn]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow]
    rw [natDegree_mul ha.ne_zero hj.ne_zero] at hk
    omega
  have hsupport (F : K[X]) (haF : A^2 ∣ F) (hbF : B^2 ∣ F+h) : D ∣ F-a := by
    obtain ⟨P,hP⟩ := haF
    have hh : B^2 ∣ A^2*(P-α) := by
      rw [mul_sub,← hP,show F - A^2*α = (F+h)-(A^2*α+h) by ring,hbase]
      exact dvd_sub hbF (dvd_mul_right _ _)
    rw [← hgb,← hga,mul_pow,mul_pow,mul_assoc] at hh
    have hc : IsCoprime (J^2) (I^2) := hcp.symm.pow
    have hjp := hc.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero 2 hg.ne_zero)).mp hh)
    unfold D a
    rw [hP, ← mul_sub, mul_pow]
    exact mul_dvd_mul_left _ hjp
  let f := fun F : K[X] => slice mu A F * slice mu B (F+h)
  calc
    _ = ∑ c ∈ univ.filter (fun c : Fin n → K => D ∣ mon n c-a), f (mon n c) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hbad
      have hnot : ¬ D ∣ mon n c-a := fun he => hbad (mem_filter.mpr ⟨hc,he⟩)
      by_cases hA : A^2 ∣ mon n c
      · have hB : ¬ B^2 ∣ mon n c+h := fun hB => hnot (hsupport _ hA hB)
        simp [f,slice,hB]
      · simp [f,slice,hA]
    _ = ∑ c : Fin k → K, f (D * mon k c+a) := sum_class n k D a hD hk' hd f
    _ = _ := by
      apply sum_congr rfl
      intro c _
      have hmul : A*J = B*I := by rw [← hga,← hgb];ring
      have he₁ : D*mon k c+a = A^2*(J^2*mon k c+α) := by unfold D a;ring
      have he₂ : D*mon k c+a+h = B^2*(I^2*mon k c+β) := by
        unfold D a
        rw [add_assoc,hbase,hmul]
        ring
      change slice mu A (D*mon k c+a) * slice mu B (D*mon k c+a+h) = _
      rw [he₂,he₁,slice_of_mul mu ha.ne_zero,slice_of_mul mu hb.ne_zero]

end CMain.Peel
end

noncomputable section
namespace CMain.Peel
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma one_pair (mu : K[X] → ℤ) (n : ℕ) (h : K[X]) (E : ℝ) (hE : 0 ≤ E)
    (hn : 0 < n) (A B : K[X]) (ha : A.Monic) (hb : B.Monic)
    (hab : 2 * (A.natDegree + B.natDegree) ≤ n)
    (he :
      let g := GCDMonoid.gcd A B
      let I := A/g
      let J := B/g
      let k := n-2*(GCDMonoid.lcm A B).natDegree
      g^2 ∣ h → ∀ α : K[X], J^2 ∣ I^2*α+h/g^2 → (α=0 ∨ α.natDegree < 2*J.natDegree) →
      let β := (I^2*α+h/g^2)/J^2
      |(Fintype.card K:ℝ)^(-(k:ℤ)) * ∑ c : Fin k → K, (mu (J^2*mon k c+α):ℝ)*(mu (I^2*mon k c+β):ℝ)| ≤ E) :
    |(Fintype.card K:ℝ)^(-(n:ℤ)) * ∑ c : Fin n → K,
      slice mu A (mon n c) * slice mu B (mon n c+h)| ≤
    (Fintype.card K:ℝ)^(-(2*(GCDMonoid.lcm A B).natDegree:ℤ))*E := by
  let g := GCDMonoid.gcd A B
  let I := A/g
  let J := B/g
  let d := (GCDMonoid.lcm A B).natDegree
  let k := n-2*d
  have hg : g.Monic := CubeProof.gcd_monic ha.ne_zero _
  have hdA : g ∣ A := gcd_dvd_left _ _
  have hdB : g ∣ B := gcd_dvd_right _ _
  have hj : J.Monic := CubeProof.monic_div hb hg hdB
  have hga : g*I = A := EuclideanDomain.mul_div_cancel' hg.ne_zero hdA
  have hgb : g*J = B := EuclideanDomain.mul_div_cancel' hg.ne_zero hdB
  have hcp : IsCoprime I J := isCoprime_div_gcd_div_gcd (p := A) hb.ne_zero
  by_cases hh : g^2 ∣ h
  · obtain ⟨α,hd,hsm⟩ := find_shift hj hcp (h/g^2)
    let β := (I^2*α+h/g^2)/J^2
    have hbase : A^2*α+h = B^2*β := by
      rw [←hga,←hgb,mul_pow,mul_pow,mul_assoc,mul_assoc,
        show J^2*β = I^2*α+h/g^2 from EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hj.ne_zero) hd,
        mul_add,EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hg.ne_zero) hh]
    obtain ⟨h₁,h₂⟩ := lcm_degree ha hb
    have hdk : 2*d + k = n := by unfold k d;omega
    have hdk' : 2*(A*J).natDegree + k = n := by rw [show (A*J).natDegree = d from h₁,hdk]
    have hp : (Fintype.card K:ℝ)^(-(n:ℤ)) =
        (Fintype.card K:ℝ)^(-(2*d:ℤ)) * (Fintype.card K:ℝ)^(-(k:ℤ)) := by
      rw [← zpow_add₀ (by positivity)]
      congr 1
      omega
    rw [pair_eq mu n k A B g I J h α β ha hb hg hj hga hgb hcp hbase hdk' hsm hn,
      hp,mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ (Fintype.card K:ℝ)^(-(2*d:ℤ)) by positivity)]
    exact mul_le_mul_of_nonneg_left (he hh α hd hsm) (by positivity)
  · have hz (c : Fin n → K) : slice mu A (mon n c) * slice mu B (mon n c+h) = 0 := by
      by_cases hA : A^2 ∣ mon n c
      · have hB : ¬ B^2 ∣ mon n c+h := by
          intro hB
          have ha' := (pow_dvd_pow_of_dvd hdA 2).trans hA
          have hb' := (pow_dvd_pow_of_dvd hdB 2).trans hB
          apply hh
          simpa using dvd_sub hb' ha'
        simp [slice,hB]
      · simp [slice,hA]
    rw [sum_eq_zero (fun c _ => hz c),mul_zero,abs_zero]
    positivity

end CMain.Peel
end

noncomputable section
namespace CMain.Peel
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma lcm_sum (K : Type) [Field K] [Fintype K] [DecidableEq K] (L : ℕ) :
    (∑ x ∈ (CubeProof.box (K := K) L) ×ˢ CubeProof.box L,
      (Fintype.card K:ℝ) ^ (-(2*(GCDMonoid.lcm x.1 x.2).natDegree:ℤ))) ≤ 8 := by
  have hh : (2:ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hq : (1:ℝ)/2 ≤ 1-(Fintype.card K:ℝ)⁻¹ := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hh
    rw [one_div] at h
    linarith
  refine le_trans ?_ (show (1 - (Fintype.card K:ℝ)⁻¹)^(-3:ℤ) ≤ 8 from ?_)
  · refine le_trans (le_of_eq ?_) (CubeProof.lcm_bound (K := K) L)
    rw [sum_product]
    simp_rw [CubeProof.box_sum]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  · rw [zpow_neg, zpow_ofNat]
    apply le_trans (inv_anti₀ (by norm_num : (0:ℝ) < (1/2)^3) (pow_le_pow_left₀ (by norm_num) hq 3))
    norm_num

end CMain.Peel
end

noncomputable section
namespace CMain.Peel
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma tr_est (mu : K[X] → ℤ) (n L : ℕ) (h : K[X]) (E : ℝ) (hE : 0 ≤ E)
    (hL : 10*L ≤ n) (hn : 0 < n)
    (hb : ∀ A B : K[X], A.Monic → B.Monic → A.natDegree ≤ L → B.natDegree ≤ L →
      let g := GCDMonoid.gcd A B
      let I := A/g
      let J := B/g
      let k := n-2*(GCDMonoid.lcm A B).natDegree
      g^2 ∣ h → ∀ α : K[X], J^2 ∣ I^2*α+h/g^2 → (α=0 ∨ α.natDegree < 2*J.natDegree) →
      let β := (I^2*α+h/g^2)/J^2
      |(Fintype.card K:ℝ)^(-(k:ℤ)) * ∑ c : Fin k → K, (mu (J^2*mon k c+α):ℝ)*(mu (I^2*mon k c+β):ℝ)| ≤ E) :
    |(Fintype.card K:ℝ)^(-(n:ℤ)) * ∑ c : Fin n → K,
      tr mu L (mon n c) * tr mu L (mon n c+h)| ≤ 8*E := by
  let S := CubeProof.box (K := K) L
  let w := fun x : K[X] × K[X] =>
    (Fintype.card K:ℝ) ^ (-(2*(GCDMonoid.lcm x.1 x.2).natDegree:ℤ))
  have he (F : K[X]) : tr mu L F * tr mu L (F+h) =
      ∑ x ∈ S ×ˢ S, slice mu x.1 F * slice mu x.2 (F+h) := by
    unfold tr S
    rw [sum_product,sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans (b := ∑ x ∈ S ×ˢ S, w x * E) ?_ ?_
  · apply sum_le_sum
    rintro ⟨A,B⟩ hx
    obtain ⟨ha,hb'⟩ := mem_product.mp hx
    obtain ⟨hA,hA'⟩ := CubeProof.mem_box.mp ha
    obtain ⟨hB,hB'⟩ := CubeProof.mem_box.mp hb'
    change A.natDegree ≤ L at hA'
    change B.natDegree ≤ L at hB'
    exact one_pair mu n h E hE hn A B hA hB (by omega) (hb A B hA hB hA' hB')
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lcm_sum K L) hE

end CMain.Peel
end

noncomputable section
namespace CMain
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

theorem peelSum {K : Type} [Field K] [Fintype K] [DecidableEq K] (mu lam : K[X] → ℤ)
    (hmu : ∀ f : K[X],
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)))
    (n L : ℕ) (h : K[X]) (E : ℝ) (hE : 0 ≤ E) (hL : 10*L ≤ n) (hh : h.natDegree < n)
    (hb : ∀ A B : K[X], A.Monic → B.Monic → A.natDegree ≤ L → B.natDegree ≤ L →
      let g := GCDMonoid.gcd A B
      let I := A/g
      let J := B/g
      let k := n-2*(GCDMonoid.lcm A B).natDegree
      g^2 ∣ h → ∀ α : K[X], J^2 ∣ I^2*α+h/g^2 → (α=0 ∨ α.natDegree < 2*J.natDegree) →
      let β := (I^2*α+h/g^2)/J^2
      |(Fintype.card K:ℝ)^(-(k:ℤ)) * ∑ c : Fin k → K, (mu (J^2*mon k c+α):ℝ)*(mu (I^2*mon k c+β):ℝ)| ≤ E) :
    |(Fintype.card K : ℝ) ^ (-(n : ℤ)) * ∑ c : Fin n → K,
      (lam (mon n c) : ℝ) * (lam (mon n c + h) : ℝ)|
      ≤ 8*E + 8*(Fintype.card K:ℝ)^(-(L:ℤ)) := by
  have ht := Peel.tail mu lam hmu n L h hL hh
  have hu := Peel.tr_est mu n L h E hE hL (by omega) hb
  rw [sum_sub_distrib,mul_sub] at ht
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  exact abs_le.mpr ⟨by linarith only [ht₁,hu₁],by linarith only [ht₂,hu₂]⟩
end CMain
end
end

section
noncomputable section
namespace CMain.APS
open Polynomial Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def rest (D A : K[X]) (t : Vec K (2*D.natDegree)) : K[X] :=
  D * pol _ t + Polynomial.modByMonic A D

def tag (D A F : K[X]) : Vec K (2*D.natDegree) :=
  fun i => (Polynomial.modByMonic ((F - Polynomial.modByMonic A D) / D) (D^2)).coeff i.val

omit [Fintype K] [DecidableEq K] in
lemma drest (D A : K[X]) (hD : D.Monic) (t : Vec K (2*D.natDegree)) :
    (rest D A t).degree < (↑(3*D.natDegree:ℕ) : WithBot ℕ) := by
  unfold rest
  apply (degree_add_le _ _).trans_lt
  rw [max_lt_iff]
  constructor
  · by_cases h : pol _ t = 0
    · rw [h,mul_zero,degree_zero];exact WithBot.bot_lt_coe _
    have hu : (pol _ t).natDegree < 2*D.natDegree :=
      (natDegree_lt_iff_degree_lt h).mpr (EQ.poly_deg _ t)
    exact (natDegree_lt_iff_degree_lt (mul_ne_zero hD.ne_zero h)).mp
      (by rw [natDegree_mul hD.ne_zero h];omega)
  · have h := degree_modByMonic_lt A hD
    rw [degree_eq_natDegree hD.ne_zero] at h
    exact h.trans_le (by exact_mod_cast (show D.natDegree ≤ 3*D.natDegree by omega))

omit [Fintype K] [DecidableEq K] in
lemma shift (D A F : K[X]) :
    D ∣ F-A ↔ D ∣ F-Polynomial.modByMonic A D := by
  have ha : D ∣ A-Polynomial.modByMonic A D := by
    refine ⟨Polynomial.divByMonic A D, ?_⟩
    exact sub_eq_of_eq_add' (modByMonic_add_div A D).symm
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using dvd_add h ha
  · intro h
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h ha

omit [Fintype K] [DecidableEq K] in
lemma split_iff (D A F : K[X]) (hD : D.Monic) (t : Vec K (2*D.natDegree)) :
    D ∣ F-A ∧ tag D A F = t ↔ D^3 ∣ F-rest D A t := by
  let Y := (F - Polynomial.modByMonic A D) / D
  let U := Polynomial.modByMonic Y (D^2)
  have hu : U.degree < (↑(2*D.natDegree:ℕ) : WithBot ℕ) := by
    have hu := degree_modByMonic_lt Y (hD.pow 2)
    rw [degree_eq_natDegree (hD.pow 2).ne_zero,natDegree_pow] at hu
    exact hu
  have he : pol _ (tag D A F) = U := EQ.poly_of_deg hu
  have ht : Polynomial.modByMonic (pol _ t) (D^2) = pol _ t := by
    apply (modByMonic_eq_self_iff (hD.pow 2)).mpr
    rw [degree_eq_natDegree (hD.pow 2).ne_zero,natDegree_pow]
    exact EQ.poly_deg _ t
  have hiff : tag D A F = t ↔ D^2 ∣ Y - pol _ t := by
    rw [← modByMonic_eq_zero_iff_dvd (hD.pow 2),sub_modByMonic,ht,sub_eq_zero]
    constructor
    · intro h
      exact he.symm.trans (congrArg (pol _) h)
    · intro h
      exact EQ.poly_injective _ (he.trans h)
  rw [shift D A F,hiff]
  have e : F-rest D A t = (F-Polynomial.modByMonic A D) - D*pol _ t := by
    unfold rest
    ring
  have e' : D^3 = D * D^2 := by ring
  rw [e,e']
  by_cases hd : D ∣ F-Polynomial.modByMonic A D
  · have he' : D*Y = F-Polynomial.modByMonic A D :=
      EuclideanDomain.mul_div_cancel' hD.ne_zero hd
    rw [and_iff_right hd,← he',← mul_sub,mul_dvd_mul_iff_left hD.ne_zero]
  · refine iff_of_false (fun x => hd x.1) ?_
    intro hx
    have hh := (dvd_mul_right D (D^2)).trans hx
    apply hd
    simpa only [sub_add_cancel] using dvd_add hh (dvd_mul_right D (pol _ t))

end CMain.APS
end

noncomputable section
namespace CMain.APS
open Polynomial Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma sum_ap (n : ℕ) (D A : K[X]) (hD : D.Monic) (hd : 3*D.natDegree ≤ n)
    (hn : 0 < n) (f : K[X] → ℝ) :
    (∑ c ∈ @Finset.filter (Vec K n) (fun c => D ∣ mon n c-A)
      (Classical.decPred _) univ, f (mon n c)) =
      ∑ t : Vec K (2*D.natDegree), ∑ c : Vec K (n-3*D.natDegree),
        f (D^3 * mon _ c + rest D A t) := by
  let s := @Finset.filter (Vec K n) (fun c => D ∣ mon n c-A) (Classical.decPred _) univ
  rw [← sum_fiberwise s (fun c => tag D A (mon n c))]
  apply sum_congr rfl
  intro t _
  have hs : s.filter (fun c => tag D A (mon n c) = t) =
      univ.filter (fun c : Vec K n => D^3 ∣ mon n c-rest D A t) := by
    ext c
    simp only [s,mem_filter,mem_univ,true_and,split_iff D A (mon n c) hD t]
  rw [hs]
  refine Peel.sum_class _ _ _ _ (hD.pow 3) ?_ ?_ f
  · rw [natDegree_pow]
    omega
  · by_cases hr : rest D A t = 0
    · rw [hr,natDegree_zero]
      exact hn
    exact ((natDegree_lt_iff_degree_lt hr).mpr (drest D A hD t)).trans_le hd

end CMain.APS
end

noncomputable section
namespace CMain.APS
open Polynomial Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
lemma norm_vec (k : ℕ) (f : Vec K k → ℝ) :
    (𝔼 x : Vec K k, f x) = (Fintype.card K:ℝ)^(-(k:ℤ)) * ∑ x : Vec K k, f x := by
  rw [Fintype.expect_eq_sum_div_card,zpow_neg,zpow_natCast,div_eq_inv_mul]
  simp only [Vec, Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]

lemma avg_ap (n : ℕ) (D A : K[X]) (hD : D.Monic) (hd : 3*D.natDegree ≤ n) (f : K[X] → ℝ) :
    (Fintype.card K:ℝ)^(-((n-D.natDegree:ℕ):ℤ)) *
    (∑ c ∈ @Finset.filter (Vec K n) (fun c => D ∣ mon n c-A)
      (Classical.decPred _) univ, f (mon n c)) =
      𝔼 t : Vec K (2*D.natDegree), 𝔼 c : Vec K (n-3*D.natDegree),
        f (D^3 * mon _ c + rest D A t) := by
  by_cases hd0 : D.natDegree = 0
  · have ha : ∀ d, d = 0 → ∀ c : Vec K d, CubeProof.mono d c = 1 := by
      rintro _ rfl c
      simp [CubeProof.mono]
    have h1 : D = 1 := (CubeProof.mono_spec hD).symm.trans (ha _ hd0 _)
    subst D
    simp [rest,pol,norm_vec]
    exact congrArg (fun k => ∑ x : Vec K k, f (mon k x)) (show n = n - 3 * (1 : K[X]).natDegree by simp)
  have hp : (Fintype.card K:ℝ)^(-((n-D.natDegree:ℕ):ℤ)) =
      (Fintype.card K:ℝ)^(-((2*D.natDegree:ℕ):ℤ)) *
      (Fintype.card K:ℝ)^(-((n-3*D.natDegree:ℕ):ℤ)) := by
    rw [← zpow_add₀ (by positivity)]
    congr 1
    omega
  rw [sum_ap n D A hD hd (by omega) f,hp,mul_assoc,norm_vec]
  simp_rw [norm_vec]
  rw [← mul_sum]

end CMain.APS
end

noncomputable section
namespace CMain
open Finset Polynomial
open scoped Classical BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem apSum (μ : K[X] → ℤ) (n : ℕ) (h D A : K[X]) (E : ℝ)
    (hD : D.Monic) (hd : 3*D.natDegree ≤ n) (_he : 0 ≤ E)
    (hb : ∀ R : K[X], (R = 0 ∨ R.natDegree < 3*D.natDegree) →
      |𝔼 c : Vec K (n-3*D.natDegree),
        (μ (D^3 * mon _ c + R):ℝ) * (μ (D^3 * mon _ c + R + h):ℝ)| ≤ E) :
    |(Fintype.card K : ℝ) ^ (-((n-D.natDegree:ℕ):ℤ)) *
      ∑ c ∈ @Finset.filter (Vec K n) (fun c => D ∣ mon n c-A)
        (Classical.decPred _) univ, (μ (mon n c):ℝ) * (μ (mon n c+h):ℝ)| ≤ E := by
  rw [APS.avg_ap n D A hD hd (fun F => (μ F:ℝ) * (μ (F+h):ℝ))]
  apply le_trans (Finset.abs_expect_le _ _)
  apply Finset.expect_le univ_nonempty
  intro t _
  apply hb
  by_cases hr : APS.rest D A t = 0
  · exact Or.inl hr
  exact Or.inr ((natDegree_lt_iff_degree_lt hr).mpr (APS.drest D A hD t))

theorem ap_one (μ : K[X] → ℤ) (n : ℕ) (h D A : K[X])
    (hD : D.Monic) (hd : 3*D.natDegree ≤ n) (hm : ∀ F, |(μ F:ℝ)| ≤ 1) :
    |(Fintype.card K : ℝ) ^ (-((n-D.natDegree:ℕ):ℤ)) *
      ∑ c ∈ @Finset.filter (Vec K n) (fun c => D ∣ mon n c-A)
        (Classical.decPred _) univ, (μ (mon n c):ℝ) * (μ (mon n c+h):ℝ)| ≤ 1 := by
  apply apSum μ n h D A 1 hD hd zero_le_one
  intro R _
  apply le_trans (Finset.abs_expect_le _ _)
  apply Finset.expect_le univ_nonempty
  intro c _
  rw [abs_mul]
  exact (mul_le_mul (hm _) (hm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end CMain
end
end

section
noncomputable section
namespace CMain
open Finset Polynomial
open scoped Classical BigOperators

def Goal (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : Prop :=
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  ∀ (mu lam : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))) →
    ∃ (Cq : ℝ), 0 < Cq ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (h : Polynomial K), h ≠ 0 → 100 * h.natDegree ≤ 8 * n →
        (|(q : ℝ) ^ (-(n : ℤ)) * ∑ c : Fin n → K,
            (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
          ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ))) ∧
        (|(q : ℝ) ^ (-(n : ℤ)) * ∑ c : Fin n → K,
            (lam (monicPoly n c) : ℝ) * (lam (monicPoly n c + h) : ℝ)|
          ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ))) ∧
        (∀ (D A : Polynomial K), D.Monic → Squarefree D → 10 ^ 48 * D.natDegree ≤ n →
          |(q : ℝ) ^ (-((n - D.natDegree : ℕ) : ℤ)) *
              ∑ c ∈ @Finset.filter (Fin n → K)
                (fun c => D ∣ (monicPoly n c - A)) (Classical.decPred _) Finset.univ,
                (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
            ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ)))

def Big (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (mu lam : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))) →
    ∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ h : Polynomial K, h ≠ 0 → 100 * h.natDegree ≤ 8 * n →
        (|(Fintype.card K : ℝ) ^ (-(n : ℤ)) * ∑ c : Vec K n,
            (mu (mon n c) : ℝ) * (mu (mon n c + h) : ℝ)|
          ≤ B * decay n) ∧
        (|(Fintype.card K : ℝ) ^ (-(n : ℤ)) * ∑ c : Vec K n,
            (lam (mon n c) : ℝ) * (lam (mon n c + h) : ℝ)|
          ≤ B * decay n) ∧
        (∀ (D A : Polynomial K), D.Monic → Squarefree D → 10 ^ 48 * D.natDegree ≤ n →
          |(Fintype.card K : ℝ) ^ (-((n - D.natDegree : ℕ) : ℤ)) *
              ∑ c ∈ @Finset.filter (Vec K n)
                (fun c => D ∣ (mon n c - A)) (Classical.decPred _) Finset.univ,
                (mu (mon n c) : ℝ) * (mu (mon n c + h) : ℝ)|
            ≤ B * decay n)

namespace Tiny

lemma abs_sign (j : ℕ) : |(((-1:ℤ)^j:ℤ):ℝ)| = 1 := by
  simp [abs_pow]

lemma abs_both {K : Type} [Field K] [DecidableEq K] (mu lam : K[X] → ℤ)
    (hmu : (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)))) :
    (∀ F, |(mu F : ℝ)| ≤ 1) ∧ (∀ F, |(lam F : ℝ)| ≤ 1) := by
  constructor
  · intro F
    by_cases h : F = 0
    · simp [((hmu F).1 h).1]
    by_cases hs : Squarefree F
    · rw [((hmu F).2 h).1 hs,abs_sign]
    · simp [((hmu F).2 h).2.1 hs]
  · intro F
    by_cases h : F = 0
    · simp [((hmu F).1 h).2]
    rw [((hmu F).2 h).2.2,abs_sign]

lemma triv {K : Type} [Field K] [Fintype K] (mu : K[X] → ℤ)
    (hm : ∀ F, |(mu F : ℝ)| ≤ 1) (n : ℕ) (h : K[X]) :
    |(Fintype.card K : ℝ)^(-(n:ℤ)) * ∑ c : Vec K n,
      (mu (mon n c):ℝ) * (mu (mon n c+h):ℝ)| ≤ 1 := by
  rw [← APS.norm_vec]
  apply le_trans (Finset.abs_expect_le _ _)
  apply Finset.expect_le univ_nonempty
  intro c _
  rw [abs_mul]
  exact (mul_le_mul (hm _) (hm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma small (B : ℝ) (n n₀ : ℕ) (hn : 2 ≤ n) (hlt : n < n₀) :
    1 ≤ max B (n₀:ℝ) * decay n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h1 : (n:ℝ) ≤ max B (n₀:ℝ) := le_trans (by exact_mod_cast hlt.le) (le_max_right _ _)
  have h2 : (n:ℝ)^(-1:ℝ) ≤ decay n :=
    Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (-1:ℝ) ≤ -(1/500:ℝ))
  calc
    (1:ℝ) = n * (n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one,mul_inv_cancel₀ (by positivity)]
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

end Tiny

theorem main (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (big : Big K) : Goal K := by
  unfold Goal
  intro q poly monicPoly mu lam hmu
  obtain ⟨B,hB,n₀,hn₀⟩ := big mu lam hmu
  refine ⟨max B (n₀:ℝ),lt_of_lt_of_le hB (le_max_left _ _),?_⟩
  intro n hn h h0 hd
  by_cases hlarge : n₀ ≤ n
  · obtain ⟨h₁,h₂,h₃⟩ := hn₀ n hlarge h h0 hd
    have hle := mul_le_mul_of_nonneg_right (le_max_left B (n₀:ℝ)) (decay_nonneg n)
    exact ⟨h₁.trans hle,h₂.trans hle,fun D A hD hs hd' => (h₃ D A hD hs hd').trans hle⟩
  · have hle := Tiny.small B n n₀ hn (lt_of_not_ge hlarge)
    obtain ⟨hm,hl⟩ := Tiny.abs_both mu lam hmu
    refine ⟨(Tiny.triv mu hm n h).trans hle,(Tiny.triv lam hl n h).trans hle,?_⟩
    intro D A hD _ hdeg
    exact (ap_one mu n h D A hD (by omega) hm).trans hle

end CMain
end
end

section
noncomputable section
namespace CMain
open Finset Polynomial
open scoped Classical BigOperators

def InnerApp (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : Prop :=
  ∀ {n C : ℕ} {c A₀ : ℝ}, 0 < c → 0 < A₀ → Swept K n c A₀ → Cut (Fintype.card K) n C →
    ∀ μ : K[X] → ℤ, GoodFibreFq.IsMu μ →
    ∀ h : K[X], h ≠ 0 → 100*h.natDegree ≤ 8*n →
    ∀ D R : K[X], D.Monic → 10^48*D.natDegree ≤ n → (R = 0 ∨ R.natDegree < 3*D.natDegree) →
      |𝔼 y : Vec K (n-3*D.natDegree),
        (μ (D^3 * mon _ y + R):ℝ) * (μ (D^3 * mon _ y + R + h):ℝ)| ≤
          pref (Fintype.card K) c A₀ * decay n

def InnerLC (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : Prop :=
  ∀ {n C : ℕ} {c A₀ : ℝ}, 0 < c → 0 < A₀ → Swept K n c A₀ → Cut (Fintype.card K) n C →
    ∀ μ : K[X] → ℤ, GoodFibreFq.IsMu μ →
    ∀ h : K[X], h ≠ 0 → 100*h.natDegree ≤ 8*n →
    ∀ A B : K[X], A.Monic → B.Monic → A.natDegree ≤ C → B.natDegree ≤ C →
      let g := GCDMonoid.gcd A B
      let I := A/g
      let J := B/g
      let k := n-2*(GCDMonoid.lcm A B).natDegree
      g^2 ∣ h → ∀ α : K[X], J^2 ∣ I^2*α+h/g^2 → (α=0 ∨ α.natDegree < 2*J.natDegree) →
      let β := (I^2*α+h/g^2)/J^2
      |(Fintype.card K:ℝ)^(-(k:ℤ)) * ∑ c : Fin k → K, (μ (J^2*mon k c+α):ℝ)*(μ (I^2*mon k c+β):ℝ)| ≤
        pref (Fintype.card K) c A₀ * decay n

theorem big (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (ap : InnerApp K) (lc : InnerLC K) : Big K := by
  intro μ lam hf
  have hm : GoodFibreFq.IsMu μ := fun F =>
    ⟨fun he => ((hf F).1 he).1,fun he => ⟨((hf F).2 he).1,((hf F).2 he).2.1⟩⟩
  obtain ⟨c,A,hc,hA,N,hu⟩ := uniform_box K (perBox K)
  let B := pref (Fintype.card K) c A
  have hB : 0 < B := pref_pos _ _ _
  refine ⟨8 * B + 8, by positivity, max (max (10^95) ((Fintype.card K)^448)) N, ?_⟩
  intro n hn h h0 hd
  have hq := EQ.Rank.card3 K
  obtain ⟨C,hcut⟩ := select_cut (Fintype.card K) n hq (by omega) (by omega)
  have hs : Swept K n c A := fun r M g S => hu n r M g S (by omega)
  have hE : 0 ≤ B * decay n := mul_nonneg hB.le (decay_nonneg n)
  have hcost : B * decay n ≤ (8*B+8)*decay n :=
    mul_le_mul_of_nonneg_right (by linarith only [hB]) (decay_nonneg n)
  have happ (D A₁ : K[X]) (hD : D.Monic) (hdD : 10^48*D.natDegree ≤ n) :=
    (apSum μ n h D A₁ (B * decay n) hD (by omega) hE
      (fun R hr => ap hc hA hs hcut μ hm h h0 hd D R hD hdD hr)).trans hcost
  refine ⟨?_,?_,fun D A₁ hD _ hdD => happ D A₁ hD hdD⟩
  · simpa using happ 1 0 monic_one (by simp)
  · have hsize := hcut.size
    have htail := hcut.small (by omega)
    have hh : h.natDegree < n := by omega
    apply (peelSum μ lam hf n C h (B * decay n) hE (by omega) hh
      (lc hc hA hs hcut μ hm h h0 hd)).trans
    rw [zpow_neg,zpow_natCast]
    change 8*(B*decay n)+8*((Fintype.card K:ℝ)^C)⁻¹ ≤ (8*B+8)*decay n
    linarith only [htail]

end CMain
end
end

section
open Polynomial Finset ConicRankFqR02
open scoped Classical BigOperators
noncomputable section
namespace CMain
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

lemma lam_numeric {n m r C a b w : ℕ}
    (hn : 10^95 ≤ n) (hc : 10^51*C ≤ n)
    (_hm : m ≤ n) (hm' : n ≤ m+4*C)
    (_hr : r = n/10^42 ∨ r = n/10^42+1)
    (ha : a ≤ C) (hb : b ≤ C) (hw : 100*w ≤ 8*n) :
    10^48*n ≤ 10^48*m + 4*n ∧ 10^48*(a+b) ≤ n ∧ 10*(a+b+w) ≤ n ∧
    n ≤ m+n/10^42 ∧ C ≤ n/10^42 ∧
    r + (3*a+b+2*b) < m+r-1 ∧ max (2*a+2*b) w < m ∧ 2*b < m := by omega


omit [Fintype K] [CharP K 3] in
lemma beta_small {I J α β t : K[X]} {m : ℕ}
    (hJ : J.Monic) (hα : J^2*β = I^2*α+t)
    (hda : α.natDegree ≤ 2*J.natDegree)
    (hd : max (2*I.natDegree + 2*J.natDegree) t.natDegree < m) :
    β.natDegree < m := by
  by_cases hz : I^2*α+t = 0
  · have h0 := (mul_eq_zero.mp (hα.trans hz)).resolve_left (pow_ne_zero 2 hJ.ne_zero)
    rw [h0,natDegree_zero]
    omega
  have hdiv : β ∣ I^2*α+t := ⟨J^2,hα.symm.trans (mul_comm _ _)⟩
  apply (natDegree_le_of_dvd hdiv hz).trans_lt
  apply (natDegree_add_le _ _).trans_lt
  apply lt_of_le_of_lt _ hd
  exact max_le_max (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)) le_rfl

lemma innerLam {n m C : ℕ} {c A : ℝ} (hc : 0<c) (ha : 0<A) (hs : Swept K n c A)
    (cut : Cut (Fintype.card K) n C)
    (μ : K[X] → ℤ) (hμ : GoodFibreFq.IsMu μ)
    (I J t α β : K[X]) (hI : I.Monic) (hJ : J.Monic) (ht : t ≠ 0)
    (hα : J^2*β=I^2*α+t) (hdt : 100*t.natDegree ≤ 8*n)
    (hdi : I.natDegree ≤ C) (hdj : J.natDegree ≤ C)
    (hda : α.natDegree ≤ 2*J.natDegree) (hm : m ≤ n) (hm' : n ≤ m+4*C) :
    |𝔼 y : Vec K m, (μ (J^2 * mon m y + α) : ℝ) * (μ (I^2 * mon m y + β) : ℝ)| ≤
      pref (Fintype.card K) c A * decay n := by
  obtain ⟨r,hr,h3⟩ := pick_axis n m
  obtain ⟨hms,hde,hdh,hme,hCe,hbb,hbe,hal⟩ :=
    lam_numeric cut.hn cut.size hm hm' hr hdi hdj hdt
  have hdb := beta_small hJ hα hda hbe
  let F : K[X] → ℝ := fun G => μ (J^2*G+α) * (μ (I^2*G+β):ℝ)
  have hb (π : Vec K r) (_ : π ∈ axis K r) :
      banded (sh r (I^3*J*α) π) ∧ (sh r (I^3*J*α) π).natDegree < m+r-1 := by
    refine ⟨derivative_banded _,(sh_deg _ π).trans_lt (lt_of_le_of_lt ?_ hbb)⟩
    apply Nat.add_le_add_left
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (natDegree_mul_le.trans (by rw [natDegree_pow])) hda
  have hdij : (I*J).natDegree = I.natDegree + J.natDegree := natDegree_mul hI.ne_zero hJ.ne_zero
  have hdijt : (I*J*t).natDegree = I.natDegree + J.natDegree + t.natDegree := by
    rw [natDegree_mul (hI.mul hJ).ne_zero ht, hdij]
  refine tower hc ha hs cut hr h3 hm hms (I*J) (I*J*t) (hI.mul hJ) (by rw [hdij];exact hde)
    (mul_ne_zero (hI.mul hJ).ne_zero ht) (by rw [hdijt];exact hdh)
    (sh r (I^3*J*α)) hb F (fun _ => mu_product μ hμ _ _) ?_
  intro π _ y U N he hU hp
  have heq : sh r (I*J*t) π = derivative (mon r π * (I*J)*t) := by
    unfold sh
    rw [mul_assoc (mon r π) (I*J) t]
  rw [heq] at he hp
  obtain ⟨hw,hW⟩ := cut.pow Fintype.one_lt_card
  have hG : (I*J)^3 * derivative (mon r π*mon m y) +
      derivative (I^3*J*mon r π*α) = U := by
    unfold U sh
    rw [mul_assoc (I^3*J),mul_left_comm (I^3*J)]
  exact GoodFibreFq.block_pair (GoodFibreFq.mkBudget cut.hn hr) hw hW μ hμ
    (π:=mon r π) (A:=I) (B:=J) (h:=t) (U:=U) (u:=1) (v:=1) (G:=mon m y)
    (α:=α) (β:=β) (Rank.monic_mono π) (Rank.deg_mono π)
    (Rank.monic_mono y) (Rank.deg_mono y) hme hm (one_mul _) natDegree_one natDegree_one
    (by rw [one_mul];exact hI) (by rw [one_mul];exact hJ) (hdi.trans hCe) (hdj.trans hCe)
    (hda.trans_lt hal) hdb hα hdt he hU.1 hU.2.1 ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩ hG


theorem innerBlock (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    InnerLC K := by
  intro n C c A₀ hc ha hs cut μ hμ h hh hd A B hA hB hda hdb g I J m hdiv α hα hαd β
  have hg : g.Monic := CubeProof.gcd_monic hA.ne_zero B
  have hI : I.Monic := CubeProof.monic_div hA hg (gcd_dvd_left _ _)
  have hJ : J.Monic := CubeProof.monic_div hB hg (gcd_dvd_right _ _)
  have hdi : I.natDegree ≤ C :=
    (natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left A B)) hA.ne_zero).trans hda
  have hdj : J.natDegree ≤ C :=
    (natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_right A B)) hB.ne_zero).trans hdb
  have hα' : J^2 * β = I^2*α+h/g^2 := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hJ.ne_zero) hα
  have hda' : α.natDegree ≤ 2*J.natDegree := by
    rcases hαd with ht|ht
    · simp [ht]
    exact ht.le
  have ht : h/g^2 ≠ 0 := right_ne_zero_of_mul
    (show g^2*(h/g^2) ≠ 0 by rw [EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hg.ne_zero) hdiv];exact hh)
  have hdt : 100*(h/g^2).natDegree ≤ 8*n :=
    (Nat.mul_le_mul_left _ (natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd hdiv) hh)).trans hd
  have hm : n ≤ m+4*C := by
    have hl := (Peel.lcm_degree hA hB).2
    unfold m
    omega
  have hbd := innerLam hc ha hs cut μ hμ I J (h/g^2) α β hI hJ ht hα' hdt hdi hdj hda' (by unfold m;omega) hm
  rw [CH.vec_mean,div_eq_mul_inv,mul_comm] at hbd
  rw [zpow_neg,zpow_natCast]
  exact hbd

theorem full (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : Goal K := by
  refine main K (big K ?_ (innerBlock K))
  intro n C c A hc ha hs cut
  exact innerAP hc ha hs cut

end CMain
end
end

theorem Conjectures.TwinPrimes.FqChar3ConicQuantChowlaAndApMain : ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  ∀ (mu lam : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))) →
    ∃ (Cq : ℝ), 0 < Cq ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (h : Polynomial K), h ≠ 0 → 100 * h.natDegree ≤ 8 * n →
        (|(q : ℝ) ^ (-(n : ℤ)) * ∑ c : Fin n → K,
            (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
          ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ))) ∧
        (|(q : ℝ) ^ (-(n : ℤ)) * ∑ c : Fin n → K,
            (lam (monicPoly n c) : ℝ) * (lam (monicPoly n c + h) : ℝ)|
          ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ))) ∧
        (∀ (D A : Polynomial K), D.Monic → Squarefree D → 10 ^ 48 * D.natDegree ≤ n →
          |(q : ℝ) ^ (-((n - D.natDegree : ℕ) : ℤ)) *
              ∑ c ∈ @Finset.filter (Fin n → K)
                (fun c => D ∣ (monicPoly n c - A)) (Classical.decPred _) Finset.univ,
                (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
            ≤ Cq * (n : ℝ) ^ (-(1 / 500 : ℝ)))
)) := by
  exact fun K _ _ _ _ => CMain.full K
