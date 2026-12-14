import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SiftedGrid

/-!
Sub1. Common dyadic panel for every X/2 <= N <= 4X.
Retain the unsifted root sum with fixed integer blocks from sqrt(4X). For each
(n,k), membership in a block is now an interval in N and the taper is monotone.
The only endpoint change is Nat.sqrt N < turn <= Real.sqrt N, paid separately:
at most 9 products per n and <= 108 U(N) (1 + log N) per block.
Within one panel a fixed (n,k) is active in at most one block.
The field equivalence does not assert the final pointwise estimate.
-/

/- CellInterval -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def radSlope (n k : ℕ) :=
  ((cellDecode n k).2:ℝ) + grid 4 (cellDecode n k).1

def radTurn (s : Sector) (N n k : ℕ) :=
  turn (amper s N n) (grid 4 (cellDecode n k).1) (cellDecode n k).2

def validCell (s : Sector) (N a b n k : ℕ) : Prop :=
  k ∈ rootRange N ∧ n ∈ live s N a (cut N a) ∧ 16 ≤ rate s N n a ∧
    cellDecode n k ∈ cellSet s N a n ∧ (a:ℝ) ≤ radTurn s N n k ∧
    radTurn s N n k ≤ b ∧ (n:ℝ)/den s ≤ radSlope n k

def flatWeight (s : Sector) (N a b n k : ℕ) : ℂ :=
  open scoped Classical in
  if validCell s N a b n k then
    ((sineCoeff (cut N a) n:ℂ)*n)*rootTwist s n (cellDecode n k).1 else 0

theorem radSlope_eq (n k : ℕ) : 4*radSlope n k = ((k/n:ℕ):ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (k/n) 4)
  push_cast at h
  unfold radSlope cellDecode grid
  dsimp only
  push_cast
  linarith only [h]

theorem radSlope_pos (s : Sector) {N a n k : ℕ}
    (hu : cellDecode n k ∈ cellSet s N a n) : 0 < radSlope n k := by
  have hp : 1 ≤ (cellDecode n k).2 :=
    (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hu).2).1).1
  unfold radSlope grid
  positivity

theorem radTurn_sq (s : Sector) {N n k : ℕ} (hr : 0 < radSlope n k) :
    (radTurn s N n k)^2 * radSlope n k = (n:ℝ)/den s*N := by
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  change (Real.sqrt (amper s N n/radSlope n k))^2*radSlope n k = _
  rw [Real.sq_sqrt (div_nonneg (by unfold amper;positivity) hr.le),div_mul_cancel₀ _ hr.ne']
  unfold amper;ring

theorem turn_le_sqrt_iff (s : Sector) {N n k : ℕ} (hN : 0 < N) (hr : 0 < radSlope n k) :
    radTurn s N n k ≤ Real.sqrt N ↔ (n:ℝ)/den s ≤ radSlope n k := by
  have hx : (0:ℝ) < N := by positivity
  have ht : 0 ≤ radTurn s N n k := Real.sqrt_nonneg _
  rw [Real.le_sqrt ht hx.le]
  rw [← mul_le_mul_iff_of_pos_right hr,radTurn_sq s hr,mul_comm (N:ℝ)]
  exact mul_le_mul_iff_of_pos_right hx

theorem cut_anti {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (a : ℕ) :
    cut M a ≤ cut N a := by
  unfold cut U
  exact Nat.floor_mono (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNM) (by norm_num)))

theorem live_ratios (s : Sector) {N a n : ℕ} (hN : 0 < N) :
    inside s N a n ↔
      a*(N:ℝ)^(-(77:ℝ)/208) < (n:ℝ)/den s ∧
      (N:ℝ)^((185:ℝ)/208) < (a:ℝ)^2*((n:ℝ)/den s) := by
  have hx : (0:ℝ)<N := by positivity
  have h2 : (N:ℝ)^(-(77:ℝ)/208)*N = (U N)^2 := by
    unfold U
    rw [← Real.rpow_add_one hx.ne',←Real.rpow_mul_natCast hx.le]
    norm_num
  have h6 : (N:ℝ)^((185:ℝ)/208)*N = (U N)^6 := by
    unfold U
    rw [← Real.rpow_add_one hx.ne',←Real.rpow_mul_natCast hx.le]
    norm_num
  unfold inside
  dsimp only
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · apply lt_of_mul_lt_mul_right _ hx.le
      rw [mul_assoc,h2]
      exact h.trans_eq (by ring)
    · apply lt_of_mul_lt_mul_right _ hx.le
      rw [h6]
      exact h'.trans_eq (by ring)
  · rintro ⟨h,h'⟩
    constructor
    · rw [← h2,←mul_assoc]
      exact (mul_lt_mul_of_pos_right h hx).trans_eq (by ring)
    · rw [← h6]
      exact (mul_lt_mul_of_pos_right h' hx).trans_eq (by ring)

theorem live_interval (s : Sector) {x y z a n : ℕ} (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxv : n ∈ live s x a (cut x a)) (hzv : n ∈ live s z a (cut z a)) :
    n ∈ live s y a (cut y a) := by
  have hy : 0 < y := hx.trans_le hxy
  have hz : 0 < z := hy.trans_le hyz
  obtain ⟨⟨hn,_⟩,hi⟩ := mem_live.mp hxv
  obtain ⟨⟨_,hm⟩,hj⟩ := mem_live.mp hzv
  have h1 := ((live_ratios s hx).mp hi).1
  have h2 := ((live_ratios s hz).mp hj).2
  refine mem_live.mpr ⟨⟨hn,hm.trans (cut_anti hy hyz a)⟩,(live_ratios s hy).mpr ⟨?_,?_⟩⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hxy) (by norm_num)
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hyz) (by norm_num)).trans_lt h2

theorem rate_mono (s : Sector) {x y : ℕ} (hxy : x ≤ y) (n a : ℕ) :
    rate s x n a ≤ rate s y n a := by
  have hd := (den_bounds s).1
  have h : 0 ≤ den s := by linarith
  unfold rate amper
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)) h) (sq_nonneg _)

theorem radTurn_mono (s : Sector) {x y : ℕ} (hxy : x ≤ y) (n k : ℕ) :
    radTurn s x n k ≤ radTurn s y n k := by
  have hd := (den_bounds s).1
  have h : 0 ≤ den s := by linarith
  unfold radTurn turn amper grid
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)) h) (by positivity))

theorem valid_interval (s : Sector) {x y z a b n k : ℕ} (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hxv : validCell s x a b n k) (hzv : validCell s z a b n k) :
    validCell s y a b n k := by
  obtain ⟨hx1,hx2,hx3,hx4,hx5,_,hx7⟩ := hxv
  obtain ⟨hz1,hz2,_,hz4,_,hz6,_⟩ := hzv
  have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hyz' : (y:ℝ) ≤ z := by exact_mod_cast hyz
  have hr := rate_mono s hxy n a
  have hr' := rate_mono s hyz n a
  refine ⟨?_,live_interval s hx hxy hyz hx2 hz2,hx3.trans hr,?_,
    hx5.trans (radTurn_mono s hxy n k),(radTurn_mono s hyz n k).trans hz6,hx7⟩
  · obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hx1).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans (Nat.floor_mono ?_)⟩,
      lt_of_le_of_lt ?_ (mem_filter.mp hz1).2⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hxy'
        (by norm_num)) (by norm_num)
    exact Real.rpow_le_rpow (by positivity) hyz' (by norm_num)
  · obtain ⟨hj,hp⟩ := mem_sigma.mp hx4
    obtain ⟨hp1,_,h4⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hp1
    have h3 := (mem_filter.mp (mem_sigma.mp hz4).2).2.1
    refine mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans (Nat.floor_mono ?_)⟩,
      le_trans ?_ h3,h4.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_left hr (by norm_num)
    · exact div_le_div_of_nonneg_right hr' (by norm_num)
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ClipWeight3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem va_cap (s : Sector) {N a b n k : ℕ} (hN : 0 < N) (h : validCell s N a b n k) :
    a ≤ N.sqrt ∧ n ≤ N.sqrt := by
  obtain ⟨_,hn,_,hu,ha,_,hr⟩ := h
  have h1 := (turn_le_sqrt_iff s hN (radSlope_pos s hu)).mpr hr
  have ha' : a ≤ N.sqrt := by
    rw [Nat.le_sqrt']
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp (ha.trans h1)
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu1 : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hK : cut N a ≤ a := by
    have ha1 : (a:ℝ)/U N ≤ a := div_le_self (by positivity) hu1
    simpa [cut] using Nat.floor_mono ha1
  exact ⟨ha', (mem_live.mp hn).1.2.trans (hK.trans ha')⟩

def taper (K n : ℕ) : ℝ := -sineCoeff K n*n

theorem taper_range {K n : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) :
    0 ≤ taper K n ∧ taper K n ≤ 1 := by
  have hp : (0:ℝ)<n := by positivity
  have hk : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hπ := Real.pi_pos
  have h0 : 0 ≤ -sineCoeff K n := by
    rw [sineCoeff_eq hn,neg_div,neg_neg]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnK)) (by positivity)
  refine ⟨mul_nonneg h0 hp.le,?_⟩
  have h := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (sineCoeff_le hn hnK)) hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at h
  exact h

theorem taper_mono {K L n : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) (hKL : K ≤ L) :
    taper K n ≤ taper L n := by
  have hp : (0:ℝ)<n := by positivity
  have hk : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hπ := Real.pi_pos
  unfold taper
  rw [sineCoeff_eq hn,sineCoeff_eq hn]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hKL : (K:ℝ) ≤ L) hp.le]

theorem flatWeight_on (s : Sector) {N a b n k : ℕ} (h : validCell s N a b n k) :
    flatWeight s N a b n k =
      -(taper (cut N a) n:ℂ)*rootTwist s n (cellDecode n k).1 := by
  unfold flatWeight
  rw [ite_eq_left h]
  unfold taper
  push_cast;ring

theorem flatWeight_norm (s : Sector) (N a b n k : ℕ) :
    ‖flatWeight s N a b n k‖ ≤ 1 := by
  by_cases h : validCell s N a b n k
  · rw [flatWeight_on s h,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨⟨hn,hnK⟩,_⟩ := mem_live.mp h.2.1
    obtain ⟨h0,h1⟩ := taper_range hn hnK
    rw [abs_of_nonneg h0]
    exact (mul_le_mul h1 (rootTwist_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp [flatWeight,h]

theorem clipped_weight (s : Sector) {N a b n k : ℕ} (hN : 0 < N) (hk : k ∈ rootRange N) :
    binWeight s N a (min b N.sqrt) n k =
      if radTurn s N n k ≤ N.sqrt then flatWeight s N a b n k else 0 := by
  have hs : (N.sqrt:ℝ) ≤ Real.sqrt N := (Real.le_sqrt (by positivity)
    (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' N)
  have hc : binWeight s N a (min b N.sqrt) n k =
      (if n ∈ live s N a (cut N a) ∧ 16 ≤ rate s N n a ∧
        cellDecode n k ∈ cellSet s N a n ∧ (a:ℝ) ≤ radTurn s N n k ∧
        radTurn s N n k ≤ min (b:ℝ) (N.sqrt:ℝ) then
        ((sineCoeff (cut N a) n:ℂ)*n)*rootTwist s n (cellDecode n k).1 else 0) := by
    simp only [binWeight,radTurn,Nat.cast_min]
    congr 1
  rw [hc]
  by_cases ht : radTurn s N n k ≤ N.sqrt
  · rw [ite_eq_left ht,flatWeight]
    have he : (n ∈ live s N a (cut N a) ∧ 16 ≤ rate s N n a ∧
        cellDecode n k ∈ cellSet s N a n ∧ (a:ℝ) ≤ radTurn s N n k ∧
        radTurn s N n k ≤ min (b:ℝ) (N.sqrt:ℝ)) ↔ validCell s N a b n k := by
      constructor
      · rintro ⟨hn,hr,hu,ha,hb⟩
        exact ⟨hk,hn,hr,hu,ha,(le_min_iff.mp hb).1,
          (turn_le_sqrt_iff s hN (radSlope_pos s hu)).mp (ht.trans hs)⟩
      · rintro ⟨_,hn,hr,hu,ha,hb,_⟩
        exact ⟨hn,hr,hu,ha,le_min hb ht⟩
    by_cases h : validCell s N a b n k
    · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    rw [ite_eq_right (mt he.mp h),ite_eq_right h]
  simp [le_min_iff,ht]

def edgeSet (s : Sector) (n : ℕ) :=
  let L := ⌊4*((n:ℝ)/den s)⌋₊
  (Icc L (L+8)).image fun q => n*q

theorem edgeSet_card (s : Sector) (n : ℕ) : (edgeSet s n).card ≤ 9 := by
  unfold edgeSet
  dsimp only
  refine card_image_le.trans ?_
  rw [Nat.card_Icc];omega

theorem edgeSet_mem (s : Sector) {N a b n k : ℕ} (hN : 0 < N)
    (h : validCell s N a b n k) (hd : n ∣ k) (ht : (N.sqrt:ℝ) < radTurn s N n k) :
    k ∈ edgeSet s n ∧ n^2 ≤ k := by
  let P := (N.sqrt:ℝ)
  have hp : 0 < P := by
    unfold P
    have h : 1 ≤ N.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ N from hN))
    positivity
  have hx : (N:ℝ) ≤ P^2+2*P := by
    have h0 : N ≤ N.sqrt^2+2*N.sqrt := by
      have hh := Nat.lt_succ_sqrt' N
      rw [Nat.succ_eq_add_one,add_sq] at hh
      omega
    unfold P
    exact_mod_cast h0
  have hn : (n:ℝ) ≤ P := by unfold P;exact_mod_cast (va_cap s hN h).2
  obtain ⟨_,_,_,hu,_,_,hr⟩ := h
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd0 : 0 < den s := by linarith
  have hnr : (n:ℝ)/den s ≤ P := (div_le_self (by positivity) hd1).trans hn
  have ht0 : 0 < radSlope n k := radSlope_pos s hu
  have hr' : radSlope n k ≤ (n:ℝ)/den s + 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    calc
      _ ≤ (radTurn s N n k)^2 * radSlope n k := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp.le ht.le 2) ht0.le
      _ = (n:ℝ)/den s*N := radTurn_sq s ht0
      _ ≤ (n:ℝ)/den s*(P^2+2*P) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hnr hp.le]
  have hlo : 4*((n:ℝ)/den s) ≤ ((k/n:ℕ):ℝ) := by rw [←radSlope_eq];linarith only [hr]
  have hhi : ((k/n:ℕ):ℝ) ≤ 4*((n:ℝ)/den s)+8 := by rw [←radSlope_eq];linarith only [hr']
  constructor
  · refine mem_image.mpr ⟨k/n,mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_div_cancel' hd⟩
    · simpa using Nat.floor_mono hlo
    · simpa [Nat.floor_add_ofNat (by positivity : 0 ≤ 4*((n:ℝ)/den s)) 8] using Nat.floor_mono hhi
  · have h1 : n ≤ k/n := by
      have h4 : (n:ℝ)/4 ≤ n/den s := div_le_div_of_nonneg_left (by positivity) hd0 hd4
      exact_mod_cast (show (n:ℝ) ≤ ((k/n:ℕ):ℝ) by linarith only [hlo,h4])
    rw [pow_two]
    exact (Nat.mul_le_mul_left n h1).trans_eq (Nat.mul_div_cancel' hd)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FixedBlock -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def fieldWave (s : Sector) (N a b : ℕ) :=
  ∑ k ∈ rootRange N, radBase s N k * ∑ n ∈ k.divisors, flatWeight s N a b n k

def edgeCost (s : Sector) (N a b n k : ℕ) : ℂ :=
  if n ∣ k then radBase s N k *
    (flatWeight s N a b n k - binWeight s N a (min b N.sqrt) n k) else 0

theorem edge_nonzero (s : Sector) {N a b n k : ℕ} (hN : 0 < N) (hk : k ∈ rootRange N)
    (he : edgeCost s N a b n k ≠ 0) :
    k ∈ edgeSet s n ∧ n^2 ≤ k ∧ n ∈ Icc 1 N ∧
      edgeCost s N a b n k = radBase s N k * flatWeight s N a b n k := by
  have hd : n ∣ k := Classical.byContradiction fun h => he (ite_eq_right h)
  have h : edgeCost s N a b n k =
      radBase s N k*(flatWeight s N a b n k -
        if radTurn s N n k ≤ N.sqrt then flatWeight s N a b n k else 0) := by
    rw [edgeCost,ite_eq_left hd,clipped_weight s hN hk]
  have ht : (N.sqrt:ℝ) < radTurn s N n k := by
    by_contra! h1
    exact he (by rw [h,ite_eq_left h1,sub_self,mul_zero])
  rw [ite_eq_right ht.not_ge,sub_zero] at h
  have hv : validCell s N a b n k := by
    by_contra hz
    exact he (by rw [h];simp [flatWeight,hz])
  obtain ⟨h1,h2⟩ := edgeSet_mem s hN hv hd ht
  exact ⟨h1,h2,mem_Icc.mpr ⟨(mem_live.mp hv.2.1).1.1,
    (va_cap s hN hv).2.trans (Nat.sqrt_le_self _)⟩,h⟩

theorem edge_row (s : Sector) {N a b n : ℕ} (hN : 0 < N) (hn : 1 ≤ n) :
    ‖∑ k ∈ rootRange N, edgeCost s N a b n k‖ ≤
      108*(N:ℝ)^((1:ℝ)/4)*(1/(n:ℝ)) := by
  let T := (rootRange N).filter (fun k => edgeCost s N a b n k ≠ 0)
  have hs : T ⊆ edgeSet s n := by
    intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    exact (edge_nonzero s hN hk h).1
  have hsum : (∑ k ∈ rootRange N, edgeCost s N a b n k) =
      ∑ k ∈ T, edgeCost s N a b n k := by
    symm
    exact sum_subset (filter_subset _ _) (fun k hk h => by
      by_contra h0;exact h (mem_filter.mpr ⟨hk,h0⟩))
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ T, 12*(N:ℝ)^((1:ℝ)/4)/n := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk,h⟩ := mem_filter.mp hk
      obtain ⟨_,h2,_,hc⟩ := edge_nonzero s hN hk h
      have hden : (n:ℝ) ≤ (k:ℝ)^((3:ℝ)/4) := by
        have h2' : (n:ℝ)^2 ≤ k := by exact_mod_cast h2
        refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h2' (by norm_num))
        rw [← Real.rpow_natCast_mul (by positivity)]
        exact Real.self_le_rpow_of_one_le (by exact_mod_cast hn) (by norm_num)
      rw [hc,norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (flatWeight_norm s _ _ _ _ _)).trans ?_
      exact (radBase_le s N k).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hden)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : (T.card:ℝ) ≤ 9 := by exact_mod_cast (card_le_card hs).trans (edgeSet_card s n)
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem edge_error (s : Sector) {N a b : ℕ} (hN : 2 ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : a ≤ N.sqrt) :
    |(fieldWave s N a b).im - rootSine s N a (min b N.sqrt)| ≤
      108*U N*(1+Real.log N) := by
  have h1 : 0 < N := by omega
  have hmain :
      fieldWave s N a b -
        (∑ k ∈ rootRange N, radBase s N k * ∑ n ∈ k.divisors,
          binWeight s N a (min b N.sqrt) n k) =
      ∑ n ∈ Icc 1 N, ∑ k ∈ rootRange N, edgeCost s N a b n k := by
    rw [fieldWave,←sum_sub_distrib,sum_comm (s:=Icc 1 N)]
    refine sum_congr rfl fun k hk => ?_
    rw [←mul_sub,←sum_sub_distrib,mul_sum]
    have hk0 : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
    calc
      _ = ∑ n ∈ k.divisors, edgeCost s N a b n k := by
        exact sum_congr rfl fun n hn => (ite_eq_left (Nat.mem_divisors.mp hn).1).symm
      _ = ∑ n ∈ k.divisors ∩ Icc 1 N, edgeCost s N a b n k := by
        symm
        refine sum_subset inter_subset_left (fun n hn hn' => ?_)
        by_contra h
        exact hn' (mem_inter.mpr ⟨hn,(edge_nonzero s h1 hk h).2.2.1⟩)
      _ = _ := by
        refine sum_subset inter_subset_right (fun n hn hn' => ?_)
        have hd : ¬n ∣ k := fun h => hn' (mem_inter.mpr
          ⟨Nat.mem_divisors.mpr ⟨h,hk0.ne'⟩,hn⟩)
        exact ite_eq_right hd
  rw [root_block_coeff s hN ha (le_min hab hcap) ((min_le_left _ _).trans hb)
    (min_le_right _ _),←Complex.sub_im,hmain]
  refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, 108*(N:ℝ)^((1:ℝ)/4)*(1/(n:ℝ)) :=
      sum_le_sum fun n hn => edge_row s h1 (mem_Icc.mp hn).1
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/4 ≤ 131/416)) (by norm_num))
        (sum_Icc_inv_le _ h1) (sum_nonneg fun _ _ => by positivity) (by unfold U;positivity)

theorem field_zero (s : Sector) {N a b : ℕ} (hN : 0 < N) (h : N.sqrt < a) :
    fieldWave s N a b = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have h0 : (∑ n ∈ k.divisors, flatWeight s N a b n k) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    exact ite_eq_right (fun hv => h.not_ge (va_cap s hN hv).1)
  rw [h0,mul_zero]

theorem field_block (s : Sector) {N a b : ℕ} {D : ℝ} (hN : 2 ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hD : tauMajorant N D) :
    |(∑ m ∈ Icc a (min b N.sqrt), if owns s m then saw (arg s N m) else 0)
        - (fieldWave s N a b).im| ≤ 282000*D*U N*(1+Real.log N) := by
  have hd : 1 ≤ D := le_trans (by norm_num) hD.1
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ)≤N)
  have hu : 0 ≤ U N := by unfold U;positivity
  have hd0 : 0 ≤ D := by linarith
  by_cases h : a ≤ N.sqrt
  swap
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty,field_zero s (by omega) (by omega)]
    simp only [Complex.zero_im,sub_zero,abs_zero];positivity
  have h1 := sine_block s hN ha (le_min hab h) ((min_le_left _ _).trans hb)
    (min_le_right _ _) hD
  rw [segment,sum_filter] at h1
  have h2 := sine_to_root s hN ha (le_min hab h) ((min_le_left _ _).trans hb)
    (min_le_right _ _)
  have h3 := edge_error s hN ha hab hb h
  rw [abs_sub_comm] at h3
  refine (abs_sub_le _ (liveSine s N a (min b N.sqrt)) _).trans
    ((add_le_add h1 ((abs_sub_le _ (rootSine s N a (min b N.sqrt)) _).trans
      (add_le_add h2 h3))).trans ?_)
  have h4 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ U N*(1+Real.log N))
  linarith only [h4,show 0 ≤ D*U N*(1+Real.log N) by positivity]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FieldEquivalence -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def skeleton (M : ℕ) : Finset ℕ :=
  if M=0 then ∅ else insert M (skeleton (M/2))
termination_by M
decreasing_by omega

theorem skeleton_bounds {M b : ℕ} (h : b ∈ skeleton M) : 1 ≤ b ∧ b ≤ M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rw [skeleton] at h
    by_cases h0 : M=0
    · simp [h0] at h
    rw [ite_eq_right h0,mem_insert] at h
    rcases h with rfl|h
    · omega
    have hh := ih (M/2) (by omega) h
    omega

theorem skeleton_card (M : ℕ) : (skeleton M).card ≤ Nat.log 2 M + 1 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rw [skeleton]
    by_cases h0 : M=0
    · simp [h0]
    rw [ite_eq_right h0]
    have h1 : M ∉ skeleton (M/2) := fun h => by have := skeleton_bounds h;omega
    rw [card_insert_of_notMem h1]
    by_cases h2 : M=1
    · subst M; rw [show 1/2=(0:ℕ) by norm_num,skeleton];simp
    have h3 := ih (M/2) (by omega)
    have h4 := Nat.log_pos (by norm_num : 1<2) (by omega : 2 ≤ M)
    rw [Nat.log_div_base] at h3
    omega

theorem skeleton_split {M b c : ℕ} (hb : b ∈ skeleton M) (hc : c ∈ skeleton M)
    (hlt : b < c) : b ≤ c/2 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rw [skeleton] at hb hc
    by_cases h0 : M=0
    · simp [h0] at hb
    rw [ite_eq_right h0,mem_insert] at hb hc
    rcases hc with rfl|hc
    · rcases hb with he|hb
      · omega
      exact (skeleton_bounds hb).2
    rcases hb with rfl|hb
    · have hh := skeleton_bounds hc;omega
    exact ih (M/2) (by omega) hb hc

theorem valid_block_unique (s : Sector) {N M b c n k : ℕ}
    (hb : b ∈ skeleton M) (hc : c ∈ skeleton M)
    (hv : validCell s N (b/2+1) b n k) (hw : validCell s N (c/2+1) c n k) : b = c := by
  have h : (b/2+1:ℕ) ≤ c := by exact_mod_cast hv.2.2.2.2.1.trans hw.2.2.2.2.2.1
  have h' : (c/2+1:ℕ) ≤ b := by exact_mod_cast hw.2.2.2.2.1.trans hv.2.2.2.2.2.1
  rcases lt_trichotomy b c with hlt|he|hgt
  · have := skeleton_split hb hc hlt;omega
  · exact he
  have := skeleton_split hc hb hgt;omega

def panel (s : Sector) (N M : ℕ) : ℝ :=
  ∑ b ∈ skeleton M, (fieldWave s N (b/2+1) b).im

theorem panel_error (s : Sector) {N : ℕ} {D : ℝ} (hN : 2 ≤ N) (hD : tauMajorant N D) :
    ∀ M : ℕ, |(∑ m ∈ Icc 1 (min M N.sqrt), if owns s m then saw (arg s N m) else 0)
      - panel s N M| ≤
      282000*D*U N*(1+Real.log N)*(skeleton M).card := by
  let f := fun m : ℕ => if owns s m then saw (arg s N m) else 0
  let B := 282000*D*U N*(1+Real.log N)
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    change |(∑ m ∈ Icc 1 (min M N.sqrt), f m)-panel s N M| ≤ B*(skeleton M).card
    by_cases h0 : M=0
    · subst M;rw [panel,skeleton];simp
    have h1 := ih (M/2) (by omega)
    have h2 : |(∑ m ∈ Icc (M/2+1) (min M N.sqrt), f m) -
        (fieldWave s N (M/2+1) M).im| ≤ B :=
      field_block s hN (by omega) (by omega) (by omega) hD
    have hM : M ∉ skeleton (M/2) := fun h => by have := skeleton_bounds h;omega
    have he : panel s N M = (fieldWave s N (M/2+1) M).im + panel s N (M/2) := by
      unfold panel
      rw [skeleton,ite_eq_right h0,sum_insert hM]
    have hu : Icc 1 (min M N.sqrt) =
        Icc (M/2+1) (min M N.sqrt) ∪ Icc 1 (min (M/2) N.sqrt) := by
      ext i;simp only [mem_union,mem_Icc];omega
    have hd : Disjoint (Icc (M/2+1) (min M N.sqrt)) (Icc 1 (min (M/2) N.sqrt)) := by
      rw [disjoint_left]
      intro i hi hj
      simp only [mem_Icc] at hi hj;omega
    rw [he,hu,sum_union hd,add_sub_add_comm,skeleton,ite_eq_right h0,card_insert_of_notMem hM,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm (B*_)]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

def commonBlocks (X : ℕ) := skeleton (4*X).sqrt
def fixedPanel (s : Sector) (X N : ℕ) := panel s N (4*X).sqrt

theorem panel_total (s : Sector) {X N : ℕ} {D : ℝ} (hN : 2 ≤ N)
    (hNX : N ≤ 4*X) (hD : tauMajorant N D) :
    |oscillation s N-fixedPanel s X N| ≤
      282000*D*U N*(1+Real.log N)*(commonBlocks X).card := by
  have hh := panel_error s hN hD (4*X).sqrt
  have h : N.sqrt ≤ (4*X).sqrt := Nat.sqrt_le_sqrt hNX
  rw [min_eq_right h] at hh
  simpa only [oscillation,row,sum_filter,fixedPanel,commonBlocks] using hh


def panelCost := 282000*(2/Real.log 2)

theorem common_size {X N : ℕ} (hX : 16 ≤ X) (hlo : X ≤ 2*N) :
    ((commonBlocks X).card:ℝ) ≤ 2/Real.log 2*(1+Real.log N) := by
  have hN : 2 ≤ N := by omega
  have ht : (4*X).sqrt ≤ N := by
    have h : 4*X ≤ N^2 := by nlinarith [show 8 ≤ N by omega]
    simpa using Nat.sqrt_le_sqrt h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : ((commonBlocks X).card:ℝ) ≤ (Nat.log 2 (4*X).sqrt:ℝ)+1 := by
    unfold commonBlocks
    exact_mod_cast skeleton_card (4*X).sqrt
  refine (hcard.trans (natLog_add_one_le N (4*X).sqrt hN ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem panel_approx (s : Sector) {X N : ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hlo : X ≤ 2*N) (hhi : N ≤ 4*X) (hD : tauMajorant N D) :
    |oscillation s N-fixedPanel s X N| ≤ panelCost*sineScale N D := by
  have hN : 2 ≤ N := by omega
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hu : 0 ≤ U N := by unfold U; positivity
  refine ((panel_total s hN hhi hD).trans (mul_le_mul_of_nonneg_left
    (common_size hX hlo) (by positivity))).trans_eq ?_
  unfold panelCost sineScale;ring

def circleField (X N : ℕ) : ℝ :=
  -4*(fixedPanel 1 X N - fixedPanel 3 X N + fixedPanel 4 X N - fixedPanel 2 X N)

def divisorField (X N : ℕ) : ℝ := -2*fixedPanel 0 X N

def bothFields (X N : ℕ) : ℝ := max |circleField X N| |divisorField X N|

def fieldConst := 20+16*panelCost

theorem field_pair_approx {X N : ℕ} {D : ℝ} (hX : 16 ≤ X) (hlo : X ≤ 2*N) (hhi : N ≤ 4*X)
    (hD : tauMajorant N D) :
    |circleError N-circleField X N| ≤ fieldConst*sineScale N D ∧
    |divisorError Real.eulerMascheroniConstant N-divisorField X N| ≤ fieldConst*sineScale N D := by
  have hN : 2 ≤ N := by omega
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_nonneg hx
  have hd : 1 ≤ D := le_trans (by norm_num) hD.1
  have hbase : 1 ≤ sineScale N D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hd hu) (one_le_pow₀ (by linarith))
  have g := fun s => panel_approx s hX hlo hhi hD
  obtain ⟨h0,h0'⟩ := abs_le.mp (g 0)
  obtain ⟨h1a,h1'⟩ := abs_le.mp (g 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (g 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (g 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (g 4)
  have hc := circle_polar h1
  have hdel := abs_divisorError_add_sawSum_le N h1
  rw [plain_eq] at hdel
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hdel
  unfold fieldConst circleField divisorField
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem field_error_eps {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ X N : ℕ, 16 ≤ X → X ≤ 2*N → N ≤ 4*X →
      |bothErrors N-bothFields X N| ≤ B*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,ht⟩ := tauMajorant_exists hd
  have hc : 0 < C := by linarith
  have hs : 0 < fieldConst := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold fieldConst panelCost;positivity
  refine ⟨fieldConst*C*(1+1/δ)^2,by positivity,fun X N hX hlo hhi => ?_⟩
  have hN : 2 ≤ N := by omega
  have hx : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 0 < U N := by unfold U;positivity
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  have hlog := Real.log_nonneg h1
  let D := C*(N:ℝ)^δ
  have hd0 : 0 < D := by unfold D; positivity
  obtain ⟨hc',hd'⟩ := field_pair_approx hX hlo hhi (ht N hN)
  have hR := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hc')
  have hD := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hd')
  have herr : |bothErrors N-bothFields X N| ≤ fieldConst*sineScale N D := by
    unfold bothErrors bothFields D
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,add_max]
      apply max_le
      · exact le_trans (by linarith only [hR.1]) (le_max_left _ _)
      · exact le_trans (by linarith only [hD.1]) (le_max_right _ _)
    · rw [sub_le_iff_le_add,add_max]
      apply max_le
      · exact le_trans (by linarith only [hR.2]) (le_max_left _ _)
      · exact le_trans (by linarith only [hD.2]) (le_max_right _ _)
  refine herr.trans ?_
  unfold sineScale
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlg 2)
      (by positivity : 0 ≤ D * U N)) hs.le).trans_eq ?_
  have heq : ((N:ℝ)^δ)^3 = (N:ℝ)^ε := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hx.le]
    congr 1
    unfold δ;push_cast;ring
  unfold D U
  rw [Real.rpow_add hx,← heq]
  ring

/-- The two *real signed scalar* tests at a point, after summing all live
    frequencies, all halving blocks and the actual four-sector circle signs. -/
def FieldGridControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      bothFields X (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem frozen_iff_field_grid : Frozen ↔ FieldGridControl := by
  rw [frozen_iff_hotGridControl]
  constructor
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := field_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hhi := (mem_filter.mp hj).2.2
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ _ hX hlo hhi)).1]
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := field_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hhi := (mem_filter.mp hj).2.2
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ _ hX hlo hhi)).2]


end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
