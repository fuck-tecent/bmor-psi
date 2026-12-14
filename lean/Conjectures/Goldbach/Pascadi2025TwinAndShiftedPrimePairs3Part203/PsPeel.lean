import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPosition
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLeaf
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsChoices
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealGrid
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPeel
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount

section PsNodeScope

noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh WangSieve Dyadic2k.RI
open WuChen (hits)
open scoped Classical

def wtList (n : ℕ) (xs : List ℕ) : ℝ := (xs.map (wt (ix n))).prod
def val (k n : ℕ) (xs : List ℕ) (o : Bool) (z : ℝ) (N : ℕ) : ℝ :=
  if o then PS.target k (ix n) N xs z else - PS.target k (ix n) N xs z
def ideal (o : Bool) (R z : ℝ) := if o then WuChen.Ideal.plus R z else WuChen.Ideal.minus R z
def cap (o : Bool) (R z : ℝ) := if o then min z (R/3) else z
def value (t : Table) (o : Bool) (R s z : ℝ) :=
  ideal o R z + 4/R * (pot t o (s/R) (R/z) / 100000000)
def charge (k n : ℕ) (xs : List ℕ) (N : ℕ) : ℝ :=
  ∑ m ∈ dom N, ArithmeticFunction.vonMangoldt m *
    ((xs.map fun i => hits (cellPrimes (ix n) N i) (m-2*k)).prod *
      (sieveSetIndicator (primeSet h N) (m-2*k) *
        ∑ i ∈ cells (ix n) h a, hits (cellPrimes (ix n) N i) (m-2*k) *
          (hits (cellPrimes (ix n) N i) (m-2*k) - 1)))

def Pay (k n : ℕ) (xs : List ℕ) (F : ℕ → ℝ) (v C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Special k N →
    F N ≤ (v * wtList n xs + δ) * base N + C * charge k n xs N

structure Path (n : ℕ) (xs : List ℕ) (z : ℝ) : Prop where
  nodup : xs.Nodup
  mesh : Edge (ix n) z
  low : h ≤ z
  high : z ≤ b
  order : ∀ i ∈ xs, z ≤ bot (ix n) i
  bound : ∀ i ∈ xs, top (ix n) i ≤ a

structure Node (n : ℕ) (xs : List ℕ) (o : Bool) (R s z : ℝ) extends Path n xs z where
  pos : Position (ix n) xs R s
  room : h ≤ R
  size : R + (if o then 2 else 3) * z ≤ D
  valid : o = false → 2*z ≤ R ∧ (z ≤ s ∨ 4*z ≤ 2*R-s)

def Rec (t : Table) (k n : ℕ) (R₀ ε C : ℝ) : Prop :=
  ∀ (xs : List ℕ) (o : Bool) (R s z : ℝ), Node n xs o R s z → R ≤ R₀ →
    Pay k n xs (val k n xs o z) (value t o R s z + ε) C

def price (t : Table) (x y : ℝ) :=
  let R := D-x-y
  let X := pot t true ((a-x)/R) (R/y)
  let Y := pot t true ((a-y)/R) (R/y)
  4/R * ((if x ≤ 3*ξ/16 then min X Y else X) / 100000000)

def rho (x : ℝ) := if x ≤ b then (1:ℝ) else 1/2
def nextZ (n i : ℕ) := min b (bot (ix n) i)

end PS.DP
end

end PsNodeScope

section PsChargesScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from WuExact.lean (max_hits) and WuPeel.lean by Goldbach-Proofs
contributors, tazocin, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
Use the smaller lower endpoint and count divisors of the shifted argument
on the truncated interval, uniformly over prefixes and upper cutoffs.
-/

noncomputable section
namespace PS.DP
open Filter Finset WangSieve WuChen.Mesh
open WuChen.Peel (I X pair I_nn X_nn pair_nn sum_X)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

private def chargeAt (k n N m : ℕ) (xs : List ℕ) : ℝ :=
  vonMangoldt m * ((xs.map (X (ix n) N (m-2*k))).prod *
    (I N (m-2*k) h * ∑ i ∈ cells (ix n) h a, pair (ix n) N (m-2*k) i))

private theorem chargeAt_nn (k n N m : ℕ) (xs : List ℕ) : 0 ≤ chargeAt k n N m xs := by
  refine mul_nonneg vonMangoldt_nonneg (mul_nonneg (List.prod_nonneg ?_)
    (mul_nonneg (I_nn ..) (sum_nonneg fun _ _ => pair_nn ..)))
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact X_nn ..

private theorem chargeAt_snoc (k n N m : ℕ) (xs : List ℕ) (i : ℕ) :
    chargeAt k n N m (xs ++ [i]) = X (ix n) N (m-2*k) i * chargeAt k n N m xs := by
  rw [chargeAt,chargeAt,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
  ring

theorem charge_nn (k n : ℕ) (xs : List ℕ) (N : ℕ) : 0 ≤ charge k n xs N :=
  sum_nonneg fun m _ => chargeAt_nn k n N m xs

theorem charge_nil (k n N : ℕ) : charge k n [] N = closePairs k (ix n) N := by
  simp only [charge,closePairs,cellPrimes,List.map_nil,List.prod_nil,one_mul,mul_assoc]

private theorem max_hits {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hmN : m < N) (n : ℕ) :
    ∑ i ∈ cells (ix n) h a, X (ix n) N m i ≤ 20000 := by
  rw [sum_X hN.le (PS.edge_h n) (PS.edge_a n)
    (by norm_num [h]) (by norm_num [h,a]) (by norm_num [a])]
  let S := (band h a N).filter fun q => q ∣ m
  change (S.card:ℝ) ≤ 20000
  have hsub : S ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨ha,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(band_mem.mp ha).1,hd,hm.ne'⟩
  by_contra! hbad
  have hN1 : (1:ℝ) < N := by exact_mod_cast hN
  have hh : (1:ℝ) ≤ h * S.card := by unfold h; linarith only [hbad]
  have hmn : (N:ℝ) ≤ m := by
    calc
      (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(h*S.card) := Real.rpow_le_rpow_of_exponent_le hN1.le hh
      _ = ∏ _q ∈ S, (N:ℝ)^h := by
        rw [prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      _ ≤ ∏ q ∈ S, (q:ℝ) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        exact fun _ hq => (band_mem.mp (mem_filter.mp hq).1).2.2.2.1.le
      _ ≤ (m:ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hm
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)))
  exact hmN.not_ge (Nat.cast_le.mp hmn)

theorem charge_step (k n : ℕ) (hk : 1 ≤ k) (xs : List ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℝ, u ≤ a →
      ∑ i ∈ cells (ix n) h u, charge k n (xs ++ [i]) N ≤ 20000 * charge k n xs N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99999/100000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop ((2*k:ℕ):ℝ)] with N hc u hu
  have hcut : 2*k ≤ cut N := Nat.le_floor hc
  have hsub : cells (ix n) h u ⊆ cells (ix n) h a := by
    intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_cells.mp hi
    exact mem_cells.mpr ⟨h₁,h₂,h₃,h₄.trans hu⟩
  change (∑ i ∈ cells (ix n) h u, ∑ m ∈ dom N, chargeAt k n N m (xs ++ [i])) ≤
    20000 * ∑ m ∈ dom N, chargeAt k n N m xs
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,hmN⟩ := mem_Ioc.mp hm
  have hm' := hcut.trans_lt hm
  have hb := max_hits (N := N) (m := m-2*k) (by omega) (by omega) (by omega) n
  simp_rw [chargeAt_snoc]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => X_nn ..)).trans hb) (chargeAt_nn ..)

end PS.DP
end

end PsChargesScope

section PsDropScope

namespace PS.DP
open Filter WuChen.Mesh
open scoped Topology

/-- The first interval formula has a uniform error bound even without
an upper bound on the residual level. The factor d cancels in the ratio. -/
private theorem drop_log {d x y : ℝ} (hy : 0 < y) (hyx : y < x)
    (hd : 2*x ≤ d) :
    4/d * (Real.log ((d-y)/y) - Real.log ((d-x)/x)) ≤
      4*(x-y)/(y*(d-x)) := by
  have hx := hy.trans hyx
  have hd' : 0 < d := by linarith
  have hdx : 0 < d-x := by linarith
  have hdy : 0 < d-y := by linarith
  have hA := div_pos hdy hy
  have hB := div_pos hdx hx
  rw [← Real.log_div hA.ne' hB.ne']
  calc
    _ ≤ 4/d * (((d-y)/y)/((d-x)/x) - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hA hB)) (by positivity)
    _ = _ := by field_simp; ring

private theorem drop_cell {R x y E ε : ℝ} (he : 0 < ε)
    (hy : h ≤ y) (hyx : y < x) (hs : x-y ≤ h/5)
    (he' : 4*(x-y) ≤ ε*(h*h)) (hr : 3*x ≤ R) (hr' : R/x ≤ 4)
    (hE : 100000000 * Real.log (R/x-2) ≤ E) :
    0 ≤ ideal false (R-x) y + 4/(R-x)*(E/100000000) + ε := by
  have hp : 0 < h := by norm_num [h]
  have hyp := hp.trans_le hy
  have hx := hyp.trans hyx
  have h2 : 2*x ≤ R-x := by linarith
  have h4 : R-x ≤ 4*y := by linarith [(div_le_iff₀ hx).mp hr']
  have hd : h ≤ R-x-x := by linarith
  have hd' := hp.trans_le hd
  have hpos : 0 < R-x := by linarith
  have hlog := (drop_log hyp hyx h2).trans
    ((div_le_iff₀ (mul_pos hyp hd')).mpr (he'.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hy hd hp.le hyp.le) he.le)))
  have heq : (R-x-x)/x = R/x - 2 := by field_simp; ring
  rw [heq, mul_sub] at hlog
  have hcost : Real.log (R/x-2) ≤ E/100000000 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)).mpr (by linarith only [hE])
  change 0 ≤ WuChen.Ideal.minus (R-x) y + _ + _
  rw [WuChen.Ideal.minus_first hyp (by linarith) h4]
  linarith only [hlog, mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ 4/(R-x))]

theorem drop_estimate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : ℝ) (i : ℕ) (E : ℝ),
      h ≤ bot (ix n) i → 3*top (ix n) i ≤ R → R/top (ix n) i ≤ 4 →
      100000000 * Real.log (R/top (ix n) i-2) ≤ E →
      0 ≤ ideal false (R-top (ix n) i) (bot (ix n) i) +
        4/(R-top (ix n) i)*(E/100000000) + ε := by
  have hp : 0 < h := by norm_num [h]
  have hst : Tendsto (fun n => step (ix n)) atTop (𝓝 0) := step_zero.comp ix_tendsto
  filter_upwards [hst.eventually (gt_mem_nhds (by positivity : 0 < h/5)),
    hst.eventually (gt_mem_nhds (by positivity : 0 < ε*(h*h)/4))] with n hs hs'
  intro R i E hy hr hr' hE
  have hxy : top (ix n) i - bot (ix n) i = step (ix n) := by unfold bot; ring
  refine drop_cell he hy (bot_lt _ _) ?_ ?_ hr hr' hE
  · exact hxy.le.trans hs.le
  · rw [hxy]
    change step (ix n) < ε*(h*h)/4 at hs'
    linarith only [hs']

end PS.DP

end PsDropScope

section PsPeelScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin, WuPeel.lean and
WuExact.lean, 179912877bbcea1146409ff2eb00f3fa9d2e7521. Use the lower
endpoint and mesh of the fixed shift sieve. Sum pointwise estimates with
the cell multiplicities and von Mangoldt weights on the truncated interval.
-/

noncomputable section
namespace PS.DP
open Filter Finset WangSieve WuChen.Mesh Dyadic2k.RI
open WuChen.Peel (I X pair I_nn I_mono X_nn pair_nn sum_X telescope)
open WuChen (hits)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {n N i : ℕ} {xs : List ℕ} {u z : ℝ}

private theorem low_pos : 0 < h := by norm_num [h]
private theorem low_mid : h < b := by norm_num [h,b]
private theorem mid_high : b < a := by norm_num [b,a]
private theorem high_one : a < 1 := by norm_num [a]

private def penalty (n N m : ℕ) : ℝ :=
  I N m h * ∑ i ∈ cells (ix n) h a, pair (ix n) N m i

private theorem penalty_nn (n N m : ℕ) : 0 ≤ penalty n N m :=
  mul_nonneg (I_nn ..) (sum_nonneg fun i _ => pair_nn (ix n) N m i)

private theorem incident (hN : 1 ≤ N) (hle : h ≤ bot n i) (m : ℕ) :
    -(X n N m i * I N m (bot n i)) ≤ I N m (top n i) - I N m (bot n i) ∧
    I N m (top n i) - I N m (bot n i) ≤
      -(X n N m i * I N m (bot n i)) + I N m h * pair n N m i := by
  let S := (band (bot n i) (top n i) N).filter (fun p => p ∣ m)
  have hx : X n N m i = (S.card:ℝ) := rfl
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have hsize : 1 ≤ X n N m i := by
      rw [hx]
      exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨p,hp⟩))
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    have htop : I N m (top n i) = 0 := by
      unfold I sieveSetIndicator
      exact ite_eq_right fun hu => hu p (mem_sdiff.mp hm).1 hd
    rw [htop]
    have hn := I_nn N m (bot n i)
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hsize hn]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (I_mono hN hle m) (pair_nn n N m i)))
    unfold pair
    linarith only [mul_nonneg hn (sq_nonneg (X n N m i - 1))]
  have hzero : X n N m i = 0 := by rw [hx,not_nonempty_iff_eq_empty.mp hs];simp
  have heq : I N m (top n i) = I N m (bot n i) := by
    apply le_antisymm (I_mono hN (bot_lt n i).le m)
    unfold I sieveSetIndicator
    split
    · rename_i hbot
      have ht : ∀ q ∈ primeSet (top n i) N, ¬ q ∣ m := by
        intro q hq hd
        by_cases hh : q ∈ primeSet (bot n i) N
        · exact hbot q hh hd
        exact hs ⟨q,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,hh⟩,hd⟩⟩
      rw [ite_eq_left ht]
    split <;> norm_num
  simp [heq,pair,hzero]

private theorem negative (hN : 1 ≤ N) (he : Edge (ix n) z) (hz : h ≤ z) (hu : z ≤ 1) (m : ℕ) :
    -I N m z ≤ -I N m h + ∑ i ∈ cells (ix n) h z, X (ix n) N m i * I N m (bot (ix n) i) := by
  have hs := sum_le_sum (s := cells (ix n) h z) (fun i hi =>
    (incident hN (bot_ge (PS.edge_h n) hi) m).1)
  rw [sum_neg_distrib,telescope (PS.edge_h n) he low_pos.le hz hu] at hs
  linarith only [hs]

private theorem positive (hN : 1 ≤ N) (n m : ℕ) (hu : u ≤ a) (huz : u ≤ z) (hz : h ≤ z) :
    I N m z ≤ I N m h + (∑ i ∈ cells (ix n) h u, X (ix n) N m i * (-I N m (bot (ix n) i))) +
      penalty n N m := by
  by_cases hlu : h ≤ u
  · obtain ⟨v,_,hvu,_,ht⟩ := WuChen.Ideal.grid_tel (PS.edge_h n) low_pos.le hlu (hu.trans high_one.le)
    have hs := sum_le_sum (s := cells (ix n) h u) (fun i hi =>
      (incident hN (bot_ge (PS.edge_h n) hi) m).2)
    rw [ht (I N m),sum_add_distrib,← mul_sum] at hs
    have hd : cells (ix n) h u ⊆ cells (ix n) h a := fun i hi =>
      mem_cells.mpr ⟨(mem_cells.mp hi).1,(mem_cells.mp hi).2.1,(mem_cells.mp hi).2.2.1,
        (mem_cells.mp hi).2.2.2.trans hu⟩
    have hh : I N m h * ∑ i ∈ cells (ix n) h u, pair (ix n) N m i ≤ penalty n N m :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hd
        (fun i _ _ => pair_nn (ix n) N m i)) (I_nn ..)
    simp only [mul_neg]
    linarith only [hs,hh,I_mono hN (hvu.trans huz) m]
  have he : cells (ix n) h u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hlu ((mem_cells.mp hi).2.2.1.le.trans (mem_cells.mp hi).2.2.2)
  rw [he,sum_empty,add_zero]
  exact (I_mono hN hz m).trans (le_add_of_nonneg_right (penalty_nn ..))

private theorem cells_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ cells (ix n) h a, f i = (∑ i ∈ cells (ix n) h b, f i) + ∑ i ∈ cells (ix n) b a, f i := by
  have hd : Disjoint (cells (ix n) h b) (cells (ix n) b a) := by
    exact disjoint_left.mpr fun _ hi hj =>
      (mem_cells.mp hj).2.2.1.not_ge (mem_cells.mp hi).2.2.2
  have he : cells (ix n) h a = cells (ix n) h b ∪ cells (ix n) b a := by
    ext i
    rw [mem_union,mem_cells,mem_cells,mem_cells]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      rcases le_or_gt (top (ix n) i) b with hg|hg
      · exact Or.inl ⟨h1,h2,h3,hg⟩
      exact Or.inr ⟨h1,h2,hg,h4⟩
    rintro (⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩)
    · exact ⟨h1,h2,h3,h4.trans mid_high.le⟩
    exact ⟨h1,h2,low_mid.trans h3,h4⟩
  rw [he,sum_union hd]

private def signI (o : Bool) (N m : ℕ) (z : ℝ) :=
  if o then I N m z else -I N m z

private theorem ordinary_expand (p : Path n xs z) (o : Bool) (hu : u ≤ z)
    (hn : o = false → u = z) (hN : 1 ≤ N) (m : ℕ) :
    signI o N m z ≤ signI o N m h +
      (∑ i ∈ cells (ix n) h u, X (ix n) N m i * signI (!o) N m (bot (ix n) i)) +
      penalty n N m := by
  cases o with
  | true => exact positive hN n m (hu.trans (p.high.trans mid_high.le)) hu p.low
  | false =>
    rw [hn rfl]
    exact (negative hN p.mesh p.low (p.high.trans (mid_high.le.trans high_one.le)) m).trans
      (le_add_of_nonneg_right (penalty_nn ..))

private theorem root_expand (hN : 1 ≤ N) (n m : ℕ) :
    term N m ≤ I N m h +
      (∑ i ∈ cells (ix n) h a, rho (top (ix n) i) *
        (X (ix n) N m i * (-I N m (nextZ n i)))) + penalty n N m := by
  let f := fun i => rho (top (ix n) i) * (X (ix n) N m i * (-I N m (nextZ n i)))
  have lo : ∑ i ∈ cells (ix n) h b, f i =
      ∑ i ∈ cells (ix n) h b, X (ix n) N m i * (-I N m (bot (ix n) i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hu := (mem_cells.mp hi).2.2.2
    have he : min b (bot (ix n) i) = bot (ix n) i := min_eq_right ((bot_lt _ _).le.trans hu)
    simp only [f,rho,nextZ,he,ite_eq_left hu,one_mul]
  have high : ∑ i ∈ cells (ix n) b a, f i = -(hits (band b a N) m * I N m b / 2) := by
    rw [← sum_X hN (PS.edge_b n) (PS.edge_a n) (low_pos.trans low_mid).le mid_high.le
      high_one.le m, sum_mul, Finset.sum_div,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hu := (mem_cells.mp hi).2.2.1
    have he : min b (bot (ix n) i) = b := min_eq_left (bot_ge (PS.edge_b n) hi)
    simp only [f,rho,nextZ,he,ite_eq_right hu.not_ge]
    ring
  rw [cells_split n f,lo,high]
  change I N m b * (1 - hits (band b a N) m / 2) ≤ _
  linarith only [positive hN n m mid_high.le le_rfl low_mid.le]

private def coeff (k n N : ℕ) (xs : List ℕ) (m : ℕ) :=
  vonMangoldt m * (xs.map (X (ix n) N (m-2*k))).prod

private theorem coeff_nn (k n N : ℕ) (xs : List ℕ) (m : ℕ) : 0 ≤ coeff k n N xs m := by
  apply mul_nonneg vonMangoldt_nonneg
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact X_nn ..

private theorem coeff_snoc (k n N : ℕ) (xs : List ℕ) (i m : ℕ) :
    coeff k n N (xs ++ [i]) m = coeff k n N xs m * X (ix n) N (m-2*k) i := by
  simp [coeff,mul_assoc]

private theorem val_eq (k n : ℕ) (xs : List ℕ) (o : Bool) (z : ℝ) (N : ℕ) :
    val k n xs o z N = ∑ m ∈ dom N, coeff k n N xs m * signI o N (m-2*k) z := by
  cases o <;> simp only [val,signI,Bool.false_eq_true,ite_false,ite_true,target,coeff,
    mul_assoc,mul_neg,sum_neg_distrib] <;> rfl

private theorem charge_eq (k n N : ℕ) (xs : List ℕ) :
    charge k n xs N = ∑ m ∈ dom N, coeff k n N xs m * penalty n N (m-2*k) := by
  simp only [coeff,mul_assoc]
  rfl

theorem val_zero (k n : ℕ) (xs : List ℕ) (z : ℝ) (N : ℕ) : val k n xs false z N ≤ 0 := by
  rw [val_eq]
  exact sum_nonpos fun m _ => mul_nonpos_of_nonneg_of_nonpos (coeff_nn ..)
    (neg_nonpos.mpr (I_nn ..))

theorem val_anti (k n : ℕ) (xs : List ℕ) {N : ℕ} (hN : 1 ≤ N) :
    Antitone (fun z => val k n xs true z N) := by
  intro x y hxy
  change val k n xs true y N ≤ val k n xs true x N
  rw [val_eq, val_eq]
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (I_mono hN hxy _) (coeff_nn ..)

private theorem sum_expand (k n : ℕ) (xs : List ℕ) (o : Bool) (u : ℝ)
    (g : ℕ → ℝ) (r z' : ℕ → ℝ)
    (hpt : ∀ m, g m ≤ signI o N m h +
      (∑ i ∈ cells (ix n) h u, r i *
        (X (ix n) N m i * signI (!o) N m (z' i))) + penalty n N m) :
    (∑ m ∈ dom N, coeff k n N xs m * g (m-2*k)) ≤ val k n xs o h N +
      (∑ i ∈ cells (ix n) h u, r i * val k n (xs ++ [i]) (!o) (z' i) N) +
      charge k n xs N := by
  simp_rw [val_eq, charge_eq]
  refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hpt (m-2*k))
    (coeff_nn k n N xs m)).trans_eq ?_
  simp only [mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s := dom N) (t := cells (ix n) h u)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl ?_)) rfl
  intro i _
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_snoc]
  ring

theorem val_peel (k : ℕ) (p : Path n xs z) (o : Bool) {u : ℝ}
    (hu : u ≤ z) (hn : o = false → u = z) {N : ℕ} (hN : 1 ≤ N) :
    val k n xs o z N ≤ val k n xs o h N +
      (∑ i ∈ cells (ix n) h u, val k n (xs ++ [i]) (!o) (bot (ix n) i) N) +
       charge k n xs N := by
  rw [val_eq]
  simpa only [one_mul] using sum_expand (N := N) k n xs o u
    (fun m => signI o N m z) (fun _ => 1) (bot (ix n))
    (fun m => by simpa only [one_mul] using ordinary_expand p o hu hn hN m)

theorem initial_peel (k n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    signed k N ≤ val k n [] true h N +
      (∑ i ∈ cells (ix n) h a, rho (top (ix n) i) * val k n [i] false (nextZ n i) N) +
        charge k n [] N := by
  simpa only [signed,coeff,List.map_nil,List.prod_nil,mul_one,List.nil_append,Bool.not_true]
    using sum_expand (N := N) k n [] true a (term N) (fun i => rho (top (ix n) i)) (nextZ n)
      (root_expand hN n)

end PS.DP
end

end PsPeelScope

section PsPathRootScope

/-! The initial two primes have a second placement when the larger one
fits in the first two columns. Choose the placement with lower table cost. -/

namespace PS.DP
open WuChen.Mesh

variable {n i : ℕ} {t : Table}

theorem one_pos (hi : i ∈ cells (ix n) h a) :
    Position (ix n) [i] (D-top (ix n) i) (a-top (ix n) i) :=
  (Position.empty (ix n)).putS (mem_cells.mp hi).2.2.2

private theorem second_path (hi : i ∈ cells (ix n) h a)
    {j : ℕ} (hj : j ∈ cells (ix n) h (nextZ n i)) :
    Path n [i,j] (bot (ix n) j) := by
  have hji : top (ix n) j ≤ bot (ix n) i :=
    (mem_cells.mp hj).2.2.2.trans (min_le_right _ _)
  have hjb : top (ix n) j ≤ b :=
    (mem_cells.mp hj).2.2.2.trans (min_le_left _ _)
  have hia := (mem_cells.mp hi).2.2.2
  have hja := (hji.trans (bot_lt _ _).le).trans hia
  have hne := (top_gap_iff.mp hji).ne'
  refine ⟨by simp [hne], edge_bot (mem_cells.mp hj).1, bot_ge (PS.edge_h n) hj,
    (bot_lt _ _).le.trans hjb, ?_, ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro k (rfl|rfl)
    · exact (bot_lt _ _).le.trans hji
    · exact le_rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro k (rfl|rfl)
    · exact hia
    · exact hja

theorem two_node (ht : Checked t) (hi : i ∈ cells (ix n) h a)
    {j : ℕ} (hj : j ∈ cells (ix n) h (nextZ n i)) :
    let x := top (ix n) i
    let y := top (ix n) j
    ∃ s, Node n [i,j] true (D-x-y) s (bot (ix n) j) ∧
      value t true (D-x-y) s (bot (ix n) j) ≤
        ideal true (D-x-y) (bot (ix n) j) + price t x y := by
  intro x y
  let z := bot (ix n) j
  let R := D-x-y
  have hx : x ≤ a := (mem_cells.mp hi).2.2.2
  have hy : y ≤ b := (mem_cells.mp hj).2.2.2.trans (min_le_left _ _)
  have hyx : y ≤ x :=
    ((mem_cells.mp hj).2.2.2.trans (min_le_right _ _)).trans (bot_lt _ _).le
  have hzy : z ≤ y := (bot_lt _ _).le
  have hz : 0 < z := lt_of_lt_of_le (by norm_num [h] : 0 < h) (bot_ge (PS.edge_h n) hj)
  have hR : h ≤ R := by
    unfold R
    linarith only [hx, hy, show a + b + h ≤ D by norm_num [a,b,h,D]]
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num [h] : 0 < h) hR
  have hnode (s : ℝ) (hs : Position (ix n) [i,j] R s) : Node n [i,j] true R s z := by
    refine ⟨second_path hi hj,hs,hR,?_,by simp⟩
    change D-x-y+2*z ≤ D
    linarith only [hzy,hyx]
  have hfirst : Position (ix n) [i,j] R (a-x) := by
    apply (one_pos hi).putB (i := j)
    change 2*y ≤ D-x-(a-x)
    linarith only [hy, show 2*b ≤ D-a by norm_num [b,D,a]]
  let cost := fun s => pot t true (s/R) (R/y)
  have pick : ∃ s, Position (ix n) [i,j] R s ∧
      cost s ≤ (if x ≤ 3*ξ/16 then min (cost (a-x)) (cost (a-y)) else cost (a-x)) := by
    split
    next hsmall =>
      rcases le_total (cost (a-x)) (cost (a-y)) with hle|hle
      · exact ⟨a-x,hfirst,le_min le_rfl hle⟩
      · have hfit : 2*top (ix n) i ≤ D-a := by
          change 2*x ≤ D-a
          linarith only [hsmall, show 2*(3*ξ/16) = D-a by norm_num [ξ,D,a]]
        exact ⟨a-y,((Position.empty (ix n)).putB hfit).putS (i := j) (hyx.trans hx),
          le_min hle le_rfl⟩
    next => exact ⟨a-x,hfirst,le_rfl⟩
  obtain ⟨s,hpos,hpay⟩ := pick
  refine ⟨s,hnode s hpos,?_⟩
  have hpot := pot_anti ht true (s/R) (div_le_div_of_nonneg_left hRp.le hz hzy)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hpot.trans hpay) (by norm_num : (0:ℝ) ≤ 100000000))
    (by positivity : 0 ≤ 4/R)) _

end PS.DP

end PsPathRootScope

section PsPathsScope

namespace PS.DP
open Filter Finset WangSieve WuChen.Mesh

variable {n i : ℕ} {xs : List ℕ} {o : Bool} {R s z : ℝ}

theorem Path.wt_nn (p : Path n xs z) : 0 ≤ wtList n xs := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact sub_nonneg.mpr (Real.log_le_log
    ((show 0 < h by norm_num [h]).trans_le (p.low.trans (p.order j hj))) (bot_lt _ _).le)

theorem Path.snoc (p : Path n xs z) (hi : i ∈ cells (ix n) h z) :
    Path n (xs ++ [i]) (bot (ix n) i) := by
  have ht := (mem_cells.mp hi).2.2.2
  have hb := (bot_lt (ix n) i).trans_le ht
  refine ⟨?_, edge_bot (mem_cells.mp hi).1, bot_ge (PS.edge_h n) hi,
    hb.le.trans p.high, ?_, ?_⟩
  · rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
    exact ⟨fun hmem => hb.not_ge (p.order i hmem), p.nodup⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hb.le.trans (p.order j hj)
    · obtain rfl := List.mem_singleton.mp hj
      exact le_rfl
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact p.bound j hj
    · obtain rfl := List.mem_singleton.mp hj
      exact ht.trans (p.high.trans (by norm_num [b, a]))

private theorem place_child (p : Position (ix n) xs R s)
    (hr : 0 < R) (hx : 0 < top (ix n) i)
    {u : ℝ} (hc : Child o (s/R) (R / top (ix n) i) u) :
    ∃ s', Position (ix n) (xs ++ [i]) (R-top (ix n) i) s' ∧
      s' / (R-top (ix n) i) = u := by
  have hc' := hc.1
  have frac (y : ℝ) : y / R * (R / top (ix n) i) = y / top (ix n) i := by
    field_simp
  rw [one_sub_div hr.ne', frac, frac, div_sub_one hx.ne', div_sub_one hx.ne',
    div_div_div_cancel_right₀ hx.ne', div_div_div_cancel_right₀ hx.ne'] at hc'
  rcases hc' with ⟨hs,hu⟩ | ⟨hb,hu⟩
  · exact ⟨_, p.putS ((one_le_div hx).mp hs), hu.symm⟩
  · exact ⟨_, p.putB ((le_div_iff₀ hx).mp hb), hu.symm⟩

private theorem after_child {x y t : ℝ} (hx : 0 < x) (hy : y ≤ x) (hr : 3*x ≤ R)
    (ha : AfterOK (t / (R-x)) (R / x - 1)) :
    2*y ≤ R-x ∧ (y ≤ t ∨ 4*y ≤ 2*(R-x)-t) := by
  have hR : 0 < R-x := by linarith
  have frac (w : ℝ) : w / (R-x) * ((R-x) / x) = w / x := by
    field_simp
  unfold AfterOK at ha
  rw [div_sub_one hx.ne', sub_mul, frac, ← mul_div_assoc, ← sub_div] at ha
  refine ⟨by linarith, ?_⟩
  rcases ha with ha | ha
  · exact Or.inl (hy.trans ((one_le_div hx).mp ha))
  · exact Or.inr (by linarith only [hy, (le_div_iff₀ hx).mp ha])

theorem Node.next (p : Node n xs o R s z) (hi : i ∈ cells (ix n) h (cap o R z))
    {u : ℝ} (hc : Child o (s/R) (R / top (ix n) i) u) :
    ∃ s', Node n (xs ++ [i]) (!o) (R-top (ix n) i) s' (bot (ix n) i) ∧
      s' / (R-top (ix n) i) = u := by
  have ht := (mem_cells.mp hi).2.2.2
  have hh : 0 < h := by norm_num [h]
  have hx := hh.trans (mem_cells.mp hi).2.2.1
  have hb := (bot_lt (ix n) i).le
  have hz : top (ix n) i ≤ z :=
    ht.trans (by cases o <;> simp [cap])
  have h3 (ho : o = true) : 3 * top (ix n) i ≤ R := by
    simp only [ho, cap, ite_true] at ht
    linarith only [(le_min_iff.mp ht).2]
  have h2 : 2 * top (ix n) i ≤ R := by
    cases o
    · linarith only [(p.valid rfl).1, hz]
    · linarith only [h3 rfl, hx]
  obtain ⟨t,pt,hu⟩ := place_child p.pos (hh.trans_le p.room) hx hc
  have hj := p.toPath.snoc (i := i) (mem_cells.mpr
    ⟨(mem_cells.mp hi).1, (mem_cells.mp hi).2.1, (mem_cells.mp hi).2.2.1, hz⟩)
  refine ⟨t, ⟨hj, pt, by linarith only [h2, hj.low, hb], ?_, ?_⟩, hu⟩
  · have hsize := p.size
    cases o <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true] at hsize ⊢ <;> linarith only [hsize, hz, hb, hx]
  · intro ho
    have ho' : o = true := by simpa using ho
    exact after_child hx hb (h3 ho') (hu.symm ▸ hc.2 ho')

theorem path_zero (n : ℕ) : Path n [] b := by
  exact ⟨by simp, PS.edge_b n, by norm_num [h, b], le_rfl, by simp, by simp⟩

theorem path_one (hi : i ∈ cells (ix n) h a) : Path n [i] (nextZ n i) := by
  unfold nextZ
  refine ⟨by simp, ?_, le_min (by norm_num [h,b]) (bot_ge (PS.edge_h n) hi),
    min_le_left _ _, ?_, ?_⟩
  · rcases le_total b (bot (ix n) i) with hb | hb
    · rw [min_eq_left hb]
      exact PS.edge_b n
    · rw [min_eq_right hb]
      exact edge_bot (mem_cells.mp hi).1
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact min_le_right _ _
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact (mem_cells.mp hi).2.2.2

end PS.DP

end PsPathsScope

section PsPayScope

/- Combine a finite mesh of child bounds using one common error allowance. -/
namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {k n : ℕ} {xs : List ℕ} {F : ℕ → ℝ} {u v C : ℝ}

theorem Pay.mono {w E : ℝ} (p : Pay k n xs F v C) (hx : 0 ≤ wtList n xs)
    (hv : v ≤ w) (hc : C ≤ E) : Pay k n xs F w E := by
  intro δ hδ
  filter_upwards [p δ hδ, eventually_gt_atTop 1] with N hp hN hS
  exact (hp hS).trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hv hx) le_rfl)
      (base_pos universal_half hN).le)
    (mul_le_mul_of_nonneg_right hc (charge_nn k n xs N)))

theorem Pay.branch {G : ℕ → ℝ} {J : ℕ → ℕ → ℝ} {f g : ℕ → ℝ}
    (hk : 1 ≤ k) (hu : u ≤ a) (hc : 0 ≤ C)
    (hpeel : ∀ N : ℕ, 1 ≤ N → F N ≤ G N +
      (∑ i ∈ cells (ix n) h u, f i * J i N) + charge k n xs N)
    (hf : ∀ i ∈ cells (ix n) h u, 0 ≤ f i ∧ f i ≤ 1)
    (hg : Pay k n xs G v 0)
    (hj : ∀ i ∈ cells (ix n) h u, Pay k n (xs ++ [i]) (J i) (g i) C) :
    Pay k n xs F (v + ∑ i ∈ cells (ix n) h u, f i * wt (ix n) i * g i) (1+20000*C) := by
  intro δ hδ
  let I := cells (ix n) h u
  let ε := δ / ((I.card : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hδ' : ε + I.card * ε = δ := by
    rw [add_comm, ← add_one_mul]
    exact mul_div_cancel₀ δ (by positivity)
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i ∈ I, Special k N →
      J i N ≤ (g i * wtList n (xs ++ [i]) + ε) * base N + C * charge k n (xs ++ [i]) N :=
    (eventually_all_finset _).mpr fun i hi => hj i hi ε he
  filter_upwards [eventually_gt_atTop 1, hg ε he, hall, charge_step k n hk xs]
    with N hN hG hJ hstep hS
  have hb := (base_pos universal_half hN).le
  have hchild (i : ℕ) (hi : i ∈ I) : f i * J i N ≤
      f i * wt (ix n) i * g i * wtList n xs * base N +
      (ε * base N + C * charge k n (xs ++ [i]) N) := by
    obtain ⟨hf₀,hf₁⟩ := hf i hi
    apply (mul_le_mul_of_nonneg_left (hJ i hi hS) hf₀).trans
    rw [show wtList n (xs ++ [i]) = wtList n xs * wt (ix n) i by simp [wtList]]
    linarith only [mul_le_of_le_one_left (add_nonneg (mul_nonneg he.le hb)
      (mul_nonneg hc (charge_nn k n (xs ++ [i]) N))) hf₁]
  have hsum := sum_le_sum hchild
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hs : (∑ i ∈ I, charge k n (xs ++ [i]) N) ≤ 20000 * charge k n xs N := hstep u hu
  change F N ≤ ((v + ∑ i ∈ I, f i * wt (ix n) i * g i) * wtList n xs + δ) * base N +
    (1+20000*C) * charge k n xs N
  have hp : F N ≤ G N + (∑ i ∈ I, f i * J i N) + charge k n xs N := hpeel N hN.le
  linarith only [hp, hG hS, hsum, mul_le_mul_of_nonneg_left hs hc,
    congrArg (· * base N) hδ']

end PS.DP

end PsPayScope
