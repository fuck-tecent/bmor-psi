import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Weights
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Combination

section

/- Adapted under Apache-2.0 from @tazocin, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/SynthLichtman2023TwfGoldbachUpperBound33907/WuClosePairDefs.lean
The lowest marked exponent is now 1/20000, below the mesh in the original proof. -/
/- Adapted under Apache-2.0 from @tazocin, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/SynthLichtman2023TwfGoldbachUpperBound33907/WuClosePair.lean
The lowest marked exponent is now 1/20000, below the mesh in the original proof. -/

open Compressed

/-!
SPDX-License-Identifier: Apache-2.0
Close pairs are ordered distinct prime divisors in a common fixed mesh cell.
Original definition by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen
open Finset WangSieve Dyadic2k.RI

def closeWindow (n N : ℕ) : ℝ :=
  ∑ m ∈ Ico 1 N with Odd m,
    ArithmeticFunction.vonMangoldt m * sieveSetIndicator (primeSet bottom N) (N-m) *
      (∑ i ∈ Mesh.cells n bottom a,
        hits (band (Mesh.bot n i) (Mesh.top n i) N) (N-m) *
        (hits (band (Mesh.bot n i) (Mesh.top n i) N) (N-m)-1))

end WuChen
end

/-!
SPDX-License-Identifier: Apache-2.0
A two-element marked set on a single prime band. The small-prime upper
weight has disjoint prime support, so its divisor sum and density both
factor exactly. Adapted by Tazocin with Codex assistance from Sieve and
Prefixes in PortWangSieveS1BaseCountLowerPremise, Goldbach-Proofs,
revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
-/
noncomputable section
namespace WuChen.WindowPair
open Finset WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def pairs (_i : Fin 4) (s : Finset ℕ) : Prop := s.card = 2

def marker (Q : Finset ℕ) := marked pairs 0 Q

def cell (N : ℕ) (l u : ℝ) :=
  ∑ m ∈ Ico 1 N with Odd m, vonMangoldt m * sieveSetIndicator (primeSet bottom N) (N-m) *
    (hits (band l u N) (N-m)*(hits (band l u N) (N-m)-1))

theorem marked_sets (Q : Finset ℕ) : badSets pairs 0 Q = Q.powersetCard 2 := by
  ext s
  rw [mem_badSets,mem_powersetCard,pairs]

theorem pair_hits {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    hits Q m * (hits Q m-1) = 2*divisorSum (marker Q) m := by
  have he : Q.filter (fun p => p ∣ m) = Q ∩ m.primeFactors := by
    ext p
    rw [mem_filter,mem_inter,Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨hp.1,hQ _ hp.1,hp.2,hm⟩, fun hp => ⟨hp.1,hp.2.2.1⟩⟩
  rw [hits,he,divisorSum,marker,sum_marked hQ hm,marked_sets,card_powersetCard,
    Nat.cast_choose_two]
  ring

theorem pair_mass_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 ≤ phiWeight p) :
    (∑ s ∈ badSets pairs 0 Q, ∏ p ∈ s, phiWeight p) ≤ (∑ p ∈ Q, phiWeight p)^2 := by
  have he : ∀ s ∈ badSets pairs 0 Q, ∃ p q : ℕ, p ≠ q ∧ s = {p,q} :=
    fun s hs => card_eq_two.mp (mem_badSets.mp hs).2
  choose! p q hn hs using he
  calc
    _ ≤ ∑ t ∈ Q ×ˢ Q, phiWeight t.1 * phiWeight t.2 := by
      refine sum_le_sum_of_injOn (fun s => (p s,q s)) ?_ ?_ ?_ ?_
      · intro u hu v hv h
        obtain ⟨hp,hq⟩ := Prod.mk.inj h
        exact (hs _ hu).trans (by rw [hp,hq]; exact (hs _ hv).symm)
      · intro t ht
        obtain ⟨s,hmem,rfl⟩ := mem_image.mp ht
        have hh := (mem_badSets.mp hmem).1
        rw [hs s hmem] at hh
        exact mem_product.mpr ⟨hh (by simp),hh (by simp)⟩
      · intro s ht
        conv_lhs => rw [hs s ht]
        simp [hn s ht]
      intro t ht _
      exact mul_nonneg (hQ _ (mem_product.mp ht).1) (hQ _ (mem_product.mp ht).2)
    _ = _ := by
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul,sq]

variable {l u η e : ℝ} {N : ℕ} {w aL : ArithmeticFunction ℝ}

def markLevel (N : ℕ) := ⌊(N:ℝ)^a⌋₊ * ⌊(N:ℝ)^a⌋₊

theorem pair_support (hN : 1 ≤ N) (hu : u ≤ a) {r : ℕ} (hr : marker (band l u N) r ≠ 0) :
    r ∈ ((band l u N).prod id).divisors ∧ Odd r ∧ r ≤ markLevel N := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero (fun _ h => band_info h) hr
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := marked_support hr
  obtain ⟨hq,hc⟩ := mem_badSets.mp hs
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hi : ∀ v ∈ ({p,q} : Finset ℕ), v ≤ ⌊(N:ℝ)^a⌋₊ := by
    intro v hv
    refine Nat.le_floor ((band_mem.mp (hq hv)).2.2.2.2.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hu
  rw [prod_insert (by simpa using hpq),prod_singleton]
  exact Nat.mul_le_mul (hi p (by simp)) (hi q (by simp))

theorem pair_prime : HasPrimeSupport (band l u N) (marker (band l u N)) :=
  fun _ hr => (marked_nonzero (fun _ h => band_info h) hr).2.2.1

theorem pair_mass (hN : 1 ≤ N) (hu : u ≤ a) :
    oddTotientMass (markLevel N) (marker (band l u N)) =
      ∑ s ∈ badSets pairs 0 (band l u N), ∏ p ∈ s, phiWeight p := by
  have hp : ∀ p ∈ band l u N, p.Prime := fun _ hh => (band_info hh).1
  rw [oddMass_on_sets hp _ (fun _ h => pair_support hN hu h),badSets,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [marker,marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

theorem disjoint (hN : 1 ≤ N) (hl : η ≤ l) :
    Disjoint (band l u N) (primeSet η N) :=
  (band_disjoint l u N).symm.mono_right (primeSet_mono hN hl)

theorem pair_coprime (hs : Seed η N w) {r : ℕ} (hr : (marker (band l u N)*w) r ≠ 0) :
    N.Coprime r := by
  have hc : ∀ p ∈ band l u N ∪ primeSet η N, ¬p ∣ N := by
    intro p hp
    exact (mem_union.mp hp).elim (fun h => (band_mem.mp h).2.2.1)
      (fun h => (primeSet_mem.mp h).2.2.1)
  exact prime_support_coprime hc (prime_support_mul (prime_support_le pair_prime subset_union_left)
    (prime_support_le hs.prime subset_union_right)) hr

theorem cell_bound (hN : 1 ≤ N) (hη : η ≤ bottom) (hl : bottom ≤ l)
    (hs : SeedPair η e N aL w) :
    cell N l u ≤ 2 * FIGold.upperSum N (marker (band l u N)*w) := by
  have hp : ∀ p ∈ band l u N, p.Prime := fun _ hh => (band_info hh).1
  unfold cell FIGold.upperSum
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm' : N-m ≠ 0 := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hm).1).2
  have hx : sieveSetIndicator (primeSet bottom N) (N-m) ≤ divisorSum w (N-m) := by
    refine le_trans ?_ (hs.pointwise _ hm').2
    unfold sieveSetIndicator
    split
    · rename_i hh
      rw [ite_eq_left (fun p hp => hh p (primeSet_mono hN hη hp))]
    split <;> norm_num
  have hn : 0 ≤ divisorSum (marker (band l u N)) (N-m) := by
    rw [divisorSum,marker,sum_marked hp hm']
    positivity
  rw [pair_hits hp hm',divisorSum_convolution_of_coprime
    (f := marker (band l u N)) (g := w)
    (fun _ _ => coprime_of_disjoint_prime_support (disjoint hN (hη.trans hl))
      pair_prime hs.upper.prime) hm']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx vonMangoldt_nonneg)
    (by positivity : 0 ≤ 2 * divisorSum (marker (band l u N)) (N-m))).trans_eq (by ring)

end WuChen.WindowPair
end

/-!
SPDX-License-Identifier: Apache-2.0
The product of two marks is below the public upper-level cutoff.
Thus only the low-modulus progression estimate under GRH is needed.
Adapted by Tazocin with Codex assistance from Combination and ArithmeticSums
in PortWangSieveS1BaseCountLowerPremise, Goldbach-Proofs, Apache-2.0,
revision c6a5a42cd0b842eec733443a0beacaa839792dba.
-/
noncomputable section
namespace WuChen.WindowPair
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError DirichletGRH

variable {N k : ℕ} {l u η : ℝ} {w aL : ArithmeticFunction ℝ}

private theorem mark_budget (hN : 1 ≤ N) (hu : N ≤ 2^k) :
    markLevel N * smallLevel N ≤ lowCutoff k := by
  rw [mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (WangSieve.AP.upper_budget hu)
  unfold markLevel upperLevel
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans_le hn
  have ht := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^a)
  refine (mul_le_mul ht ht (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hn₀]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [a])

private theorem mark_supported (hN : 1 ≤ N) (hu : u ≤ a) :
    Supported (markLevel N) (marker (band l u N)) := by
  intro r hr
  exact Classical.byContradiction fun h => hr (pair_support hN hu h).2

private theorem expansion (hs : Supported (lowCutoff k) w)
    (hc : ∀ r, w r ≠ 0 → N.Coprime r) :
    FIGold.upperSum N w = (N:ℝ) * oddTotientMass (lowCutoff k) w +
      weightedError (FIGold.smallMods k N) w (progressionError N) := by
  have hm : FIGold.smallMods k N = (oddModuli (lowCutoff k)).filter (Nat.Coprime N) := by
    ext r
    simp only [FIGold.smallMods,oddModuli,mem_filter,mem_Icc,mem_Ioc,
      show 0 < r ↔ 1 ≤ r from Iff.rfl]
  have ht : weightedError (FIGold.smallMods k N) w (progressionError N) =
      weightedError (oddModuli (lowCutoff k)) w (progressionError N) := by
    rw [hm]
    unfold weightedError
    refine sum_subset (filter_subset _ _) ?_
    intro d hd he
    have hw : w d = 0 := Classical.byContradiction fun hn => he (mem_filter.mpr ⟨hd,hc _ hn⟩)
    rw [hw,zero_mul]
  rw [ht]
  exact FIGold.upper_expansion N _ _ (fun d hd => Classical.byContradiction fun hn => hd (hs d hn))

private def rate (η : ℝ) := Real.exp 1 * (|densityLimit η|+1)

private theorem rate_pos (η : ℝ) : 0 < rate η := by unfold rate; positivity

private theorem seed_density (hN : 1 < N) (hs : SeedPair η 1 N aL w)
    (hd : densityRatio η N ≤ densityLimit η + 1) :
    (N:ℝ) * oddTotientMass (smallLevel N) w ≤ rate η * base N := by
  have hb := base_pos universal_half hN
  refine (mul_le_mul_of_nonneg_left hs.massU (Nat.cast_nonneg N)).trans ?_
  calc
    _ = (Real.exp 1*densityRatio η N)*base N := by
      rw [mul_assoc (Real.exp 1),densityRatio_eq hN]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hd.trans (add_le_add (le_abs_self _) le_rfl)) (Real.exp_pos 1).le) hb.le

private theorem pair_density (hN : 1 < N) (hk : N ≤ 2^k) (hl : η ≤ l)
    (hu : u ≤ a) (hs : SeedPair η 1 N aL w) (hd : densityRatio η N ≤ densityLimit η + 1) :
    (N:ℝ) * oddTotientMass (lowCutoff k) (marker (band l u N)*w) ≤
      rate η * (∑ p ∈ band l u N, phiWeight p)^2 * base N := by
  have hg (p) (hp : p ∈ band l u N) : 0 ≤ phiWeight p :=
    (phiWeight_bounds (band_gt hp).2).1
  have hn : 0 ≤ ∑ s ∈ badSets pairs 0 (band l u N), ∏ p ∈ s, phiWeight p :=
    sum_nonneg fun _ hs => prod_nonneg fun p hp => hg _ ((mem_badSets.mp hs).1 hp)
  have hb := base_pos universal_half hN
  rw [oddTotientMass_convolution (mark_budget hN.le hk) (mark_supported hN.le hu)
    hs.upper.support (fun _ _ => coprime_of_disjoint_prime_support (disjoint hN.le hl)
      pair_prime hs.upper.prime),pair_mass hN.le hu,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (seed_density hN hs hd) hn).trans
    ((mul_le_mul_of_nonneg_right (pair_mass_le hg) (mul_nonneg (rate_pos η).le hb.le)).trans_eq
      (by ring))

private theorem pair_size (hs : Seed η N w) (r : ℕ) :
    |(marker (band l u N)*w) r| ≤ (r.divisors.card:ℝ)^1 := by
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_ r
  · intro d
    rw [pow_zero]
    exact marked_bounded (fun _ hh => band_info hh) d
  · intro d
    rw [pow_zero]
    exact hs.bounded d

theorem uniform_cell (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      ∀ l u : ℝ, bottom ≤ l → u ≤ a →
        cell N l u ≤ (C*(∑ p ∈ band l u N, phiWeight p)^2 + δ)*base N := by
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair (by norm_num : (0:ℝ) < 1)
  have hh : η ≤ bottom := by unfold bottom; linarith
  have hu : η ≤ 1 := by linarith
  refine ⟨2*rate η,mul_pos (by norm_num) (rate_pos η),?_⟩
  intro δ hδ
  have he : 0 < δ/8 := by positivity
  apply eventually_of_block
  filter_upwards [eventually_on_block hseed,eventually_on_block (densityRatio_bounds hη hu
    (by norm_num : (0:ℝ) < 1)),eventually_on_block (eventually_gt_atTop 1),
    FIGold.low_estimate hgrh 1 _ he] with k hs hd hN hlow N hl hk hev l u hl' hu'
  obtain ⟨aL,w,hpair⟩ := hs N hl
  have hn : 1 < N := hN N hl
  have hm := pair_density hn hk (hh.trans hl') hu' hpair (hd N hl).2
  let W := marker (band l u N)*w
  have hsupp : Supported (lowCutoff k) W :=
    oddSupport_convolution (mark_budget hn.le hk) (mark_supported hn.le hu') hpair.upper.support
  have herr := hlow N hev hl hk W (fun r _ => WangSieve.AP.tau_bound (le_refl 1)
    (pair_size (l := l) (u := u) hpair.upper) r)
  have he' := (abs_le.mp herr).2.trans (mul_le_mul_of_nonneg_left
    (WangSieve.AP.dyadic_scale hn hl hk) he.le)
  refine (cell_bound hn.le hh hl' hpair).trans ?_
  rw [expansion hsupp (fun _ ht => pair_coprime hpair.upper ht)]
  exact (mul_le_mul_of_nonneg_left (add_le_add hm he') (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end WuChen.WindowPair
end

/-!
SPDX-License-Identifier: Apache-2.0
We first choose the finite mesh and only then let the even target grow.
The square of a cell mass is bounded by a constant times the square
of the mesh width, while the number of cells is at most its reciprocal.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen
open Finset Filter WangSieve
open scoped Topology

namespace WindowPair
open Mesh

theorem split (n N : ℕ) :
    closeWindow n N = ∑ i ∈ cells n bottom a, cell N (bot n i) (top n i) := by
  unfold closeWindow cell
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem size (n : ℕ) : ((cells n bottom a).card:ℝ)*step n ≤ 1 := by
  have hsub : cells n bottom a ⊆ Icc 1 (Mesh.scale n) := filter_subset _ _
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hn : (cells n bottom a).card ≤ Mesh.scale n := by omega
  exact ((top_strict n).monotone hn).trans_eq (top_scale n)

theorem harmonics (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ cells n bottom a,
      (∑ p ∈ band (bot n i) (top n i) N, phiWeight p) ≤ 2 * step n / bottom := by
  refine (eventually_all_finset _).mpr ?_
  intro i hi
  have hb := bot_ge (edge_bottom n) hi
  have ht := (mem_cells.mp hi).2.2.2
  have h₀ := bottom_pos.trans_le hb
  have hw : wt n i < 2*step n/bottom := by
    refine (wt_le h₀).trans_lt ?_
    refine (div_le_div_of_nonneg_left (step_pos n).le bottom_pos hb).trans_lt ?_
    exact div_lt_div_of_pos_right (by linarith only [step_pos n]) bottom_pos
  exact (Ideal.band_tendsto h₀ (bot_lt n i).le (ht.trans a_one.le)).eventually_le_const hw

theorem mesh_small {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(2*step n/bottom)^2 + ε/2*step n ≤ ε*step n := by
  have ht : Tendsto (fun n => 4*C*step n/bottom^2) atTop (𝓝 0) := by
    simpa using (step_zero.const_mul (4*C)).div_const (bottom^2)
  filter_upwards [ht.eventually_le_const (half_pos hε)] with n hn
  rw [show C*(2*step n/bottom)^2 = 4*C*step n/bottom^2*step n by ring]
  linarith only [mul_le_mul_of_nonneg_right hn (step_pos n).le]

theorem aggregate {n N : ℕ} {ε : ℝ} (hN : 1 < N) (hε : 0 < ε)
    (hc : ∀ i ∈ cells n bottom a, cell N (bot n i) (top n i) ≤ ε*step n*base N) :
    closeWindow n N ≤ ε * base N := by
  have hb := base_pos universal_half hN
  rw [split]
  refine (sum_le_sum hc).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (mul_pos hε hb).le (size n))
  ring

end WindowPair

theorem closeWindow_small (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, Even N → closeWindow n N ≤ ε * WangSieve.base N := by
  obtain ⟨C,hC,hcell⟩ := WindowPair.uniform_cell hgrh
  filter_upwards [WindowPair.mesh_small (C := C) hε] with n hn
  have hs := Mesh.step_pos n
  filter_upwards [WindowPair.harmonics n,hcell (ε/2*Mesh.step n) (by positivity),
    eventually_gt_atTop 1] with N ht hu hN hEven
  apply WindowPair.aggregate hN hε
  intro i hi
  have hx := Mesh.bot_ge (edge_bottom n) hi
  have hy := (Mesh.mem_cells.mp hi).2.2.2
  have hm := hu hEven _ _ hx hy
  have h0 : 0 ≤ ∑ p ∈ band (Mesh.bot n i) (Mesh.top n i) N, phiWeight p :=
    sum_nonneg fun _ hp => (phiWeight_bounds (band_gt hp).2).1
  have hb := pow_le_pow_left₀ h0 (ht i hi) 2
  exact hm.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (mul_le_mul_of_nonneg_left hb hC.le) le_rfl).trans hn)
    (base_pos universal_half hN).le)

end WuChen
end
end

section

/-! Removing the aggregated repeated-cell error at the root. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}

theorem debt_root (n : ℕ) (he : Even L) :
    debt n L [] ≤ ratio L * WuChen.closeWindow n L := by
  have hs : pool L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := BB.WinCount.mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,BB.WinCount.pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hu.symm)⟩
  unfold debt weigh
  apply mul_le_mul_of_nonneg_left _ (ratio_nn _)
  trans ∑ m ∈ (Ico 1 L).filter Odd, ArithmeticFunction.vonMangoldt m * penalty n L (L-m)
  · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs
      (fun m _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (penalty_nn n L (L-m))))
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (BB.WinCount.mem_pool.mp hp).2.1]
    simp [path]
  exact le_of_eq (sum_congr rfl fun p _ => (mul_assoc _ _ _).symm)

theorem debt_small (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop, Even L → debt n L [] ≤ ε * base L := by
  filter_upwards [WuChen.closeWindow_small Compressed.zerosOnLine
    (by positivity : 0 < ε/3)] with n hn
  filter_upwards [hn,ratio_bounds,eventually_gt_atTop 1] with L hL hv hp he
  refine (debt_root n he).trans ((mul_le_mul_of_nonneg_left (hL he) (ratio_nn L)).trans ?_)
  exact (mul_le_mul_of_nonneg_right hv.2.2
    (mul_nonneg (by positivity) (base_pos universal_half hp).le)).trans_eq (by ring)

theorem at_root {b : Bool} {K : ℝ} (hC : 0 ≤ C) (hlt : M < K)
    (h : ∀ᶠ n : ℕ in atTop, Bound n [] b z C M) :
    ∀ᶠ L : ℕ in atTop, Even L → signed b (weigh L (fun m => I L m z)) ≤ K * base L := by
  let e := (K-M) / (2*(C+1))
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨n,hn,hpen⟩ := (h.and (debt_small he)).exists
  filter_upwards [hn e he,hpen,eventually_gt_atTop 1] with L ht hp hL hev
  have hh := ht hev
  simp only [target,path,massPath,List.map_nil,List.prod_nil,one_mul,mul_one] at hh
  have hsum : e * (C+1) ≤ K-M := by
    unfold e
    field_simp
    linarith
  linarith only [hh,mul_le_mul_of_nonneg_left (hp hev) hC,
    mul_le_mul_of_nonneg_right hsum (base_pos universal_half hL).le]

end Compressed

end
end
