import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Distribute
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPeel

section

/-! Adapted from @tazocin, Goldbach-Proofs,
SynthLichtman2023TwfGoldbachUpperBound33907/WuLeafMain.lean,
b2a343c18a578b18e8350e71caf5dbe8dd171e4b, Apache-2.0.
The reflected sequence is now the logarithmically weighted prime
window, with the same normalization for every branch. -/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace Compressed
open BB.WinBlocks (Site)
open Wang2.Pack (Weight save)
open BB.WinCount (pool revenue Price volume)
variable {k n L : ℕ} {d z η ε : ℝ} {xs : List ℕ}

open WuChen (hits)
open WuChen.Peel (I X)

def weigh (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  ratio L * ∑ p ∈ pool L, Real.log p * f (L-p)

def path (n L : ℕ) (xs : List ℕ) (m : ℕ) : ℝ := (xs.map (X n L m)).prod

def target (n L : ℕ) (xs : List ℕ) (z : ℝ) :=
  weigh L fun m => path n L xs m * I L m z

def massPath (n : ℕ) (xs : List ℕ) := (xs.map (wt n)).prod

theorem weigh_mono {f g : ℕ → ℝ} (h : ∀ p ∈ pool L, f (L-p) ≤ g (L-p)) :
    weigh L f ≤ weigh L g :=
  mul_le_mul_of_nonneg_left
    (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (Real.log_natCast_nonneg _))
    (ratio_nn L)

theorem weigh_nonneg {f : ℕ → ℝ} (h : ∀ p ∈ pool L, 0 ≤ f (L-p)) : 0 ≤ weigh L f :=
  mul_nonneg (ratio_nn L)
    (sum_nonneg fun p hp => mul_nonneg (Real.log_natCast_nonneg _) (h p hp))

lemma path_nonneg (n L : ℕ) (xs : List ℕ) (m : ℕ) : 0 ≤ path n L xs m :=
  List.prod_nonneg fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact WuChen.Peel.X_nn ..

lemma target_nn (n L : ℕ) (xs : List ℕ) (z : ℝ) : 0 ≤ target n L xs z :=
  weigh_nonneg fun _ _ => mul_nonneg (path_nonneg ..) (WuChen.Peel.I_nn ..)

lemma Leaf.sandwich {e : ℝ} {x y : Weight} (a : Leaf n xs d z) (hL : 1 ≤ L)
    (hη : η ≤ z) (hs : SeedPair η e L x y) (hD : 1 < ⌊(L:ℝ)^d⌋₊)
    (hcut : ∀ p ∈ band η z L, p < ⌊(L:ℝ)^d⌋₊) :
    ratio L * revenue L (leafLower n L xs η z d x y) ≤ target n L xs z ∧
      target n L xs z ≤ ratio L * revenue L (leafUpper n L xs η z d y) := by
  constructor
  · exact weigh_mono (f:=fun m => divisorSum (leafLower n L xs η z d x y) m)
      (g:=fun m => path n L xs m * I L m z) fun _ hp =>
      (leaf_pointwise hL a.hn a.hx hη hs hcut hD
        (Nat.sub_ne_zero_of_lt (BB.WinCount.pool_lt hp))).1
  exact weigh_mono (f:=fun m => path n L xs m * I L m z)
    (g:=fun m => divisorSum (leafUpper n L xs η z d y) m) fun _ hp =>
    (leaf_pointwise hL a.hn a.hx hη hs hcut hD
      (Nat.sub_ne_zero_of_lt (BB.WinCount.pool_lt hp))).2

open WuChen.Ideal (plus minus)
open WuChen.Leaf (normalize upper_closed lower_closed level_ready)

lemma ascend {P : ℕ → Prop} (h : ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → P L) :
    ∀ᶠ L : ℕ in atTop, Even L → P L := by
  apply eventually_of_block
  filter_upwards [h,eventually_on_block (eventually_ge_atTop 8)] with k hh he L hl hu ho
  exact hh L ⟨ho,hl,hu,he L hl⟩

theorem Leaf.upper (a : Leaf n xs d z) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      target n L xs z ≤ (plus d z * massPath n xs + ε) * base L := by
  obtain ⟨δ,hδ,hfinal⟩ := normalize a.zpos a.hx a.ht (plus d z) hε
  obtain ⟨e,he,hmain⟩ := upper_closed a.zpos (by linarith only [a.hz']) a.hd
    (by linarith only [a.hd']) hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hz := hη'.trans_le a.hz
  apply ascend
  filter_upwards [eventually_on_block hfinal,
    eventually_on_block (hmain e he le_rfl η hη (lt_min hz hη')),eventually_on_block hseed,
    eventually_on_block (level_ready a.zpos a.hd),
    a.progression hη hz.le true (half_pos hε)]
    with k hf hm hs hd hb L h
  obtain ⟨x,y,hpair⟩ := hs L h.low
  have hD := hd L h.low
  have hp := (a.sandwich h.pos hz.le hpair hD.1 (hD.2 η)).2
  have he₁ := (abs_le.mp (hb L h y hpair.upper)).2
  unfold delta at he₁
  change ratio L * revenue L (leafUpper n L xs η z d y) -
    (L:ℝ) * Price k (leafUpper n L xs η z d y) ≤ _ at he₁
  refine hp.trans ((sub_le_iff_le_add'.mp he₁).trans ?_)
  rw [Price,leafUpper_mass_of_le h.pos a.hn a.hx hz.le hpair (a.level h)]
  exact hf L h.low _ (hm L h.low x y hpair _ le_rfl)

theorem Leaf.lower (a : Leaf n xs d z) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      -target n L xs z ≤ (minus d z * massPath n xs + ε) * base L := by
  obtain ⟨δ,hδ,hfinal⟩ := normalize a.zpos a.hx a.ht (minus d z) hε
  obtain ⟨e,he,hmain⟩ := lower_closed a.zpos (by linarith only [a.hz']) a.hd
    (by linarith only [a.hd']) hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hz := hη'.trans_le a.hz
  apply ascend
  filter_upwards [eventually_on_block hfinal,
    eventually_on_block (hmain e he le_rfl η hη (lt_min hz hη')),eventually_on_block hseed,
    eventually_on_block (level_ready a.zpos a.hd),
    a.lower_progression hη hz.le (half_pos hε)]
    with k hf hm hs hd hb L h
  obtain ⟨x,y,hpair⟩ := hs L h.low
  have hD := hd L h.low
  have hp := (a.sandwich h.pos hz.le hpair hD.1 (hD.2 η)).1
  have he₁ := hb L h x y hpair.lower hpair.upper
  have ht : -target n L xs z ≤ (L:ℝ) * -Price k (leafLower n L xs η z d x y) +
      ε/2 * base L := by unfold delta at he₁; linarith only [he₁,hp]
  refine ht.trans ?_
  rw [Price,leafLower_mass_of_le h.pos a.hn a.hx hz.le hpair (a.level h),← mul_neg]
  have hu := hm L h.low x y hpair _ le_rfl
  rw [show -minus d z - δ = -(minus d z + δ) by ring,neg_mul,neg_div] at hu
  exact hf L h.low _ (neg_le.mp hu)

end Compressed

end
end

section

/- Adapted under Apache-2.0 from @tazocin, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/SynthLichtman2023TwfGoldbachUpperBound33907/WuPeel.lean
The lowest marked exponent is now 1/20000, below the mesh in the original proof. -/
/- Adapted under Apache-2.0 from @tazocin, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/SynthLichtman2023TwfGoldbachUpperBound33907/WuExact.lean
The lowest marked exponent is now 1/20000, below the mesh in the original proof. -/

noncomputable section
namespace Compressed
open Finset WuChen WuChen.Mesh WangSieve
open Dyadic2k.RI hiding a
open WuChen.Peel (I X I_nn I_mono pair pair_nn X_nn telescope sum_X)
open scoped Classical

theorem edge_bottom (n : ℕ) : Edge n bottom := by
  refine ⟨n+1,?_⟩
  unfold top step WuChen.Mesh.scale bottom
  push_cast
  field_simp
  ring

theorem bottom_pos : 0 < bottom := by norm_num [bottom]
theorem bottom_a : bottom < a := by norm_num [bottom,a]

def penalty (n N m : ℕ) : ℝ :=
  I N m bottom * ∑ i ∈ cells n bottom a, pair n N m i

lemma penalty_nn (n N m : ℕ) : 0 ≤ penalty n N m :=
  mul_nonneg (I_nn ..) (sum_nonneg fun _ _ => pair_nn ..)

variable {n N m i : ℕ} {z u : ℝ}
theorem incident (hN : 1 ≤ N) (hle : bottom ≤ bot n i) (m : ℕ) :
    -(X n N m i * I N m (bot n i)) ≤ I N m (top n i) - I N m (bot n i) ∧
    I N m (top n i) - I N m (bot n i) ≤
      -(X n N m i * I N m (bot n i)) + I N m bottom * pair n N m i := by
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

theorem negative (hN : 1 ≤ N) (he : Edge n z) (hz : bottom ≤ z) (hu : z ≤ 1) (m : ℕ) :
    -I N m z ≤ -I N m bottom + ∑ i ∈ cells n bottom z, X n N m i * I N m (bot n i) := by
  have hs := sum_le_sum (s := cells n bottom z) (fun i hi =>
    (incident hN (bot_ge (edge_bottom n) hi) m).1)
  rw [sum_neg_distrib,telescope (edge_bottom n) he bottom_pos.le hz hu] at hs
  linarith only [hs]

theorem positive (hN : 1 ≤ N) (n m : ℕ) (hu : u ≤ a) (huz : u ≤ z) (hz : bottom ≤ z) :
    I N m z ≤ I N m bottom + (∑ i ∈ cells n bottom u, X n N m i * (-I N m (bot n i))) +
      penalty n N m := by
  by_cases hlu : bottom ≤ u
  · obtain ⟨v,_,hvu,_,ht⟩ := Ideal.grid_tel (edge_bottom n) bottom_pos.le hlu (hu.trans a_one.le)
    have hs := sum_le_sum (s := cells n bottom u) (fun i hi =>
      (incident hN (bot_ge (edge_bottom n) hi) m).2)
    rw [ht (I N m),sum_add_distrib,← mul_sum] at hs
    have hd : cells n bottom u ⊆ cells n bottom a := fun i hi =>
      mem_cells.mpr ⟨(mem_cells.mp hi).1,(mem_cells.mp hi).2.1,(mem_cells.mp hi).2.2.1,
        (mem_cells.mp hi).2.2.2.trans hu⟩
    have hh : I N m bottom * ∑ i ∈ cells n bottom u, pair n N m i ≤ penalty n N m :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hd
        (fun i _ _ => pair_nn n N m i)) (I_nn ..)
    simp only [mul_neg]
    linarith only [hs,hh,I_mono hN (hvu.trans huz) m]
  have he : cells n bottom u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hlu ((mem_cells.mp hi).2.2.1.le.trans (mem_cells.mp hi).2.2.2)
  rw [he,sum_empty,add_zero]
  exact (I_mono hN hz m).trans (le_add_of_nonneg_right (penalty_nn ..))

theorem max_hits (hN : 1 < N) (hm : 0 < m) (hmN : m < N) (n : ℕ) :
    ∑ i ∈ cells n bottom a, X n N m i ≤ 20000 := by
  rw [sum_X (by omega) (edge_bottom n) (edge_a n) bottom_pos.le bottom_a.le a_one.le]
  let S := (band bottom a N).filter fun q => q ∣ m
  change (S.card:ℝ) ≤ 20000
  have hsub : S ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨ha,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(band_mem.mp ha).1,hd,hm.ne'⟩
  by_contra! hbad
  have hN1 : (1:ℝ) < N := by exact_mod_cast hN
  have hh : (1:ℝ) ≤ bottom * S.card := by unfold bottom;linarith
  have hmn : (N:ℝ) ≤ m := by
    calc
      (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(bottom*S.card) := Real.rpow_le_rpow_of_exponent_le hN1.le hh
      _ = ∏ _q ∈ S, (N:ℝ)^bottom := by
        rw [prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      _ ≤ ∏ q ∈ S, (q:ℝ) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        exact fun _ hq => (band_mem.mp (mem_filter.mp hq).1).2.2.2.1.le
      _ ≤ (m:ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hm
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)))
  exact hmN.not_ge (Nat.cast_le.mp hmn)

end Compressed

end
end

section

/-! Weighted Buchstab inequalities. A single close-pair error controls all
children of a node because there are at most 20000 actual hits per target. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}

def debt (n L : ℕ) (xs : List ℕ) :=
  weigh L fun m => path n L xs m * penalty n L m

lemma debt_nn (n L : ℕ) (xs : List ℕ) : 0 ≤ debt n L xs :=
  weigh_nonneg fun _ _ => mul_nonneg (path_nonneg ..) (penalty_nn ..)

lemma path_next (n L i m : ℕ) (xs : List ℕ) :
    path n L (xs++[i]) m = path n L xs m * X n L m i := by simp [path]

lemma mass_next (n i : ℕ) (xs : List ℕ) :
    massPath n (xs++[i]) = massPath n xs * wt n i := by simp [massPath]

lemma mass_nn (hx : ∀ i ∈ xs, bottom ≤ bot n i) : 0 ≤ massPath n xs :=
  List.prod_nonneg fun x hx' => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx'
    exact sub_nonneg.mpr (Real.log_le_log (bottom_pos.trans_le (hx i hi)) (bot_lt n i).le)

lemma pool_range {p : ℕ} (hp : p ∈ pool L) : 0 < L-p ∧ L-p < L :=
  ⟨Nat.sub_pos_of_lt (BB.WinCount.pool_lt hp),Nat.sub_lt (Nat.zero_lt_of_lt
    (BB.WinCount.pool_lt hp)) (BB.WinCount.mem_pool.mp hp).2.1.pos⟩

lemma weigh_sum {α : Type*} (L : ℕ) (S : Finset α) (f : α → ℕ → ℝ) :
    weigh L (fun m => ∑ i ∈ S, f i m) = ∑ i ∈ S, weigh L (f i) := by
  simp only [weigh,mul_sum]
  rw [sum_comm]

lemma weigh_add (L : ℕ) (f g : ℕ → ℝ) :
    weigh L (fun m => f m + g m) = weigh L f + weigh L g := by
  simp only [weigh,mul_add,sum_add_distrib]

lemma weigh_neg (L : ℕ) (f : ℕ → ℝ) : weigh L (fun m => -f m) = -weigh L f := by
  simp only [weigh,mul_neg,sum_neg_distrib]

lemma weigh_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    weigh L (fun m => c * f m) = c * weigh L f := by
  simp only [weigh,mul_sum]
  exact sum_congr rfl fun p _ => by ring

lemma cells_sub (hl : bottom ≤ l) (hu : u ≤ WuChen.a) :
    cells n l u ⊆ cells n bottom WuChen.a := by
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_cells.mp hi
  exact mem_cells.mpr ⟨h₁,h₂,hl.trans_lt h₃,h₄.trans hu⟩

lemma debt_next (hL : 1 < L) (hl : bottom ≤ l) (hu : u ≤ WuChen.a) :
    (∑ i ∈ cells n l u, debt n L (xs++[i])) ≤ 20000 * debt n L xs := by
  unfold debt
  rw [← weigh_sum,← weigh_scale]
  refine weigh_mono fun p hp => ?_
  have hm := pool_range hp
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=X n L (L-p)) (cells_sub hl hu)
    (fun i _ _ => X_nn ..)).trans (max_hits hL hm.1 hm.2 n)
  simp only [path_next,← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (path_nonneg ..))
    (penalty_nn ..)).trans_eq (by ring)

lemma target_mono (hL : 1 ≤ L) (h : l ≤ z) : target n L xs z ≤ target n L xs l :=
  weigh_mono fun _ _ => mul_le_mul_of_nonneg_left (I_mono hL h _) (path_nonneg ..)

lemma lower_step (hL : 1 ≤ L) (hl : Edge n l) (he : Edge n z)
    (h₀ : bottom ≤ l) (hz : l ≤ z) (hu : z ≤ 1) :
    -target n L xs z ≤ -target n L xs l + ∑ i ∈ cells n l z, target n L (xs++[i]) (bot n i) := by
  unfold target
  rw [← weigh_neg,← weigh_neg,← weigh_sum,← weigh_add]
  refine weigh_mono fun p _ => ?_
  let m := L-p
  have hh := sum_le_sum (s:=cells n l z) (fun i hi =>
    (incident hL (h₀.trans (bot_ge hl hi)) m).1)
  rw [sum_neg_distrib,WuChen.Peel.telescope hl he (bottom_pos.le.trans h₀) hz hu] at hh
  have hh' : -I L m z ≤ -I L m l + ∑ i ∈ cells n l z, X n L m i * I L m (bot n i) := by
    linarith only [hh]
  simpa only [mul_add,mul_neg,mul_sum,path_next,mul_assoc] using
    mul_le_mul_of_nonneg_left hh' (path_nonneg n L xs m)

lemma upper_step (hL : 1 ≤ L) (hu : u ≤ WuChen.a) (huz : u ≤ z) (hz : bottom ≤ z) :
    target n L xs z ≤ target n L xs bottom +
      (∑ i ∈ cells n bottom u, -target n L (xs++[i]) (bot n i)) + debt n L xs := by
  unfold target debt
  simp_rw [← weigh_neg]
  rw [← weigh_sum,← weigh_add,← weigh_add]
  refine weigh_mono fun p _ => ?_
  simpa only [mul_add,mul_neg,mul_sum,path_next,mul_assoc] using
    mul_le_mul_of_nonneg_left (positive hL n (L-p) hu huz hz) (path_nonneg n L xs (L-p))

end Compressed

end
end

section

/-! Comparisons with arbitrarily small error after fixing the finite mesh. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}

def Below (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Even L → f L ≤ g L + ε * base L

namespace Below
variable {f g f' g' : ℕ → ℝ}

theorem of_le (h : ∀ L, 1 < L → Even L → f L ≤ g L) : Below f g := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 1] with L hL he
  exact (h L hL he).trans (le_add_of_nonneg_right
    (mul_nonneg hε.le (base_pos universal_half hL).le))

theorem transfer (h : Below f g) (ha : ∀ L, 1 < L → Even L → f' L ≤ f L)
    (hb : ∀ L, 1 < L → Even L → g L ≤ g' L) : Below f' g' := by
  intro ε hε
  filter_upwards [h ε hε,eventually_gt_atTop 1] with L h hL he
  exact (ha L hL he).trans ((h he).trans (add_le_add_left (hb L hL he) _))

theorem add (h : Below f g) (h' : Below f' g') :
    Below (fun L => f L + f' L) (fun L => g L + g' L) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with L a b he
  linarith only [a he,b he]

theorem sum {α : Type*} (S : Finset α) (F G : α → ℕ → ℝ) (h : ∀ i ∈ S, Below (F i) (G i)) :
    Below (fun L => ∑ i ∈ S, F i L) (fun L => ∑ i ∈ S, G i L) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact of_le fun _ _ _ => le_rfl
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Below

def signed (b : Bool) (x : ℝ) := if b then x else -x

def Bound (n : ℕ) (xs : List ℕ) (b : Bool) (z C M : ℝ) : Prop :=
  Below (fun L => signed b (target n L xs z))
    (fun L => M * massPath n xs * base L + C * debt n L xs)

lemma Bound.relax {b : Bool} {C' M' : ℝ} (h : Bound n xs b z C M)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (hc : C ≤ C') (hm : M ≤ M') :
    Bound n xs b z C' M' := by
  refine Below.transfer h (fun _ _ _ => le_rfl) fun L hL _ => ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (mass_nn hx))
    (base_pos universal_half hL).le) (mul_le_mul_of_nonneg_right hc (debt_nn ..))

lemma Bound.smaller (h : Bound n xs true l C M) (hz : l ≤ z) : Bound n xs true z C M :=
  Below.transfer h (fun _ hL _ => target_mono (by omega) hz) (fun _ _ _ => le_rfl)

lemma Bound.empty (n : ℕ) (xs : List ℕ) (z : ℝ) :
    Bound n xs false z 0 0 := by
  refine Below.of_le fun L _ _ => ?_
  simpa [signed] using neg_nonpos.mpr (target_nn n L xs z)

lemma Leaf.up (h : Leaf n xs d z) : Bound n xs true z 0 (WuChen.Ideal.plus d z) := by
  intro ε hε
  filter_upwards [h.upper hε] with L hl he
  simpa only [signed,ite_true,zero_mul,add_zero,add_mul] using hl he

lemma Leaf.down (h : Leaf n xs d z) : Bound n xs false z 0 (WuChen.Ideal.minus d z) := by
  intro ε hε
  filter_upwards [h.lower hε] with L hl he
  simpa [signed,add_mul] using hl he

theorem children {b : Bool} {m : ℕ → ℝ} (hc : 0 ≤ C)
    (hl : bottom ≤ l) (hu : u ≤ WuChen.a)
    (h : ∀ i ∈ cells n l u, Bound n (xs++[i]) b (bot n i) C (m i)) :
    Below (fun L => ∑ i ∈ cells n l u, signed b (target n L (xs++[i]) (bot n i)))
      (fun L => (∑ i ∈ cells n l u, wt n i * m i) * massPath n xs * base L +
        20000 * C * debt n L xs) := by
  let S := cells n l u
  have h' := Below.sum S (fun i L => signed b (target n L (xs++[i]) (bot n i)))
    (fun i L => m i * massPath n (xs++[i]) * base L + C * debt n L (xs++[i])) h
  refine h'.transfer (fun _ _ _ => le_rfl) fun L hL _ => ?_
  rw [sum_add_distrib,← mul_sum, mul_comm 20000, mul_assoc C]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (debt_next hL hl hu) hc)
  rw [sum_mul,sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mass_next]; ring)

theorem from_lower {K : ℝ} {m : ℕ → ℝ}
    (hl : Edge n l) (he : Edge n z) (h₀ : bottom ≤ l) (hz : l ≤ z)
    (hu : z ≤ WuChen.a) (hc : 0 ≤ C)
    (h : Bound n xs false l 0 K)
    (h' : ∀ i ∈ cells n l z, Bound n (xs++[i]) true (bot n i) C (m i)) :
    Bound n xs false z (20000*C) (K + ∑ i ∈ cells n l z, wt n i * m i) := by
  refine (Below.add h (children hc h₀ hu h')).transfer (fun L hL _ => ?_) (fun L _ _ => ?_)
  · exact lower_step (by omega) hl he h₀ hz (hu.trans a_one.le)
  · exact le_of_eq (by ring)

theorem from_upper {K : ℝ} {m : ℕ → ℝ}
    (hu : u ≤ WuChen.a) (huz : u ≤ z) (hz : bottom ≤ z) (hc : 0 ≤ C)
    (h : Bound n xs true bottom 0 K)
    (h' : ∀ i ∈ cells n bottom u, Bound n (xs++[i]) false (bot n i) C (m i)) :
    Bound n xs true z (20000*C+1) (K + ∑ i ∈ cells n bottom u, wt n i * m i) := by
  have hd : Below (fun L => debt n L xs) (fun L => debt n L xs) :=
    Below.of_le fun _ _ _ => le_rfl
  refine ((Below.add h (children hc le_rfl hu h')).add hd).transfer
    (fun L hL _ => ?_) (fun L _ _ => ?_)
  · exact upper_step (by omega) hu huz hz
  · exact le_of_eq (by ring)

end Compressed

end
end
