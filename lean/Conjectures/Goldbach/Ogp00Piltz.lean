import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Piltz.Proof461Base
import Conjectures.Goldbach.Ogp00Piltz.Part1
import Conjectures.Goldbach.Ogp00Piltz.Part2
import Conjectures.Goldbach.Ogp00Piltz.Part3
import Conjectures.Goldbach.Ogp00Piltz.Part4
import Conjectures.Goldbach.Ogp00Piltz.Cost461
import Conjectures.Goldbach.Ogp00Piltz.Tail461

-- OurGoldbachProofs/anon-manuscript 00, aeb26a667 (Apache-2.0), with
-- community inputs from Ogp00Additive. Below we identify the period limit
-- by lifting bounded prime valuations and comparing both complementary events.
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical

def prob (k h l : ℕ) (b : ℤ) (m : ℕ) : ℝ :=
  let M := period l m
  let S := (Icc 1 M).filter fun n => ok l b n ∧ core k (raw k m n) = core k (raw k m (n+h))
  (l : ℝ) * S.card / M

theorem lift_bound (l h m : ℕ) (b : ℤ) (hl : 1 ≤ l) (hh : 1 ≤ h) (hm : l*h+2 ≤ m)
    (a : AC l h) (j : ℕ × ℕ) (hj : goodAdmissible m l h j) :
    ((cell l h m b a j).card:ℝ) / period l m ≤
      badProfileWeight l h b a.1 a.2 * goodPairModelMass m l h j := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (model l h m b hl hh hm a j hj ε hε)
  obtain ⟨N,hN,hb⟩ := lift l h m b hl hh hm a j K
  exact hb.trans (hK N hN)

theorem approximate (k h l m : ℕ) (b : ℤ) (hk : 2 ≤ k) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hm : l*h+2 ≤ m) :
    |prob k h l b m - cPiltzShiftAP k h l b| ≤
      6 * (l:ℝ) * (m * ((1:ℝ)/2)^m) + 2/(m:ℝ) := by
  let U := block l h m b
  let A := U.image (pat l h)
  let S := U.image (shiftedSmoothPair m l h)
  let M : ℝ := period l m
  let T := (Icc 1 (period l m)).filter (ok l b)
  let w : AC l h → ℝ := fun a => badProfileWeight l h b a.1 a.2
  let c : AC l h → ℝ := fun a => cPiltzCond k l h a.1 a.2
  let g := goodPairModelMass m l h
  let V : AC l h → ℕ × ℕ → ℝ := fun a j => ((cell l h m b a j).card:ℝ) / M
  let R : AC l h → ℕ × ℕ → ℝ := fun a j => if piltzGoodCoreMatch k l h a j then 1 else 0
  let P := fun n : ℕ => core k (raw k m n) = core k (raw k m (n+h))
  let y : ℝ := ((T.filter P).card:ℝ) / M
  have hL : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
  have hM : 0 < M := by
    have hf := Nat.factorial_pos m
    have hl0 : 0 < l := hl
    dsimp [M,period]
    positivity
  have hs : ∀ j ∈ S, goodAdmissible m l h j := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact shiftedSmoothPair_goodAdmissible (mem_Icc.mp (mem_filter.mp hn).1).1
  have sub : U ⊆ T := by
    intro n hn
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h1,h2⟩
  have ht := tail l h m b hl hh hm
  have ff (Q : AC l h → ℕ × ℕ → ℝ) :
      (∑ a ∈ A, ∑ j ∈ S, Q a j * V a j) =
      (∑ n ∈ U, Q (pat l h n) (shiftedSmoothPair m l h n)) / M :=
    fiber_card U A S (pat l h) (shiftedSmoothPair m l h)
      (fun _ hn => mem_image_of_mem _ hn) (fun _ hn => mem_image_of_mem _ hn) Q M
  have hpos (n : ℕ) (hn : n ∈ U) :
      R (pat l h n) (shiftedSmoothPair m l h n) = if P n then (1:ℝ) else 0 := by
    dsimp only [R,P]
    simp only [bridge k l h m n b hk hl hh hm hn]
  have he : |y - ∑' a, w a * c a| ≤
      3 * (2 * (m:ℝ) / (2:ℝ)^m) + (1/(l:ℝ)) * (2/(m:ℝ)) := by
    apply cost A S w c g V R _ _ y _
      (summable_badProfileWeight hl hh b) (summable_badProfileWeight_mul_cPiltzCond hl hh b)
      (fun a => badProfileWeight_nonneg ..) (fun a => ⟨cPiltzCond_nonneg .., cPiltzCond_le_one ..⟩)
      (fun a _ j hj => lift_bound l h m b hl hh hm a j (hs j hj))
      (fun a j => by dsimp only [R]; split <;> simp) (by positivity)
      (tsum_badProfileWeight hl hh b) (goodPairModelMass_sum_le_one m l h S hs)
    · intro a _
      simpa only [R, g, c, ite_mul, one_mul, zero_mul] using
        piltz_good_mass_error hk (show 0 < m by omega) a S hs
    · have h1 := ff (fun _ _ => 1)
      simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h1
      rw [h1]
      exact ht.2
    · rw [ff R, sum_congr rfl hpos, sum_boole]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (filter_subset_filter P sub))) hM.le
    · have hneg (n : ℕ) (hn : n ∈ U) :
          1 - R (pat l h n) (shiftedSmoothPair m l h n) = if ¬ P n then (1:ℝ) else 0 := by
        rw [hpos n hn]; by_cases h : P n <;> simp [h]
      rw [ff (fun a j => 1 - R a j), sum_congr rfl hneg, sum_boole]
      have hfull : (T.card:ℝ) / M = 1/(l:ℝ) := ht.1
      have hc : ((T.filter P).card:ℝ) + ((T.filter fun n => ¬ P n).card:ℝ) = T.card :=
        by exact_mod_cast card_filter_add_card_filter_not P
      rw [← hfull, ← hc, add_div, add_sub_cancel_left]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (filter_subset_filter (fun n => ¬ P n) sub))) hM.le
  have hyp : prob k h l b m = l * y := by
    dsimp only [prob,y,T,P,M]
    rw [filter_filter, mul_div_assoc]
  rw [hyp]
  change |(l:ℝ)*y - (l:ℝ)*(∑' a, w a * c a)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hL]
  refine (mul_le_mul_of_nonneg_left he hL.le).trans_eq ?_
  rw [div_pow, one_pow, mul_add, ← mul_assoc _ (1/(l:ℝ)), mul_one_div_cancel hL.ne']
  ring

theorem prove_lim : PiltzLimit461 := by
  intro k h l hk hh hl b f trunc core' ok' prob'
  have hp : prob' = prob k h l b := by
    funext m
    dsimp only [prob', prob, period]
    congr 4
    apply Finset.filter_congr
    intro n hn
    exact Iff.rfl
  rw [hp]
  have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0:ℝ) ≤ (1:ℝ)/2 by norm_num) (by norm_num)).const_mul (6 * (l:ℝ))
  have h2 := h1.add (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  simp only [pow_one,mul_zero,add_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h2
  filter_upwards [eventually_ge_atTop (l*h+2)] with m hm
  rw [Real.norm_eq_abs]
  exact approximate k h l m b hk hh hl hm
end CL461
end


theorem Conjectures.Goldbach.Ogp00Piltz : (by
  classical
  exact
    ∀ k h l : ℕ, 2 ≤ k → 1 ≤ h → 1 ≤ l →
    let f := fun e : ℕ => Nat.choose (e+k-1) (k-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors, f (n.factorization p)
    let trunc := fun m n : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, f (if p^m ∣ n then m else n.factorization p)
    let core := fun z : ℕ => z / k^(padicValNat k z)
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℤ,
    let ok := fun n : ℕ => Int.ModEq (l : ℤ) n b
    let prob := fun m : ℕ =>
      let M := l*(Nat.factorial m)^m
      let S := (Finset.Icc 1 M).filter (fun n => ok n ∧ core (trunc m n) = core (trunc m (n+h)))
      (l : ℝ)*S.card/M
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Filter.Tendsto prob Filter.atTop (nhds c) ∧
    ∃ N : ℝ, ∀ X : ℝ, N ≤ X →
    let U := Real.log (Real.log X)
    let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => ok n ∧ D n = D (n+h))
    |(l : ℝ)*S.card/X - c/(2*Real.sqrt (Real.pi*U))| ≤ K/U^(5/8 : ℝ)) := by
  exact tail461 CL461.prove_lim
