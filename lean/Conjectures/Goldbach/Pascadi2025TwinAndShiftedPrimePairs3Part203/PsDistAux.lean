import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPosition
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixRows
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsSingle
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixLeaf
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLeaf

section PsAllocScaleScope

/-!
The mesh uses the dyadic cover of N while each analytic rectangle has its
own scale H. Transfer the three column bounds to H, retaining a margin for
the integer part of the global level. The threshold depends only on N.
-/

noncomputable section
namespace PS.Alloc
open Filter WangS4.Pack

def first (ν : ℝ) := ξ*ν + 0.000022
def second (ν τ : ℝ) := ξ*(3/8-ν) + τ/2
def third (τ : ℝ) := a-τ+0.000075

structure Room (N k H : ℕ) : Prop where
  large : 1 < (H:ℝ)
  scale : (2^k:ℝ) ≤ (H:ℝ)^(1.00003:ℝ)
  budget : (2^k:ℝ)^(0.624722:ℝ) ≤ (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ)

private theorem rounded {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hg : 2 ≤ (N:ℝ)^(1/100000:ℝ)) :
    (N:ℝ)^(0.6248:ℝ) ≤ (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ) := by
  have h₁ := Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 0.6248)
  have h₂ : 2 * (N:ℝ)^(0.6248:ℝ) ≤ (N:ℝ)^(0.6249:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  linarith only [h₁,h₂,Nat.lt_floor_add_one ((N:ℝ)^(0.6249:ℝ))]

theorem room : ∀ᶠ N : ℕ in atTop, ∀ k H : ℕ, 2^k ≤ 2*N → cut N < H → Room N k H := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 2] with N hN hg k H hk hH
  change 2 ≤ (N:ℝ)^(1/100000:ℝ) at hg
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₁ : (N:ℝ)^(99999/100000:ℝ) < H := (Nat.floor_lt (by positivity)).mp hH
  have h₂ : (2^k:ℝ) ≤ (N:ℝ)^(1.00001:ℝ) := by
    calc
      _ ≤ 2 * (N:ℝ) := by exact_mod_cast hk
      _ ≤ (N:ℝ)^(1/100000:ℝ) * (N:ℝ)^(1:ℝ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hn)]; norm_num
  refine ⟨(Real.one_le_rpow hn (by norm_num)).trans_lt h₁, h₂.trans ?_, ?_⟩
  · refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h₁.le (by norm_num : (0:ℝ) ≤ 1.00003))
    rw [← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  refine le_trans (Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 0.624722)) ?_
  rw [← Real.rpow_mul (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans (rounded hn hg)

private theorem ratio {H M : ℕ} (h : 1 < (H:ℝ))
    (hl : (H:ℝ)^(59/1000:ℝ) ≤ M) (hu : (M:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) :
    59/1000 ≤ Real.log M / Real.log H ∧ Real.log M / Real.log H ≤ 3/8 := by
  have hh := zero_lt_one.trans h
  have hm : 0 < (M:ℝ) := (Real.rpow_pos_of_pos hh _).trans_le hl
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hh _) hl
  have hhi := Real.log_le_log hm hu
  rw [Real.log_rpow hh] at hlo hhi
  exact ⟨(le_div_iff₀ (Real.log_pos h)).mpr hlo,(div_le_iff₀ (Real.log_pos h)).mpr hhi⟩

variable {k N H M : ℕ} {τ : ℝ}

private theorem Room.transfer (h : Room N k H) {u w : ℝ} (hu : 0 ≤ u)
    (hw : 1.00003*u ≤ w) : (2^k:ℝ)^u ≤ (H:ℝ)^w := by
  refine (Real.rpow_le_rpow (by positivity) h.scale hu).trans ?_
  rw [← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h.large.le hw

theorem Room.columns (h : Room N k H) (hl : (H:ℝ)^(59/1000:ℝ) ≤ M)
    (hu : (M:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) (ht : 0 ≤ τ) (hta : τ ≤ a) :
    let ν := Real.log M / Real.log H
    let U := (2^k:ℝ)^first ν
    let V := (2^k:ℝ)^second ν τ
    let W := (2^k:ℝ)^third τ
    let σ := 1.00003 * τ
    1 ≤ U ∧ 1 ≤ V ∧ 1 ≤ W ∧ U*V*W ≤ (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ) ∧
    0 ≤ σ ∧ σ ≤ 1/4-(1/1000000)/2 ∧
    U ≤ (H:ℝ)^(ν-(1/1000000)/3) ∧
    V ≤ (H:ℝ)^(3/8-ν+σ/2) ∧
    W ≤ (H:ℝ)^(1/4-σ-(1/1000000)/2) := by
  intro ν U V W σ
  have hx : 59/1000 ≤ ν ∧ ν ≤ 3/8 := ratio h.large hl hu
  have hf : 0 ≤ first ν := by unfold first ξ; linarith only [hx.1]
  have hs : 0 ≤ second ν τ := by unfold second ξ; linarith only [hx.2,ht]
  have hw : 0 ≤ third τ := by unfold third; linarith only [hta]
  have hk : 1 ≤ (2^k:ℝ) := one_le_pow₀ (by norm_num)
  refine ⟨Real.one_le_rpow hk hf,Real.one_le_rpow hk hs,Real.one_le_rpow hk hw,?_,
    mul_nonneg (by norm_num) ht,?_,h.transfer hf ?_,h.transfer hs ?_,h.transfer hw ?_⟩
  · unfold U V W
    rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_le hk ?_).trans h.budget
    unfold first second third ξ a
    linarith only [ht]
  · unfold σ
    unfold a at hta
    linarith only [hta]
  · unfold first ξ
    linarith only [hx.1]
  · unfold second ξ σ
    linarith only [hx.2]
  · unfold third a σ
    linarith

/- Adapted from Goldbach-Proofs contributors, tazocin, Apache-2.0,
   WuWangProducts.lean, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
   The length induction needs no roughness assumption on the primes. -/
theorem list_length {ι : Type} {P : Finset ℕ} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (hg : Primes P k v g) (l : List ι) : Length k (l.map v).sum (l.map g).prod := by
  induction l with
  | nil => exact length_one k
  | cons i l ih => simpa only [List.map_cons,List.sum_cons,List.prod_cons] using (hg.size i).mul ih

end PS.Alloc
end

end PsAllocScaleScope

section PsFactorsScope

/-!
For each nonzero coefficient, count only the distinct prime divisors outside
the seed support. This controls the number of choices for the next row even
when several rows are supported at the same prime.
-/

namespace PS
open Finset WangS4.Pack WangSieve Dyadic2k.RI

private theorem factors_aux {ι : Type} {P : Finset ℕ} {k : ℕ}
    {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} (hg : Primes P k v g)
    (s : ArithmeticFunction ℂ) (hb : ∀ n, ‖s n‖ ≤ 1)
    (hp : ∀ n, s n ≠ 0 → n.primeFactors ⊆ P) (l : List ι) (d : ℕ)
    (hd : ((l.map g).prod * s) d ≠ 0) :
    (d.primeFactors \ P).card ≤ l.length ∧
      ‖((l.map g).prod * s) d‖ ≤ (l.length.factorial : ℝ) := by
  induction l generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil,
      Nat.factorial_zero, Nat.cast_one] at hd ⊢
    exact ⟨by rw [sdiff_eq_empty_iff_subset.mpr (hp d hd), card_empty], hb d⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc] at hd ⊢
    have hc : (d.primeFactors \ P).card ≤ (i :: l).length := by
      obtain ⟨p,n,rfl,hp',hn⟩ := WangS4.Pack.split_mul hd
      have hpn := (hg.prime i p hp').1
      have hn0 : n ≠ 0 := fun e => hn (by simp [e])
      have hsub : (p*n).primeFactors \ P ⊆ insert p (n.primeFactors \ P) := by
        intro q hq
        obtain ⟨hqd,hout⟩ := mem_sdiff.mp hq
        obtain ⟨hq',hdv,_⟩ := Nat.mem_primeFactors.mp hqd
        rcases hq'.dvd_mul.mp hdv with h|h
        · exact mem_insert.mpr (Or.inl ((Nat.dvd_prime hpn).mp h |>.resolve_left hq'.ne_one))
        · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hq',h,hn0⟩,hout⟩))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.succ_le_succ (ih n hn).1))
    refine ⟨hc,?_⟩
    rw [convolution_apply]
    have hsub : d.primeFactors \ P ⊆ d.divisors := by
      intro p h
      obtain ⟨_,hp',hd'⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp h).1
      exact Nat.mem_divisors.mpr ⟨hp',hd'⟩
    rw [← sum_subset hsub (by
      intro p hpd h
      have hz : g i p = 0 := by
        by_contra hne
        obtain ⟨hpr,hp'⟩ := hg.prime i p hne
        obtain ⟨hdv,hd0⟩ := Nat.mem_divisors.mp hpd
        exact h (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hdv,hd0⟩,hp'⟩)
      rw [hz,zero_mul])]
    calc
      _ ≤ ∑ _p ∈ d.primeFactors \ P, (l.length.factorial : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _) (hg.bounded i p) |>.trans
        by_cases hn : ((l.map g).prod * s) (d/p) = 0
        · rw [hn, norm_zero]
          positivity
        exact (ih _ hn).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, List.length_cons, Nat.factorial_succ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem Primes.bound {ι : Type} {P k} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (hg : Primes P k v g) (l : List ι) (d : ℕ) :
    ‖(l.map g).prod d‖ ≤ (l.length.factorial : ℝ) := by
  by_cases hd : (l.map g).prod d = 0
  · rw [hd,norm_zero]
    positivity
  have h1 : ∀ n, ‖(1 : ArithmeticFunction ℂ) n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 1
    · simp [hn]
    rw [ArithmeticFunction.one_apply_ne hn,norm_zero]
    exact zero_le_one
  have hs : ∀ n, (1 : ArithmeticFunction ℂ) n ≠ 0 → n.primeFactors ⊆ P := by
    intro n hn
    simp [WangS4.Pack.one_value hn]
  simpa only [mul_one] using (factors_aux hg 1 h1 hs l d (by rwa [mul_one])).2

theorem Primes.seed_bound {ι : Type} {k N : ℕ} {η : ℝ} {seed : ArithmeticFunction ℝ}
    {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (hg : Primes (primeSet η N) k v g) (hs : Seed η N seed) (l : List ι) (d : ℕ) :
    ‖(liftSeed seed * (l.map g).prod) d‖ ≤ (l.length.factorial : ℝ) := by
  rw [mul_comm]
  by_cases hd : ((l.map g).prod * liftSeed seed) d = 0
  · rw [hd,norm_zero]
    positivity
  refine (factors_aux hg _ ?_ ?_ l d hd).2
  · intro n
    change ‖(seed n : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hs.bounded n
  · intro n hn
    exact hs.prime n (fun hz => hn (by simp [liftSeed,hz]))

end PS

end PsFactorsScope

section PsSeriesScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin,
SynthLichtman2023TwfGoldbachUpperBound33907/WuWangProducts.lean,
WuPrefixPieces.lean and WuPrefixRows.lean at
179912877bbcea1146409ff2eb00f3fa9d2e7521.
Those proofs adapt Goldbach-Proofs, PortWangSieveS2SecondCutoffBaseLower
and PortWangSieveS1BaseCountLowerPremise at
acd786e73c02e7cfeba4e7cda998230a839c7413.
Here the individual rows retain their prime support outside a prescribed
set, and marks outside the given list are set to zero.
-/

noncomputable section
namespace PS

open Finset WangS4.Pack WuChen.Mesh Dyadic2k.RI
open WangSieve (primeSet primeSet_mem band_mem)
open WangS1 (bin)
open WangS1.Split (tagWeight bin_covers)
open scoped Classical

theorem rank_primes {k D r : ℕ} {Q P : Finset ℕ} {t : Bool}
    {A : (Fin r → ℝ) → Prop} (f : Frame k D Q) (hk : 0 < k) (hp : Disjoint P Q)
    (ha : ∀ j ∈ boxProfiles Q (2^k) r D t, A (fun i => tagWeight k (j i))) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ)
      (v : ι → Fin r → ℝ) (g : ι → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ rosserExpansionCost (2^k) r ∧
      (∀ a, Primes P k (v a) (g a) ∧ A (v a)) ∧
      ∀ d, rosserDegreeCount Q r D t d = ∑ a, w a * (∏ j, g a j) d := by
  choose w g hw hg he using fourier_tuple (r := r) f.level₂ f.level_cap f.prime f.cap' t
  let B := boxProfiles Q (2^k) r D t
  let F := ↥B × Grid k r
  refine ⟨F, inferInstance, fun a => w a.1.val a.2,
    fun a b => tagWeight k (a.1.val b), fun a => g a.1.val a.2, ?_, ?_, ?_⟩
  · have hcnt : B.card ≤ (Nat.log 2 (2^k)+1)^r := by
      refine (card_le_card (filter_subset ..)).trans_eq ?_
      simp [Fintype.card_piFinset, prod_const]
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold F
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (fun j _ => hw j.val)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, rosserExpansionCost]
    refine mul_le_mul (by exact_mod_cast hcnt) ?_ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro a
    have h := hg a.1.val a.2
    refine ⟨⟨fun i n => (h i n).1, ?_, ?_⟩, ha _ a.1.property⟩
    · intro i n hn
      obtain ⟨hm, hj⟩ := mem_filter.mp ((h i n).2 hn)
      have hs := bin_covers hk (f.cap n hm)
      rw [bin, hj] at hs
      exact hs
    intro i n hn
    have hm := (mem_filter.mp ((h i n).2 hn)).1
    exact ⟨f.prime n hm, fun hnP => disjoint_left.mp hp hnP hm⟩
  intro d
  refine (rosser_group_by_bins Q (2^k) r D d t f.cap').trans ?_
  unfold F
  rw [Fintype.sum_prod_type, ← sum_attach B]
  exact sum_congr rfl fun j _ => he j.val d

theorem mark_primes {k n N : ℕ} {η z : ℝ} {xs : List ℕ}
    (hN : 2 ≤ N) (hl : N ≤ 2^k) (he : η ≤ z) (hx : ∀ i ∈ xs, z ≤ bot n i) :
    ∃ g : ℕ → ArithmeticFunction ℂ, Primes (primeSet η N) k (top n) g ∧
      liftSeed (WuChen.Mesh.mark n N xs) = (xs.map g).prod := by
  let g (i : ℕ) := if i ∈ xs then primeRow n N i else 0
  have hm (i p : ℕ) (h : g i p ≠ 0) : i ∈ xs ∧ p ∈ cellPrimes n N i := by
    have hi : i ∈ xs := by
      by_contra hi
      exact h (by simp [g, hi])
    refine ⟨hi, digit_mem_of_ne_zero ?_⟩
    intro hz
    exact h (by simp [g, hi, primeRow, liftSeed, hz])
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i p
    by_cases hi : i ∈ xs
    · simpa [g, hi, primeRow, liftSeed] using digit_abs_le_one n N i p
    simp [g, hi]
  · intro i p hp
    exact (band_mem.mp (hm i p hp).2).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (top_nonneg n i))
  · intro i p hp
    obtain ⟨hi, hpi⟩ := hm i p hp
    obtain ⟨hpr, _, _, hbot, _⟩ := band_mem.mp hpi
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact ⟨hpr, fun hu => hbot.not_ge ((primeSet_mem.mp hu).2.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le h1 (he.trans (hx i hi))))⟩
  rw [lift_mark]
  exact congrArg List.prod (List.map_congr_left fun i hi => (ite_eq_left hi).symm)

theorem Primes.join {ι κ : Type} {P : Finset ℕ} {k : ℕ} {v : ι → ℝ} {u : κ → ℝ}
    {f : ι → ArithmeticFunction ℂ} {g : κ → ArithmeticFunction ℂ}
    (hf : Primes P k v f) (hg : Primes P k u g) :
    Primes P k (Sum.elim v u) (Sum.elim f g) := by
  constructor
  · rintro (i | j)
    · exact hf.bounded i
    exact hg.bounded j
  · rintro (i | j)
    · exact hf.size i
    exact hg.size j
  rintro (i | j)
  · exact hf.prime i
  exact hg.prime j

end PS
end

end PsSeriesScope

section PsAllocScope

/-!
An admissible placement gives a uniform bound for each Fourier summand.
The small seed belongs to the first column only. Permutation invariance
then recovers the original convolution without changing the term.
-/

namespace PS
open Filter WangS4.Pack WangSieve WuChen.Mesh Pascal.Prime

theorem allocated :
    ∀ᶠ N : ℕ in atTop, ∀ k H M : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      cut N < H → H ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ M → (M:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      ∀ {ι : Type} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {η : ℝ} {seed : ArithmeticFunction ℝ},
      Primes (primeSet η N) k v g → Seed η N seed → ∀ l : List ι, ∀ J : ℕ, l.length ≤ J →
      Packed v l (Real.log M / Real.log H) → ∀ w : ℂ,
      SplitCost (1/1000000) H M (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ)
        (fun n => (w * (liftSeed seed * (l.map g).prod) n).re) (8*(J.factorial:ℝ)^3*‖w‖) := by
  filter_upwards [Alloc.room] with N hN k H M hk hcov hc _ hl hu ι v g η seed hg hs l J hJ hp w
  obtain ⟨τ,q,r,s,ht,hta,hperm,hq,hr,hw⟩ := hp
  obtain ⟨hU,hV,hW,hp,hσ,hσ',hx,hy,hz⟩ := (hN k H hk hc).columns hl hu ht hta
  have hlen := hperm.length_eq
  rw [List.length_append,List.length_append] at hlen
  have hfac (i : ℕ) (hi : i ≤ J) : (i.factorial:ℝ) ≤ J.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le hi)
  have hC : 1 ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hfirst : Length k (Alloc.first (Real.log M / Real.log H))
      (liftSeed seed * (q.map g).prod) := by
    refine ((rank_seed_length hcov hs).mul (Alloc.list_length hg q)).mono ?_
    unfold Alloc.first
    linarith only [hq]
  have hsecond := (Alloc.list_length hg r).mono hr
  have hthird := (Alloc.list_length hg s).mono hw
  have heq : liftSeed seed * (l.map g).prod =
      (liftSeed seed * (q.map g).prod) * (r.map g).prod * (s.map g).prod := by
    rw [(hperm.map g).prod_eq]
    simp only [List.map_append,List.prod_append,mul_assoc]
  rw [heq]
  exact complex_cost w hC hU hV hW hp hσ hσ' hx hy hz
    (fun n => ⟨(hg.seed_bound hs q n).trans (hfac _ (by omega)),hfirst n⟩)
    (fun n => ⟨(hg.bound r n).trans (hfac _ (by omega)),hsecond n⟩)
    (fun n => ⟨(hg.bound s n).trans (hfac _ (by omega)),hthird n⟩)

end PS

end PsAllocScope

section PsRankScope

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach-Proofs contributors, tazocin,
   SynthLichtman2023TwfGoldbachUpperBound33907/WuPrefixRank.lean,
   179912877bbcea1146409ff2eb00f3fa9d2e7521, which in turn adapts
   PortWangSieveS2SecondCutoffBaseLower/Weights.lean,
   acd786e73c02e7cfeba4e7cda998230a839c7413.
   We retain prime support in all rows and add the costs of the three
   columns at a fixed rank before summing over the signs. -/

noncomputable section
namespace PS
open Finset Filter Dyadic2k.RI WangS4.Pack WuChen.Mesh Goldbach.Dyadic2k.HighModulus
open WangSieve (band band_mem Seed band_disjoint primeSet)
open WangS1.Split (tagWeight)
open Pascal.Prime
open scoped Classical

private theorem cost_sum {ι : Type} [Fintype ι] {H M : ℕ} {B e c : ℝ} {lam : ℕ → ℝ}
    (f : ι → ℕ → ℝ) (w : ι → ℝ)
    (hf : ∀ i, SplitCost e H M B (f i) (w i)) (hw : (∑ i, w i) ≤ c)
    (he : ∀ m, lam m = ∑ i, f i m) : SplitCost e H M B lam c := by
  intro a T t ht h
  simp_rw [he, Finset.sum_mul]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hf i a T t ht h).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hw ht

private theorem cost_sign {H M : ℕ} {B e c : ℝ} {f : ℕ → ℝ}
    (r : ℕ) (hs : SplitCost e H M B f c) :
    SplitCost e H M B (fun m => (-1:ℝ)^r * f m) c := by
  intro a T t ht h
  simp only [mul_assoc, ← Finset.mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hs a T t ht h

theorem all_ranks (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k H M : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      cut N < H → H ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ M → (M:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      ∀ {n D : ℕ} {xs : List ℕ} {η z : ℝ} {seed : ArithmeticFunction ℝ} {t : Bool},
      0 < η → η ≤ z → ⌈2/η⌉₊ ≤ R → (∀ i ∈ xs, z ≤ bot n i) →
      Frame k D (band η z N) → Seed η N seed →
      (∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles (band η z N) (2^k) r D t,
        Packed (Sum.elim (top n) (fun i => tagWeight k (j i)))
          (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) (Real.log M / Real.log H)) →
      SplitCost (1/1000000) H M (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ)
        (↑(WuChen.Mesh.mark n N xs * (seed * rosserArithmeticWeight (band η z N) D t)) : ℕ → ℝ)
        (8*((xs.length+R).factorial:ℝ)^3 * ∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) := by
  filter_upwards [allocated, eventually_ge_atTop 2] with N hA hN
  intro k H M hl hu hcut hH hM hM' n D xs η z seed t hη hz hR hx f hs ha
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hu
    omega
  obtain ⟨g,hg,hgm⟩ := mark_primes hN hu hz hx
  let B := liftSeed seed * (xs.map g).prod
  let c (r : Fin (R+1)) (m : ℕ) := (-1:ℝ)^r.val * rankPiece B (band η z N) r.val D t m
  refine cost_sum c (fun r => 8*((xs.length+R).factorial:ℝ)^3 *
    rosserExpansionCost (2^k) r.val) ?_ ?_ ?_
  · intro r
    apply cost_sign
    have hr := Nat.le_of_lt_succ r.isLt
    obtain ⟨ι,hι,w,v,g',hw,hg',he⟩ := rank_primes (t := t)
      (A := fun v : Fin r.val → ℝ => Packed (Sum.elim (top n) v)
        (xs.map Sum.inl ++ (List.finRange r.val).map Sum.inr) (Real.log M / Real.log H))
      f hk (band_disjoint η z N) (ha _ hr)
    let piece (i : ι) (m : ℕ) := (w i * (B * ∏ j, g' i j) m).re
    refine cost_sum piece (fun i => 8*((xs.length+R).factorial:ℝ)^3 * ‖w i‖) ?_ ?_ ?_
    · intro i
      have hp := hA k H M hl hu hcut hH hM hM' (hg.join (hg' i).1) hs
        (xs.map Sum.inl ++ (List.finRange r.val).map Sum.inr)
        (xs.length+R) (by simpa using hr) (hg' i).2 (w i)
      rw [sum_rows_product, ← Fin.prod_univ_def, ← mul_assoc] at hp
      exact hp
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    intro m
    change (∑ j ∈ m.divisors, B j * rosserDegreeCount (band η z N) r.val D t (m / j)).re = _
    simp_rw [he, mul_sum]
    rw [sum_comm, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show piece i m = (w i * (B * ∏ j, g' i j) m).re from rfl, convolution_apply, mul_sum]
    exact congrArg Complex.re (sum_congr rfl fun j _ => by ring)
  · rw [← mul_sum]
  intro m
  have hR' : ⌈1/(η/2)⌉₊ ≤ R := by
    rw [show (1:ℝ)/(η/2) = 2/η by field_simp]
    exact hR
  have hp (p : ℕ) (hm : p ∈ band η z N) : ((2^k:ℕ):ℝ)^(η/2) ≤ p :=
    (block_half hN hl hη.le).trans (band_mem.mp hm).2.2.2.1.le
  unfold c B
  rw [← hgm, ← lift_mul, ← mul_assoc, mul_comm (WuChen.Mesh.mark n N xs)]
  exact rank_weighted f (half_pos hη) hR' hp t _ m

end PS
end

end PsRankScope

section PsSeparateScope

/- Adapted from Goldbach-Proofs contributors, tazocin, Apache-2.0,
   179912877bbcea1146409ff2eb00f3fa9d2e7521, WuPrefixRank.
   Transfer the rank cost to one logarithmic power for every allowed rectangle. -/

namespace PS
open Filter Finset Dyadic2k.RI WangS4.Pack WuChen.Mesh Pascal.Prime
open WangSieve (Seed band eventually_of_block eventually_on_block floor_power_tendsto)

private theorem block_log {N H k : ℕ} (hN : 2 ≤ N) (hl : 2^k ≤ 2*N)
    (hH : cut N < H) : 99999/100000 * Real.log N < Real.log H ∧
      1 + (k:ℝ) ≤ 10 * Real.log H := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hh : (N:ℝ)^(99999/100000:ℝ) < H := Nat.lt_of_floor_lt hH
  have ht := Real.log_lt_log (by positivity) hh
  rw [Real.log_rpow hp] at ht
  have hu : (2:ℝ)^k ≤ 2*N := by exact_mod_cast hl
  have hb := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne'] at hb
  have h2 := Real.log_le_log (by norm_num) hn
  have hk := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k)
  exact ⟨ht, by linarith only [hb, ht, h2, hk, Real.log_two_gt_d9]⟩

private theorem short_range {H M : ℕ} (hH : 0 < Real.log H)
    (hl : (H:ℝ)^(59/1000:ℝ) ≤ M) (hu : (M:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) :
    59/1000 ≤ Real.log M / Real.log H ∧ Real.log M / Real.log H ≤ 3/8 := by
  have hp : 0 < (H:ℝ) := by
    by_contra! he
    rw [le_antisymm he (Nat.cast_nonneg H), Real.log_zero] at hH
    exact lt_irrefl _ hH
  have hm : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hl
  rw [le_div_iff₀ hH, div_le_iff₀ hH, ← Real.log_rpow hp, ← Real.log_rpow hp]
  exact ⟨Real.log_le_log (by positivity) hl, Real.log_le_log hm hu⟩

theorem separate {n : ℕ} {xs : List ℕ} {η z d : ℝ} {t : Bool}
    (hη : 0 < η) (he : η < min z (1/100000)) (hz : 0 < z) (hz' : z ≤ 9/100)
    (hd : 2*z ≤ d) (hd1 : d ≤ 1) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (ha : Allows n xs d z t) :
    ∃ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
      ∀ H : ℕ, cut N < H → H ≤ N →
      Flexible (1/1000000) L H (⌊(N:ℝ)^(0.6249:ℝ)⌋₊:ℝ)
        (↑(WuChen.Mesh.mark n N xs * (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ t)) : ℕ → ℝ) := by
  let R := ⌈2/η⌉₊
  let C := ((xs.length+R).factorial:ℝ)^3
  have hC : 0 ≤ C := by unfold C; positivity
  have hd0 : 0 < d := by linarith
  have he' : η ≤ z := he.le.trans (min_le_left ..)
  obtain ⟨J, _, hcost⟩ := block_cost R
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨J+1, eventually_of_block ?_⟩
  filter_upwards [hcost, suffix_eventually (t := t) (τ := 1/100000) R hη hz hd (by norm_num),
    eventually_on_block (eventually_ge_atTop 2),
    eventually_on_block ((floor_power_tendsto hd0).eventually_ge_atTop 2),
    eventually_on_block (ht.eventually_ge_atTop (2*(C*10^J+1))),
    eventually_on_block (all_ranks R)] with k hc hp hn' hD hlog hr N hl hu seed hs H hH huH
  have hN := hn' N hl
  obtain ⟨h1,h2⟩ := block_log hN hl hH
  have h3 : C*10^J ≤ Real.log H := by
    have hb : 2*(C*10^J+1) ≤ Real.log N := hlog N hl
    linarith only [hb, h1, show 0 ≤ C*10^J by positivity]
  have h4 : 0 < Real.log H := by linarith only [h2, Nat.cast_nonneg (α := ℝ) k]
  refine ⟨fun r _ => leaf_single_abs (le_trans (by decide) hN) hn hx he' hs _ t r, ?_⟩
  intro M hM hM'
  obtain ⟨hν,hν'⟩ := short_range h4 hM hM'
  have hf := rank_frame (η := η) hN hu hz' hd1 (hD N hl)
  have hspl := hr N hl k H M hl hu hH huH hM hM' (t := t) hη he' le_rfl hx hf hs
    (fun r h j hj => ha r _ (hp N hl hu r h j hj) _ hν hν')
  have hfee : 8*C * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ Real.log H ^ (J+1) := by
    rw [mul_comm 8, mul_assoc]
    calc
      _ ≤ C * (1+(k:ℝ))^J := mul_le_mul_of_nonneg_left hc hC
      _ ≤ C * (10 * Real.log H)^J :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 J) hC
      _ = C * 10^J * Real.log H ^ J := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
  intro a T B hB htest
  exact (hspl a T B hB htest).trans (mul_le_mul_of_nonneg_right hfee hB)

end PS

end PsSeparateScope

section PsDistAuxScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from WuDist.lean by Goldbach-Proofs contributors, tazocin,
179912877bbcea1146409ff2eb00f3fa9d2e7521. The original adapts
PortWangSieveS2SecondCutoffBaseLower/Weights.lean, AP and Repair,
revision acd786e73c02e7cfeba4e7cda998230a839c7413.
Use the fixed positive shift on the truncated interval. Each term gets
a separate flexible factorization and a two-sided distribution bound.
-/

noncomputable section
namespace PS
open Finset Filter Dyadic2k.RI WuChen.Mesh
open WangSieve hiding mark
open scoped Classical

/-- Distribution on an interval with a fixed positive even shift. -/
def ShiftDistribution : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (L : ℕ) {ε : ℝ}, 0 < ε →
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ B : ℕ, (B:ℝ) ≤ (N:ℝ)^(0.6249:ℝ) →
      ∀ w : ArithmeticFunction ℝ, WangSieve.Supported B w →
      (∀ q, w q ≠ 0 → N.Coprime q) →
      (∀ H : ℕ, cut N < H → H ≤ N → Pascal.Prime.Flexible (1/1000000) L H (B:ℝ) w) →
      |weighted k N w - (N:ℝ) * oddTotientMass B w| ≤ ε * WangSieve.base N

variable {n N : ℕ} {xs : List ℕ} {d z η δ : ℝ}

private theorem leaf_cap (hN : 1 ≤ N) (hm : (xs.map (top n)).sum + d ≤ PS.D) :
    leafLevel n N xs d ≤ ⌊(N:ℝ)^(0.6249:ℝ)⌋₊ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  unfold leafLevel smallLevel
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (N:ℝ)^(xs.map (top n)).sum * ((N:ℝ)^(1/100000:ℝ) * (N:ℝ)^d) :=
      mul_le_mul (Nat.floor_le (by positivity))
        (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (N:ℝ)^((xs.map (top n)).sum + (1/100000+d)) := by
      rw [Real.rpow_add hp, Real.rpow_add hp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by unfold PS.D at hm; linarith only [hm])

private theorem leaf_mass_extend {B M : ℕ} {w : ArithmeticFunction ℝ}
    (hs : Supported B w) (hBM : B ≤ M) : oddTotientMass B w = oddTotientMass M w := by
  apply sum_subset
  · intro r hr
    obtain ⟨hi, ho⟩ := mem_filter.mp hr
    obtain ⟨h₀, h₁⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,h₁.trans hBM⟩, ho⟩
  · intro r hr hn
    have h₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hw := hs r (fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,h.2⟩, h.1⟩))
    rw [hw, zero_div]

private def leaf_term (n N : ℕ) (xs : List ℕ) (η z d : ℝ) (t : Bool)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  mark n N xs * (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ t)

private theorem leaf_input (hN : 1 ≤ N) (hη : η ≤ z) {seed : ArithmeticFunction ℝ}
    (hs : Seed η N seed) (n : ℕ) (xs : List ℕ) (d : ℝ) (t : Bool) :
    Supported (leafLevel n N xs d) (leaf_term n N xs η z d t seed) ∧
    (∀ r, leaf_term n N xs η z d t seed r ≠ 0 → N.Coprime r) := by
  cases t with
  | true =>
    exact ⟨leafUpper_support hN hs le_rfl, fun _ hr => leafUpper_coprime hN hη hs hr⟩
  | false =>
    have he : leaf_term n N xs η z d false seed = leafLower n N xs η z d seed seed := by
      simp only [leaf_term, leafLower, presievedLower, sub_self, zero_mul, add_zero]
    rw [he]
    exact ⟨leafLower_support hN hs hs le_rfl, fun _ hr => leafLower_coprime hN hη hs hs hr⟩

private theorem leaf_join {k M : ℕ} {x y w : ArithmeticFunction ℝ}
    (hx : (N:ℝ) * oddTotientMass M x ≤ weighted k N x + δ/3*base N)
    (hy : (N:ℝ) * oddTotientMass M y ≤ weighted k N y + δ/3*base N)
    (hw : weighted k N w ≤ (N:ℝ) * oddTotientMass M w + δ/3*base N) :
    (N:ℝ) * oddTotientMass M (x + (y-w)) - δ*base N ≤ weighted k N (x + (y-w)) := by
  have hmass : oddTotientMass M (x + (y-w)) =
      oddTotientMass M x + (oddTotientMass M y - oddTotientMass M w) := by
    simp only [oddTotientMass, add_apply, sub_apply, add_div, sub_div, sum_add_distrib,
      sum_sub_distrib]
  have hsum : weighted k N (x + (y-w)) = weighted k N x + (weighted k N y - weighted k N w) := by
    simp only [weighted, divisorSum, add_apply, sub_apply, sum_add_distrib, sum_sub_distrib,
      mul_add, mul_sub]
  rw [hmass, hsum]
  linarith only [hx, hy, hw]

private theorem leaf_term_bounds {t : Bool}
    (hsh : ShiftDistribution) (k : ℕ) (hk : 1 ≤ k)
    (hz : 0 < z) (hz' : z ≤ 9/100) (hd : 2*z ≤ d) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (hm : (xs.map (top n)).sum + d ≤ PS.D)
    (ht : Allows n xs d z t) (hδ : 0 < δ) (hη : 0 < η) (hη' : η < min z (1/100000)) :
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
      let w := leaf_term n N xs η z d t seed
      (N:ℝ) * oddTotientMass (leafLevel n N xs d) w ≤ weighted k N w + δ*base N ∧
      weighted k N w ≤ (N:ℝ) * oddTotientMass (leafLevel n N xs d) w + δ*base N := by
  have ha : 0 ≤ (xs.map (top n)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    unfold top step
    positivity
  have hd' : d ≤ 1 := by unfold PS.D at hm; linarith only [ha, hm]
  obtain ⟨L, hL⟩ := separate hη hη' hz hz' hd hd' hn hx ht
  filter_upwards [eventually_ge_atTop (1:ℕ), hL, hsh k hk L hδ]
    with N hN hsep hp hspec seed hs
  have hcap := leaf_cap hN hm
  obtain ⟨hsup, hc⟩ := leaf_input hN (hη'.le.trans (min_le_left _ _)) hs n xs d t
  have hw : Supported ⌊(N:ℝ)^(0.6249:ℝ)⌋₊ (leaf_term n N xs η z d t seed) :=
    fun r hr => hsup r (fun he => hr ⟨he.1, he.2.trans hcap⟩)
  have he := hp hspec _ (Nat.floor_le (by positivity)) _ hw hc (hsep seed hs)
  dsimp only
  rw [leaf_mass_extend hsup hcap]
  rw [abs_le] at he
  constructor <;> linarith only [he.1, he.2]

theorem dist_of_distribution {n : ℕ} {xs : List ℕ} {z d : ℝ}
    (hsh : ShiftDistribution) (k : ℕ) (hk : 1 ≤ k)
    (hz : 0 < z) (hz' : z ≤ 9/100) (hd : 2*z ≤ d) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (hm : (xs.map (top n)).sum + d ≤ PS.D)
    (ha : ∀ t : Bool, Allows n xs d z t) :
    DistUpper k n xs d z ∧ DistLower k n xs d z := by
  constructor
  · intro ε hε η hη hη'
    filter_upwards [leaf_term_bounds hsh k hk hz hz' hd hn hx hm (ha true) hε hη hη']
      with N ht hspec aU hu
    exact (ht hspec aU hu).2
  · intro ε hε η hη hη'
    have hδ : 0 < ε/3 := by positivity
    filter_upwards [leaf_term_bounds hsh k hk hz hz' hd hn hx hm (ha true) hδ hη hη',
      leaf_term_bounds hsh k hk hz hz' hd hn hx hm (ha false) hδ hη hη']
      with N ht hf hspec aL aU hl hu
    dsimp only [leafLower, presievedLower]
    rw [sub_mul, mul_add, mul_sub]
    exact leaf_join (hf hspec aU hu).1 (ht hspec aL hl).1 (ht hspec aU hu).2

end PS
end

end PsDistAuxScope
