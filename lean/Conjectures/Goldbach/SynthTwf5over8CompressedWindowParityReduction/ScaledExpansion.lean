import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Packing

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/PackExpansion.lean
A relative error in the logarithm allows unsplit marks from a sufficiently fine fixed mesh. -/
/- PackExpansion -/
section

/-!
A three-factor real expansion with the last factor restricted to
squarefree numbers. Adapted from RoughSemiprimeJointTenth.WeightedDistribution
and WeakChenLi2026S2SieveLower.WeightedDistribution (goldbach-proofs,
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
The original coordinate expansion is WangS1.Split in
PortWangSieveS1BaseCountLowerPremise.Expansion.
-/

noncomputable section
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Choice signed signed_le Bounded Length Rough mass Rows coord
  output conv_apply_real coord_zero coord_le expand_coord split_mul one_value support_iff)
namespace BB.WinPack

variable {k J : ℕ} {ν q u t : ℝ} {f g h : ArithmeticFunction ℂ}

private theorem scaled_log_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (h : ∀ i n, g i n ≠ 0 → (0.99999*v i) * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ))
    (l : List ι) {n : ℕ} (hn : (l.map g).prod n ≠ 0) :
    (0.99999*mass v l) * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ) := by
  induction l generalizing n with
  | nil =>
    have he : n = 1 := one_value hn
    simp [mass,he]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons] at hn
    obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
    have h₁ : a ≠ 0 := fun he => ha (by simp [he])
    have h₂ : b ≠ 0 := fun he => hb (by simp [he])
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    simp only [mass,List.map_cons,List.sum_cons]
    have hv := ih hb
    unfold mass at hv
    linarith only [hv,h i a ha]

private theorem scaled_lower_prod {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (h : ∀ i n, g i n ≠ 0 → (0.99999*v i) * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ))
    (l : List ι) (hq : mass v l ≤ 1)
    {seed : ArithmeticFunction ℂ} {n : ℕ} (hn : (seed * (l.map g).prod) n ≠ 0) :
    (2^k:ℝ)^(mass v l - 1/100000) ≤ n := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => ha (by simp [he])
  have hb' : 0 < b := Nat.pos_of_ne_zero fun he => hb (by simp [he])
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left b ha'))
  rw [Real.rpow_def_of_pos (by positivity),← Real.le_log_iff_exp_le (by positivity)]
  have ht := scaled_log_list h l hb
  rw [mul_comm (Real.log _)]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hq])
    (Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))) ht

private theorem scaled_bounded_mask (h : Bounded J f) : Bounded J (mask f) := by
  intro n
  by_cases hn : Squarefree n
  · simpa [mask,hn] using h n
  simp [mask,hn]

private theorem scaled_packet (z : ℂ) (hz : Limits ν q u t)
    (hf : Bounded J f) (hg : Bounded J g) (hh : Bounded J h)
    (hu : Length k (q+1/100000) f)
    (hfl : ∀ n, f n ≠ 0 → (2^k:ℝ)^(q-1/100000) ≤ n)
    (hb : Length k u g) (hd : Length k t h) (hr : Rough k g) (hs : Rough k h) :
    Expansion k J ν (fun n => (z * (f*(g*mask h)) n).re) (8 * ‖z‖) := by
  refine Expansion.mk (fun v : Choice => signed v z)
    (fun v => coord v.1 f * (coord v.2.1 g * coord v.2.2 (mask h))) ?_ ?_ ?_
  · refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    norm_num [Choice,Fintype.card_prod]
  · intro v
    exact ⟨_,_,_,_,_,_,hz,coord_le v.1 hf,coord_le v.2.1 hg,coord_le v.2.2 (scaled_bounded_mask hh),
      fun n hn => ⟨by positivity,by simpa using hu n (coord_zero v.1 hn)⟩,
      fun n hn => by simpa using hfl n (coord_zero v.1 hn),
      fun n hn => ⟨by positivity,by simpa using hb n (coord_zero v.2.1 hn)⟩,
      fun n hn => ⟨by positivity,by simpa using hd n (mask_ne (coord_zero v.2.2 hn)).2⟩,
      fun n hn => hr n (coord_zero v.2.1 hn),
      fun n hn => hs n (mask_ne (coord_zero v.2.2 hn)).2,
      fun _ hn => (mask_ne (coord_zero v.2.2 hn)).1,rfl⟩
  intro n
  rw [expand_coord]
  apply sum_congr rfl
  intro v _
  rw [output, show divisorConvolution (coord v.2.1 g) (coord v.2.2 (mask h)) =
    (↑(coord v.2.1 g * coord v.2.2 (mask h)) : ℕ → ℝ) from funext (conv_apply_real _ _),conv_apply_real]

theorem relative_expansion {r k J : ℕ} {ν : ℝ} {v : Fin r → ℝ}
    {l b d : List (Fin r)} {S : Fin r → Finset ℕ} {seed : ArithmeticFunction ℂ}
    {ξ : Type*} [Fintype ξ] (w : ξ → ℂ) (g : ξ → Fin r → ArithmeticFunction ℂ)
    {c : ℕ → ℂ} (hν : ν ≤ 0.3345) (hJ : r+1 ≤ J)
    (he : (List.finRange r).Perm (l ++ b ++ d))
    (hz : Limits ν (mass v l) (mass v b) (mass v d))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hS : ∀ i p, p ∈ S i → Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧
      (p:ℝ) ≤ (2^k:ℝ)^(v i) ∧ (0.99999*v i) * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ))
    (hg : ∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i))
    (hsq : ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x)
    (hc : ∀ n, c n = ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0)) :
    Expansion k J ν (fun n => (∑ e ∈ n.divisors, seed e * c (n/e)).re) (8 * ∑ a, ‖w a‖) := by
  have hlen : l.length + b.length + d.length = r := by
    simpa only [List.length_append,List.length_finRange] using he.length_eq.symm
  let U (a : ξ) := (l.map (g a)).prod
  let B (a : ξ) := (b.map (g a)).prod
  let D (a : ξ) := mask (d.map (g a)).prod
  let component (a : ξ) (n : ℕ) := (w a * (seed * U a * (B a * D a)) n).re
  have hpiece (a : ξ) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hrows : Rows k v (g a) := by
      refine ⟨fun i n => (hg a i n).1,fun i n hn => (hS i n ((hg a i n).2 hn)).2.2.1,?_⟩
      intro i n hn
      obtain ⟨hp,hs',_⟩ := hS i n ((hg a i n).2 hn)
      refine support_iff.mpr ⟨hp.pos,fun p hp' hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
    have hf : Bounded (0 + l.length + 1) (seed * U a) :=
      convolution_norm_le_divisors_pow hs (hrows.bound_list l)
    refine scaled_packet (w a) hz (hf.mono (by omega))
      ((hrows.bound_list b).mono (by omega)) ((hrows.bound_list d).mono (by omega))
      ((hl.mul (hrows.length_list l)).mono (by linarith)) ?_
      (hrows.length_list b) (hrows.length_list d) (hrows.rough_list b) (hrows.rough_list d)
    exact fun _ hn => scaled_lower_prod (seed := seed) (k := k) (v := v) (g := g a)
      (fun i n h' => (hS i n ((hg a i n).2 h')).2.2.2) l (by linarith only [hz.small,hν]) hn
  have hsum (n : ℕ) : c n = ∑ a, w a * (U a * (B a * D a)) n :=
    (hc n).trans (mask_identity w g he (fun i p hp => (hS i p hp).1)
      (fun a i n => (hg a i n).2) hsq n).symm
  apply (Expansion.sum component (fun a => 8 * ‖w a‖) hpiece).transfer
  · rw [← mul_sum]
  intro n
  simp_rw [hsum,mul_sum]
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold component
  rw [mul_assoc seed,convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun e _ => by ring)

end BB.WinPack
end
end
