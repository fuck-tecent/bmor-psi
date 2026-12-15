import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.WideLow

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickBody.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickBody -/
section

/-! Central bricks as bilinear forms on the coefficients of a Dirichlet convolution. -/

open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
open BB.Blocks (Site Body Tame action)
open scoped Classical

noncomputable section
namespace EXBrick.Brick.Wide

variable {r k H L : ℕ} {b : Brick r}

lemma other_tame (b : Brick r) (L : ℕ) (i : Fin r) (hl : 1000 ≤ Real.log H)
    (hr : (r.factorial:ℝ) ≤ Real.log H) : Tame H 7 7 (b.other L i) := by
  intro n hn
  have hi : Fintype.card {j : Fin r // j ≠ i} ≤ r :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  have hd : 1 ≤ n.divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (mem_Ioc.mp hn).1.ne'⟩
  have hm := card_ordered_le ((b.otherPoints L i).filter fun q => (∏ j, q j) = n) n
    (fun _ hq => ⟨other_prime (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)
  rw [other_apply, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (Nat.factorial r : ℝ) := by exact_mod_cast hm.trans (Nat.factorial_le hi)
    _ ≤ (Real.log H)^7 := hr.trans (le_self_pow₀ (by linarith) (by decide))
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1000).trans hl) _)
      (one_le_pow₀ (by exact_mod_cast hd))

private lemma central_product (s : Site k L) (hc : b.Central (2^k) L)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    2^k ≤ 400000*val q ∧ val q < L ∧ 1000*val q ≤ 999*L := by
  have hi (j : Fin r) := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).1
  have hlo : val b.lo ≤ val q := prod_le_prod fun j _ => (hi j).1.le
  have hhi : val q ≤ val b.hi := prod_le_prod fun j _ => (hi j).2
  have ht := (Nat.mul_le_mul_left 1000 hhi).trans hc.top
  have := s.big
  exact ⟨hc.bot.trans (Nat.mul_le_mul_left _ hlo), by omega, ht⟩

lemma other_body (s : Site k L) (hl : 1000 ≤ Real.log ((2^k:ℕ):ℝ)) (hr : (r.factorial:ℝ) ≤ Real.log ((2^k:ℕ):ℝ))
    (hc : b.Central (2^k) L) (i : Fin r) : Body (2^k) L (b.other L i) (b.A L i) := by
  refine ⟨?_, other_tame b L i hl hr⟩
  intro n m hn hm
  rw [other_apply] at hm
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hm))
  obtain ⟨hq, hprod⟩ := mem_filter.mp hq
  let e := Equiv.funSplitAt i ℕ
  let x := e.symm (n,q)
  have hex : e x = (n,q) := e.apply_symm_apply _
  have hx : x ∈ b.points L := by
    rw [split_mem b L i, show Equiv.funSplitAt i ℕ x = (n,q) from hex]
    exact mem_product.mpr ⟨(b.A_ne L i n).mp hn,hq⟩
  have hv : val x = m * n := by
    rw [split_prod i x, mul_comm m n, ← hprod]
    exact congrArg (fun v : ℕ × ({j : Fin r // j ≠ i} → ℕ) => v.1 * ∏ j, v.2 j) hex
  simpa only [hv, mul_assoc 400000] using central_product s hc hx

theorem body_bill (s : Site k L) (hl : 1000 ≤ Real.log ((2^k:ℕ):ℝ)) (hr : (r.factorial:ℝ) ≤ Real.log ((2^k:ℕ):ℝ))
    (hc : b.Central (2^k) L) (i : Fin r) :
    ∃ B : Weight, Body (2^k) L B (b.A L i) ∧
      ∀ w : Weight, b.bill (2^k) L w = action (2^k) L w (b.A L i * B) := by
  refine ⟨b.other L i, other_body s hl hr hc i, fun w => ?_⟩
  unfold bill action
  exact congrArg (Wang2.Pack.assess (2^k) w) (funext (err_eq_centered s hc i))

end EXBrick.Brick.Wide
end

end

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickShort.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickShort -/
section

/-!
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.ProductCount
(Goldbach-Proofs, Apache-2.0). The nonprincipal character estimate is applied down
to H ^ 0.02, so the logarithmic losses must fit under H ^ 0.01. A brick specifies
its endpoints directly and supplies the lower bound H ^ 0.00002.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick.Wide

open Dyadic2k.P3star
variable {H u q j a b : ℕ} {C : ℝ}

private lemma tiny_prime_bound [R6Large H] (hl : 1000 ≤ Real.log (Real.log H)) :
    (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff;positivity)).trans ?_
  rw [ablRoughCutoff,Real.rpow_def_of_pos r6_pos,Real.exp_le_exp]
  have hh : 0 < Real.log (Real.log H) := by linarith
  rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_natCast_nonneg _) ?_
  nlinarith

theorem short : ∀ᶠ k : ℕ in atTop, ∀ {r L : ℕ}, Site k L → ∀ b : Brick r,
    b.WideValid (2^k) → ∀ i : Fin r, BB.Pack.middle (2^k) (b.lo i) →
      Short (2^k) L (b.lo i) (b.A L i) chiPrime := by
  filter_upwards [logs.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large] with k hl ht hh r L _ b hb i hm
  have : R6Large (2^k) := hh
  have hn : 0 < b.lo i := by
    have hc := lt_of_lt_of_le (by positivity) (hb.ge i)
    exact_mod_cast hc
  have he := r6_log_eq (H := 2^k) hn
  obtain ⟨h₁,h₂,_⟩ := middle_range ((r6_mono hm.1).trans_eq he) (he.symm.le.trans (r6_mono hm.2))
  refine ⟨h₁, h₂, hm, ⟨_, hb.twice i, b.A_interval L i⟩, ?_, b.A_tame L i hl⟩
  intro n h p hp hd
  obtain ⟨hi, hp', _⟩ := mem_filter.mp ((b.A_ne L i n).mp h)
  have heq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hp').mp hd
  have hc := (((Nat.cast_le (α:=ℝ)).mpr (Nat.mem_primesLE.mp hp).1).trans
    (tiny_prime_bound ht)).trans ((r6_mono (by norm_num : (1:ℝ)/1000000 ≤ 0.00002)).trans (hb.ge i))
  rw [heq] at hc
  exact (mem_Ioc.mp hi).1.not_ge (Nat.cast_le.mp hc)

end EXBrick.Brick.Wide
end

end

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickMid.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickMid -/
section

/-! A single medium factor suffices to estimate the bill of a central brick. -/

open Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
namespace EXBrick.Brick.Wide

theorem mid_bill (r J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →

      ∀ b : Brick r, b.WideValid (2^k) → b.Central (2^k) L →
      ∀ i : Fin r, BB.Pack.middle (2^k) (b.lo i) →
      ∀ w : Weight, Wang2.Pack.Unit L w →
      BB.Pack.Expansion k J (r6Log (2^k) (b.lo i)) w ((1+(k:ℝ))^J) →
      |b.bill (2^k) L w| ≤ Wang2.Pack.save (2^k) a := by
  filter_upwards [mid_action J a, short,
    cancelling_primes Compressed.zerosOnLine (BB.Blocks.fee J a), BB.Blocks.logs.eventually_ge_atTop 1000,
    BB.Blocks.logs.eventually_ge_atTop (r.factorial:ℝ)]
    with k hact hs hcan hlog hr' L hL b hv hc i hi w hunit hw
  obtain ⟨B,hbody,heq⟩ := body_bill hL hlog hr' hc i
  rw [heq w]
  exact hact L hL (b.lo i) (b.A L i) B chiPrime (hs hL b hv i hi) hcan hbody w hunit hw

end EXBrick.Brick.Wide

end
