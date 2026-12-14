import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinScales
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceSmooth

open Finset

namespace BilateralAnchor.Mellin

noncomputable def tests (Q : ℕ) (W : Finset ℕ) :
    Finset ((ℕ × ℕ × ℕ) × ℕ × (Σ q, DirichletCharacter ℂ q)) :=
  (((range 11 ×ˢ range 11 ×ˢ range 11).filter fun p =>
    p.1 + p.2.1 + p.2.2 ∈ Icc (1 : ℕ) 10)) ×ˢ W ×ˢ
    (Icc 1 Q).sigma (fun q => (univ : Finset (DirichletCharacter ℂ q)))

theorem mem_tests {Q a b c w q : ℕ} {W : Finset ℕ} {χ : DirichletCharacter ℂ q} :
    ((a,b,c), w, ⟨q,χ⟩) ∈ tests Q W ↔
      a + b + c ∈ Icc 1 10 ∧ w ∈ W ∧ 1 ≤ q ∧ q ≤ Q := by
  simp only [tests, mem_product, mem_filter, mem_Icc, mem_range, mem_sigma, mem_univ]
  by_cases hw : w ∈ W <;> simp [hw]
  omega

theorem tests_card (Q : ℕ) (W : Finset ℕ) :
    (tests Q W).card ≤ 1331 * (W.card * Q^2) := by
  have h : ((Icc 1 Q).sigma
      (fun q => (univ : Finset (DirichletCharacter ℂ q)))).card ≤ Q^2 := by
    rw [card_sigma]
    refine (sum_le_sum (g := fun _ => Q) ?_).trans_eq ?_
    · intro q hq
      obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
      let _ : NeZero q := ⟨by omega⟩
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le q).trans hq'
    · rw [sum_const, Nat.card_Icc, smul_eq_mul, sq]
      simp
  unfold tests
  rw [card_product, card_product]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ h)
  exact (card_filter_le _ _).trans (by simp only [card_product, card_range]; decide)

theorem tests_bound {N : ℕ} {B : ℕ} {W : Finset ℕ}
    (hl : 1 ≤ Real.log N) (hW : (W.card : ℝ) ≤ Real.log N ^ B) :
    ((tests ⌊Real.log N ^ B⌋₊ W).card : ℝ) ≤ 1331 * (Real.log N) ^ (3*B) := by
  have hp : 0 ≤ Real.log N := zero_le_one.trans hl
  have hb := Nat.floor_le (show 0 ≤ Real.log N ^ B by positivity)
  refine (Nat.cast_le.mpr (tests_card _ _)).trans ?_
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hW
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2) (sq_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 1331)) ?_
  rw [Nat.mul_comm 3 B, pow_mul]
  exact le_of_eq (by ring)

end BilateralAnchor.Mellin

open Finset Filter

namespace BilateralAnchor.Mellin

private theorem eventual_logs (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1000000 * (Real.log N)^m ≤ gridBase N := by
  have he := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (show (0 : ℝ) < 1/1000 by norm_num)).bound (by norm_num : (0 : ℝ) < 1000000⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1] with N hn hN
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' := Real.log_nonneg h
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h' m),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/1000))] at hn
  exact (le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp hn

private theorem floor_saving {N : ℕ} (hn : 1 ≤ (N : ℝ)) (hh : 1 ≤ H N) :
    gridBase N * (N : ℝ)^(150/1000 : ℝ) ≤ 4 * (H N : ℝ)^2 := by
  have h₁ : (1 : ℝ) ≤ H N := by exact_mod_cast hh
  have h₂ : (N : ℝ)^(1/10 : ℝ) < (H N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [gridBase, ← Real.rpow_add (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le hn (show (1/1000 : ℝ) + 150/1000 ≤ (1/10)*((2:ℕ):ℝ)
    by norm_num)).trans ?_
  rw [Real.rpow_mul_natCast (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) (show (N : ℝ)^(1/10 : ℝ) ≤ 2 * H N by linarith)
    2).trans_eq (by ring)

theorem test_saving (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N ∧ Real.log N ^ B ≤ (N : ℝ)^100 ∧
    ∀ W : Finset ℕ, (W.card : ℝ) ≤ Real.log N ^ B →
    ∀ s : ℝ, s * ((H N : ℝ) / (Real.log N)^A)^2 ≤
      160 * N * Real.log N * (tests ⌊Real.log N ^ B⌋₊ W).card * (N : ℝ)^(150/1000 : ℝ) →
      s ≤ (N : ℝ) / Real.log N ^ A := by
  filter_upwards [eventual_logs (1+3*B+3*A), eventual_logs B, eventually_height,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with N h hb hN hlog
  change 1 ≤ Real.log N at hlog
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < Real.log N := zero_lt_one.trans_le hlog
  have hH : 0 < (H N : ℝ) := Nat.cast_pos.mpr hN.2.2
  have hbig : gridBase N ≤ (N : ℝ)^100 := by
    rw [gridBase, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  refine ⟨hlog, (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 1000000)).trans
    (hb.trans hbig), ?_⟩
  intro W hW s hs
  have hx : 160 * Real.log N * (tests ⌊Real.log N ^ B⌋₊ W).card *
      (Real.log N ^ A)^3 ≤ gridBase N / 4 := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tests_bound hlog hW) (by positivity)) (by positivity)).trans ?_
    rw [← pow_mul, Nat.mul_comm A 3]
    rw [pow_add, pow_add, pow_one] at h
    linarith only [h, show 0 ≤ Real.log N * Real.log N ^ (3*B) * Real.log N ^ (3*A) by positivity]
  have hz := mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ (N : ℝ)^(150/1000 : ℝ))
  have hf := floor_saving hn hN.2.2
  have hh : 160 * Real.log N * (tests ⌊Real.log N ^ B⌋₊ W).card *
      (Real.log N ^ A)^3 * (N : ℝ)^(150/1000 : ℝ) ≤ (H N : ℝ)^2 := by
    linarith only [hz,hf]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H N : ℝ)^2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N))
  have he := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (Real.log N ^ A)^3)
  convert he using 1
  · field_simp
  · ring

end BilateralAnchor.Mellin

open Filter Finset

namespace BilateralAnchor.Mellin

open Cost

noncomputable def gridLo {a b c : ℕ} (N : ℕ) (i : Slots a b c) : ℝ :=
  (N : ℝ)^((sliceLo i : ℝ)/1000)

noncomputable def gridHi {a b c : ℕ} (N : ℕ) (i : Slots a b c) : ℝ :=
  (N : ℝ)^((sliceWide i : ℝ)/1000)

noncomputable def testDiff (N : ℕ) [NeZero N] (t : ℝ) (a b c w : ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ZMod (gridK N)) : ℂ :=
  slide (bundle (fun i : Slots a b c => primeGrid χ (gridK N) (gridδ N) t
    (gridLo N i) (gridHi N i))) (segment (gridK N) w 0) z -
  slide (bundle (fun i : Slots a b c => mainGrid χ (gridK N) (gridδ N) t
    (gridLo N i) (gridHi N i))) (segment (gridK N) w 0) z

def windowOK (N w : ℕ) : Prop :=
  w ≤ gridK N ∧ Real.exp (gridδ N * w) ≤ 2 ∧
    (w : ℝ) / gridK N ≤ gridBase N ^ (-899 : ℤ)

private theorem box_limits {N : ℕ} (hN : 1 ≤ (N : ℝ)) {a b c : ℕ} :
    (∀ i : Slots a b c, (N : ℝ)^(99/1000 : ℝ) ≤ gridLo N i) ∧
    (∀ i : Slots a b c, gridLo N i ≤ gridHi N i) ∧
    (∀ i : Slots a b c, gridHi N i ≤ (N : ℝ)^2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply Real.rpow_le_rpow_of_exponent_le hN
    rcases i with i | (i | i) <;> norm_num [sliceLo]
  · intro i
    apply Real.rpow_le_rpow_of_exponent_le hN
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sliceBands_wide a b c i).2.1)
      (by norm_num)
  · intro i
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hN
    rcases i with i | (i | i) <;> norm_num [sliceWide]

private theorem start_size {N : ℕ} [NeZero N] (hn : 2 ≤ (N : ℝ))
    {x : ℕ} (hx : x ≤ N) {z : ZMod (gridK N)} (hz : z ∈ startCells N x)
    (hp : 2 ≤ gridBase N) :
    Real.exp (gridδ N * z.val) ≤ gridBase N ^ (1001 : ℤ) := by
  rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_one_add₀ (by linarith : gridBase N ≠ 0),
    gridBase_pow]
  exact (startCells_exp hz).2.le.trans ((show (x : ℝ)+1 ≤ 2*N by
    linarith [show (x : ℝ) ≤ N by exact_mod_cast hx]).trans
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))

theorem grid_many (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (t : ℝ), |t| ≤ (N : ℝ)^2 →
      ∀ W : Finset ℕ, (W.card : ℝ) ≤ Real.log N ^ B → (∀ w ∈ W, windowOK N w) →
      ∃ S ⊆ Icc (N/5) (4*N/5), (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S → ∃ z ∈ startCells N x,
        ∀ w ∈ W, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
        ∀ (χ : DirichletCharacter ℂ q) (a b c : ℕ), a+b+c ∈ Icc 1 10 →
          ‖testDiff N t a b c w χ z‖ < (H N : ℝ) / Real.log N ^ A := by
  filter_upwards [eventually_ge_atTop 5, test_saving A B, grid_final,
    grid_growth 1 zero_lt_one] with N hn hsave h hgr
  obtain ⟨hN,_,hp,_⟩ := hgr
  have hN' := one_le_two.trans hN
  obtain ⟨hlog,hq,hsmall⟩ := hsave
  intro _ t ht W hW hw
  let X := Icc (N/5) (4*N/5)
  let Z := X.biUnion (startCells N)
  let J := tests ⌊Real.log N ^ B⌋₊ W
  let F (i : (ℕ × ℕ × ℕ) × ℕ × (Σ q, DirichletCharacter ℂ q)) :=
    testDiff N t i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2.2
  have hX (x : ℕ) (hx : x ∈ X) : 0 < x ∧ x ≤ N := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    omega
  have hm (i) (hi : i ∈ J) :
      (∑ z ∈ Z, ‖F i z‖ ^ 2) ≤ gridK N * ((N : ℝ) ^ (150/1000 : ℝ)) := by
    rcases i with ⟨⟨a,b,c⟩,w,⟨q,χ⟩⟩
    obtain ⟨h1,h2,h3,h4⟩ := mem_tests.mp hi
    let _ : NeZero q := ⟨by omega⟩
    have hq' := (Nat.le_floor_iff (by positivity : 0 ≤ Real.log N ^ B)).mp h4
    obtain ⟨hl,hlu,hy⟩ := box_limits (a := a) (b := b) (c := c) hN'
    obtain ⟨hw1,hw2,hw3⟩ := hw w h2
    refine h χ (gridLo N : Slots a b c → ℝ) (gridHi N) t w Z ?_ (hq'.trans hq) ht hl hlu hy hw1 hw2 hw3 ?_ ?_
    · rw [slice_slot_card]
      exact (mem_Icc.mp h1).2
    · intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      exact (startCells_nowrap hN (hX x hx).2 hw2 hz).le
    · intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      exact start_size hN (hX x hx).2 hz (by linarith only [hp])
  have hlog' := zero_lt_one.trans_le hlog
  obtain ⟨S,hS,hbound,hgood⟩ := start_good hN X hX J F ((H N : ℝ) / Real.log N ^ A)
    ((N : ℝ) ^ (150/1000 : ℝ)) (by positivity) hm
  refine ⟨S,hS,hsmall W hW _ hbound,?_⟩
  intro x hx hx'
  obtain ⟨z,hz,hz'⟩ := hgood x hx hx'
  refine ⟨z,hz,?_⟩
  intro w hw' q _ hq' χ a b c habc
  exact hz' ((a,b,c), w, ⟨q,χ⟩) (mem_tests.mpr
    ⟨habc, hw', NeZero.pos q, Nat.le_floor hq'⟩)

end BilateralAnchor.Mellin
