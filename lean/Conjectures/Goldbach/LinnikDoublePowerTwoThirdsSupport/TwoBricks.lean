import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels

/- TwoBricksDefs -/
section

/-! Ordered prime boxes with a positive logarithmic majorant.
Each interval includes both integer endpoints. -/

noncomputable section

namespace Lin2.Bricks

open Finset

def box {r : ℕ} (lo hi : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => (Icc (lo i) (hi i)).filter Nat.Prime

def wt {r : ℕ} (lo p : Fin r → ℕ) : ℝ :=
  ∏ i, Real.log (p i) / Real.log (lo i)

theorem mem_box {r : ℕ} {lo hi p : Fin r → ℕ} :
    p ∈ box lo hi ↔ ∀ i, lo i ≤ p i ∧ p i ≤ hi i ∧ (p i).Prime := by
  simp only [box, Fintype.mem_piFinset, mem_filter, mem_Icc, and_assoc]

theorem one_le_wt {r : ℕ} {lo hi p : Fin r → ℕ} (hl : ∀ i, 2 ≤ lo i)
    (hp : p ∈ box lo hi) : 1 ≤ wt lo p := by
  apply one_le_prod₀
  intro i _
  have h : 1 < (lo i : ℝ) := by exact_mod_cast show 1 < lo i from hl i
  exact (one_le_div (Real.log_pos h)).mpr (Real.log_le_log (by linarith)
    (Nat.cast_le.mpr ((mem_box.mp hp) i).1))

theorem wt_le {r : ℕ} {lo hi p : Fin r → ℕ} (hl : ∀ i, 2 ≤ lo i)
    (hp : p ∈ box lo hi) {u : ℝ}
    (hu : ∀ i, Real.log (hi i) ≤ u * Real.log (lo i)) :
    wt lo p ≤ u^r := by
  have hl' (i) : 1 < (lo i : ℝ) := by exact_mod_cast show 1 < lo i from hl i
  calc
    _ ≤ ∏ _ : Fin r, u := by
      refine prod_le_prod₀ (fun i _ => div_nonneg (Real.log_nonneg ?_)
        (Real.log_pos (hl' i)).le) (fun i _ => ?_)
      · exact_mod_cast ((mem_box.mp hp) i).2.2.one_le
      · apply (div_le_iff₀ (Real.log_pos (hl' i))).mpr
        have hh := (mem_box.mp hp) i
        exact (Real.log_le_log (by exact_mod_cast hh.2.2.pos)
          (Nat.cast_le.mpr hh.2.1)).trans (hu i)
    _ = _ := by simp

end Lin2.Bricks
end

end

/- TwoBricksGrid -/
section

/-! Geometric subdivision of a set of ordered prime tuples.
We enlarge only occupied cells and only to their coordinate extrema. -/

noncomputable section

open Finset Filter
open scoped Topology

namespace Lin2.Bricks

private def level (b : ℝ) (n : ℕ) : ℕ := ⌊Real.log n / Real.log b⌋₊

private def code {r : ℕ} (b : ℝ) (p : Fin r → ℕ) (i : Fin r) : ℕ :=
  level b (p i)

private theorem choose_base (r : ℕ) {u : ℝ} (hu : 1 < u) :
    ∃ b : ℝ, 1 < b ∧ b ^ r ≤ u ∧ b ^ r ≤ 2 := by
  have ht : Tendsto (fun b : ℝ => b ^ r) (𝓝[>] 1) (𝓝 (1 ^ r)) :=
    continuousWithinAt_id.pow r
  have ht' : ∀ᶠ b : ℝ in 𝓝[>] 1, b ^ r < min u 2 :=
    ht (Iio_mem_nhds (show (1 : ℝ) ^ r < min u 2 by rw [one_pow]; exact lt_min hu (by norm_num)))
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hbu⟩ := (hpos.and ht').exists
  exact ⟨b,hb,le_min_iff.mp hbu.le⟩

private theorem level_mono {b : ℝ} (hb : 1 < b) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    level b x ≤ level b y :=
  Nat.floor_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr hxy)) (Real.log_pos hb).le)

private theorem narrow {b : ℝ} (hb : 1 < b) {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (he : level b x = level b y) :
    (y : ℝ) ≤ b * x ∧ Real.log y ≤ b * Real.log x := by
  have hxl : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hyl : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hl : 1 ≤ Real.log x :=
    (show 1 ≤ Real.log 3 by linarith only [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) hxl)
  have hb' : 0 < Real.log b := Real.log_pos hb
  have h₁ : (level b x : ℝ) * Real.log b ≤ Real.log x :=
    (le_div_iff₀ hb').mp (Nat.floor_le (div_nonneg (by linarith) hb'.le))
  have h₂ : Real.log y < ((level b y : ℝ) + 1) * Real.log b :=
    (div_lt_iff₀ hb').mp (Nat.lt_floor_add_one _)
  rw [← he] at h₂
  have h : Real.log y ≤ Real.log b + Real.log x := by linarith
  have hb₀ : 0 < b := by linarith
  have hx₀ : (0 : ℝ) < x := by linarith
  constructor
  · rw [← Real.log_le_log_iff (by linarith) (mul_pos hb₀ hx₀), Real.log_mul hb₀.ne' hx₀.ne']
    exact h
  · nlinarith only [h, Real.log_le_sub_one_of_pos hb₀,
      mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl)]

private theorem code_count {r N : ℕ} {b : ℝ} (hb : 1 < b) (hN : 2 ≤ N)
    {S : Finset (Fin r → ℕ)}
    (hs : ∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, 3 ≤ p i) :
    ((S.image (code b)).card : ℝ) ≤ ((1 / Real.log b + 2) * Real.log N) ^ r := by
  let T : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ => range (level b N + 1))
  have hsub : S.image (code b) ⊆ T := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
    obtain ⟨hm,hp'⟩ := hs p hp
    exact level_mono hb (by have := hp' i; omega : 0 < p i)
      ((single_le_prod (f := p) (fun k _ => by have := hp' k; omega) (mem_univ i)).trans hm)
  have ht : T.card = (level b N + 1) ^ r := by
    simp [T, Fintype.card_piFinset]
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num)
    (by exact_mod_cast hN)
  have hn : 0 ≤ Real.log N := by linarith only [hlog, Real.log_two_gt_d9]
  have hd : (level b N : ℝ) ≤ Real.log N / Real.log b :=
    Nat.floor_le (div_nonneg hn (Real.log_pos hb).le)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [ht, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine pow_le_pow_left₀ (by positivity) ?_ r
  rw [add_mul, one_div, inv_mul_eq_div]
  linarith only [hlog, Real.log_two_gt_d9, hd]

private theorem envelope {r N : ℕ} {b u : ℝ} (hb : 1 < b) (hbu : b ^ r ≤ u)
    (hb₂ : b ^ r ≤ 2) {S U : Finset (Fin r → ℕ)}
    (hs : ∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ 3 ≤ p i)
    (hu : ∀ p : Fin r → ℕ, (∏ i, (p i : ℝ)) ≤ u*N →
      (∀ i, (p i).Prime ∧ ∃ x ∈ S, ∃ y ∈ S, x i ≤ p i ∧ p i ≤ y i) → p ∈ U)
    (j : Fin r → ℕ) (hj : j ∈ S.image (code b)) :
    ∃ lo hi : Fin r → ℕ, (∀ i, ∃ p ∈ S, lo i = p i) ∧ (∏ i, hi i) ≤ 2*N ∧
      S.filter (fun p => code b p = j) ⊆ box lo hi ∧
      box lo hi ⊆ U.filter (fun p => code b p = j) ∧
      (∀ p ∈ box lo hi, 1 ≤ wt lo p ∧ wt lo p ≤ u) := by
  let T := S.filter (fun p => code b p = j)
  obtain ⟨p,hp,hpj⟩ := mem_image.mp hj
  have hpT : p ∈ T := mem_filter.mpr ⟨hp,hpj⟩
  have ht : T.Nonempty := ⟨p,hpT⟩
  choose x hx hxmin using fun i : Fin r => T.exists_min_image (fun q => q i) ht
  choose y hy hymax using fun i : Fin r => T.exists_max_image (fun q => q i) ht
  let lo : Fin r → ℕ := fun i => x i i
  let hi : Fin r → ℕ := fun i => y i i
  have hxs (i : Fin r) : x i ∈ S := (mem_filter.mp (hx i)).1
  have hys (i : Fin r) : y i ∈ S := (mem_filter.mp (hy i)).1
  have hxl (i : Fin r) : 3 ≤ lo i := ((hs _ (hxs i)).2 i).2
  have hyl (i : Fin r) : 3 ≤ hi i := ((hs _ (hys i)).2 i).2
  have hcl (i : Fin r) : level b (lo i) = j i :=
    congrFun (mem_filter.mp (hx i)).2 i
  have hch (i : Fin r) : level b (hi i) = j i :=
    congrFun (mem_filter.mp (hy i)).2 i
  have hn (i : Fin r) := narrow hb (hxl i) (hyl i) ((hcl i).trans (hch i).symm)
  have hb₀ : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 1).trans hb.le
  have hprod : (∏ i, (hi i : ℝ)) ≤ b ^ r * N := by
    calc
      _ ≤ ∏ i, b * lo i := prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hn i).1
      _ = b ^ r * ∏ i, (lo i : ℝ) := by simp [prod_mul_distrib]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb₀ r)
        exact_mod_cast (prod_le_prod (f := lo) (g := p) (s := univ)
          (fun i _ => hxmin i p hpT)).trans (hs p hp).1
  refine ⟨lo,hi,(fun i => ⟨x i,hxs i,rfl⟩),?_,?_,?_,?_⟩
  · exact_mod_cast hprod.trans (mul_le_mul_of_nonneg_right hb₂ (Nat.cast_nonneg N))
  · intro q hq
    exact mem_box.mpr fun i =>
      ⟨hxmin i q hq,hymax i q hq,((hs _ (mem_filter.mp hq).1).2 i).1⟩
  · intro q hq
    have h := mem_box.mp hq
    refine mem_filter.mpr ⟨hu q ?_ (fun i =>
      ⟨(h i).2.2,x i,hxs i,y i,hys i,(h i).1,(h i).2.1⟩),?_⟩
    · refine le_trans ?_ (hprod.trans (mul_le_mul_of_nonneg_right hbu (Nat.cast_nonneg N)))
      exact prod_le_prod₀ (fun i _ => by positivity)
        fun i _ => Nat.cast_le.mpr (h i).2.1
    · funext i
      refine le_antisymm ?_ ?_
      · exact (level_mono hb (h i).2.2.pos (h i).2.1).trans_eq (hch i)
      · exact (hcl i).symm.trans_le (level_mono hb (by have := hxl i; omega) (h i).1)
  · intro q hq
    have h₂ (i) : 2 ≤ lo i := (by norm_num : 2 ≤ (3:ℕ)).trans (hxl i)
    exact ⟨one_le_wt h₂ hq, (wt_le h₂ hq (fun i => (hn i).2)).trans hbu⟩

private theorem local_count {r : ℕ} {u A E : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ A)
    {V W : Finset (Fin r → ℕ)} {lo hi : Fin r → ℕ}
    (G : (Fin r → ℕ) → Prop) [DecidablePred G]
    (hV : V ⊆ (box lo hi).filter G)
    (hW : box lo hi ⊆ W)
    (hwt : ∀ p ∈ box lo hi, 1 ≤ wt lo p ∧ wt lo p ≤ u)
    (h : (∑ p ∈ (box lo hi).filter G, wt lo p) ≤
      A * (∑ p ∈ box lo hi, wt lo p) + E) :
    (V.card : ℝ) ≤ A * u * W.card + E := by
  calc
    _ ≤ (((box lo hi).filter G).card : ℝ) := Nat.cast_le.mpr (card_le_card hV)
    _ = ∑ _ ∈ (box lo hi).filter G, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ (box lo hi).filter G, wt lo p :=
      sum_le_sum fun p hp => (hwt p (mem_filter.mp hp).1).1
    _ ≤ _ := h
    _ ≤ A * (∑ _ ∈ box lo hi, u) + E := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun p hp => (hwt p hp).2)) ha) E
    _ = A * u * (box lo hi).card + E := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hW)) (mul_nonneg ha hu)) E

/-- Uniform estimates for rectangles imply a counting estimate for an arbitrary
set of prime tuples. The larger set only needs to contain the coordinate hull
intersected with the expanded product range. -/
theorem grid_upper {r : ℕ} {u : ℝ} (hu : 1 < u) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {N : ℕ}, 2 ≤ N →
    ∀ (S U : Finset (Fin r → ℕ)),
      (∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ 3 ≤ p i) →
      (∀ p : Fin r → ℕ, (∏ i, (p i : ℝ)) ≤ u*N →
        (∀ i, (p i).Prime ∧ ∃ x ∈ S, ∃ y ∈ S, x i ≤ p i ∧ p i ≤ y i) → p ∈ U) →
      ∀ (G : (Fin r → ℕ) → Prop) [DecidablePred G] (A E : ℝ),
      0 ≤ A → 0 ≤ E →
      (∀ lo hi : Fin r → ℕ, (∀ i, ∃ p ∈ S, lo i = p i) → (∏ i, hi i) ≤ 2*N →
        (∑ p ∈ (box lo hi).filter G, wt lo p) ≤ A * (∑ p ∈ box lo hi, wt lo p) + E) →
      ((S.filter G).card : ℝ) ≤ A * u * U.card + (c * Real.log N)^r * E := by
  obtain ⟨b,hb,hbu,hb₂⟩ := choose_base r hu
  have hb' := Real.log_pos hb
  refine ⟨1 / Real.log b + 2, by linarith only [one_div_pos.mpr hb'], ?_⟩
  intro N hN S U hs hU G _ A E ha he h
  let J := S.image (code b)
  have hmaps : Set.MapsTo (code b) (S.filter G : Set (Fin r → ℕ)) J :=
    fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1
  have hu' : 0 ≤ u := le_trans zero_le_one hu.le
  have hJ : (J.card : ℝ) ≤ ((1 / Real.log b + 2) * Real.log N) ^ r :=
    code_count hb hN fun p hp => ⟨(hs p hp).1, fun i => ((hs p hp).2 i).2⟩
  calc
    _ = ∑ j ∈ J, (((S.filter G).filter (fun p => code b p = j)).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    _ ≤ ∑ j ∈ J, (A * u * (U.filter (fun p => code b p = j)).card + E) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨lo,hi,hlo,hhi,hsub,hout,hwt⟩ := envelope hb hbu hb₂ hs hU j hj
      refine local_count hu' ha G ?_ hout hwt (h lo hi hlo hhi)
      intro p hp
      obtain ⟨hp,hpj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hsub (mem_filter.mpr ⟨(mem_filter.mp hp).1,hpj⟩),
        (mem_filter.mp hp).2⟩
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
        sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_filter_le _ _)) (mul_nonneg ha hu'))
        (mul_le_mul_of_nonneg_right hJ he)

end Lin2.Bricks
end

end

/- TwoBricksChar -/
section

/-!
Character bounds for logarithmically weighted prime boxes. The input is
the twisted sum of the Mangoldt function over an initial interval from the Goldbach-Proofs contributors'
BlueLinnikSubpowerTripleVariance.ArcSteps (adapted there from kronos-00).
The unconditional specialization follows their DyadicModels, LongGridStep.
-/

noncomputable section
namespace Lin2.Bricks

open Finset ArithmeticFunction GoldbachProgression LinnikK3Outside.SteppedVariance

private theorem char_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ {N q X : ℕ} [NeZero q], q ≤ N → 2 ≤ X → X ≤ N →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖twistedVonMangoldt χ X‖ ≤
          C * Real.sqrt X * Real.log (2 * (N:ℝ)^2)^2 := by
  obtain ⟨C, hC, h⟩ := twistedPrefix (New.zeros_on_line New.grh)
  refine ⟨C, hC, ?_⟩
  intro N q X _ hq hx hxN χ hχ
  have h1 := h q χ X hx
  rw [principalMainTerm, ite_eq_right hχ, sub_zero] at h1
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hx1 : 2 ≤ (X:ℝ) := by exact_mod_cast hx
  have hqN : (q:ℝ) ≤ N := by exact_mod_cast hq
  have hxN' : (X:ℝ) ≤ N := by exact_mod_cast hxN
  have hl : 1 ≤ 2 * (q:ℝ) * X := by nlinarith
  have hm : 2 * (q:ℝ) * X ≤ 2 * (N:ℝ)^2 := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hqN hxN' (by positivity) (by positivity))
      (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hl)
    (Real.log_le_log (by linarith) hm) 2) (by positivity))

private theorem power_gap {q a b : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ha : 0 < a) (hb : 1 ≤ b) :
    ‖∑ k ∈ (Icc a b).filter (fun k => ¬ k.Prime),
      χ (k : ZMod q) * (vonMangoldt k : ℂ)‖ ≤
        2 * Real.sqrt b * Real.log b := by
  calc
    _ ≤ ∑ k ∈ (Icc a b).filter (fun k => ¬ k.Prime), vonMangoldt k := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
    _ ≤ Chebyshev.psi b - Chebyshev.theta b := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_)
        (fun _ _ _ => vonMangoldt_nonneg)
      intro k hk
      exact mem_Ioc.mpr ⟨lt_of_lt_of_le ha (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hb)

private theorem weighted_interval :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N q a b : ℕ} [NeZero q], q ≤ N → 3 ≤ a → a ≤ b → b ≤ N →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ p ∈ (Icc a b).filter Nat.Prime,
            ((Real.log p / Real.log a : ℝ) : ℂ) * χ (p : ZMod q)‖ ≤
          Real.sqrt b * (C * Real.log (2 * (N:ℝ)^2)^2) := by
  obtain ⟨C,hC,h⟩ := char_prefix
  refine ⟨4*C+4, by linarith, ?_⟩
  intro N q a b _ hq ha hab hb χ hχ
  let D := Real.log (2 * (N:ℝ)^2)
  let f (k : ℕ) := χ (k : ZMod q) * (vonMangoldt k : ℂ)
  have hs : ∑ k ∈ Icc a b, f k =
      twistedVonMangoldt χ b - twistedVonMangoldt χ (a-1) := by
    have he : Icc a b = Ico a (b+1) := by
      ext i
      simp only [mem_Icc, mem_Ico, Nat.lt_succ_iff]
    rw [he, sum_Ico_eq_sub _ (by omega), twistedVonMangoldt, twistedVonMangoldt,
      Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hs' : ‖∑ k ∈ Icc a b, f k‖ ≤ 2*C*Real.sqrt b*D^2 := by
    rw [hs]
    have hi := h hq (show 2 ≤ b by omega) hb χ hχ
    have hj := h hq (show 2 ≤ a-1 by omega) (by omega) χ hχ
    have hm : Real.sqrt ((a-1:ℕ) : ℝ) ≤ Real.sqrt b :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show a-1 ≤ b by omega))
    refine (norm_sub_le _ _).trans ((add_le_add hi
      (hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le)
        (sq_nonneg _)))).trans_eq ?_)
    dsimp [D]
    ring
  have ha2 : 2 ≤ (a:ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ N := by exact_mod_cast hb
  have hla : 1/2 ≤ Real.log a :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) ha2)
  have hD : 1 ≤ D := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2*2)
      (by nlinarith : (2:ℝ)*2 ≤ 2*(N:ℝ)^2)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hh
    dsimp [D]
    linarith [Real.log_two_gt_d9]
  have hbm : Real.log b ≤ D^2 :=
    (Real.log_le_log (by linarith : (0:ℝ) < b)
      (by nlinarith : (b:ℝ) ≤ 2*(N:ℝ)^2)).trans (by nlinarith)
  have hp : ‖∑ k ∈ (Icc a b).filter Nat.Prime, f k‖ ≤
      (2*C+2)*Real.sqrt b*D^2 := by
    have he := sum_filter_add_sum_filter_not (Icc a b) Nat.Prime f
    rw [eq_sub_of_add_eq he]
    have hn := power_gap (a := a) (b := b) χ (by omega) (by omega)
    refine (norm_sub_le _ _).trans ((add_le_add hs'
      (hn.trans (mul_le_mul_of_nonneg_left hbm (by positivity)))).trans_eq ?_)
    ring
  have he : ∑ p ∈ (Icc a b).filter Nat.Prime,
        ((Real.log p / Real.log a : ℝ) : ℂ) * χ (p : ZMod q) =
      (∑ p ∈ (Icc a b).filter Nat.Prime, f p) / (Real.log a : ℂ) := by
    rw [sum_div]
    refine sum_congr rfl ?_
    intro p hp'
    dsimp only [f]
    rw [vonMangoldt_apply_prime (mem_filter.mp hp').2, Complex.ofReal_div]
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log a),
    div_le_iff₀ (by linarith : 0 < Real.log a)]
  refine hp.trans ?_
  change _ ≤ Real.sqrt b * ((4*C+4)*D^2) * Real.log a
  exact (show (2*C+2)*Real.sqrt b*D^2 = Real.sqrt b * ((4*C+4)*D^2) * (1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left hla (by positivity))

theorem character :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N q r : ℕ} [NeZero q], 2 ≤ N → q ≤ N →
      ∀ (lo hi : Fin r → ℕ), (∀ i, 3 ≤ lo i) → (∏ i, hi i) ≤ N →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ p ∈ box lo hi, (wt lo p : ℂ) * χ ((∏ i, p i : ℕ) : ZMod q)‖ ≤
          Real.sqrt N * (C * Real.log (2 * (N:ℝ)^2)^2)^r := by
  obtain ⟨C,hC,h⟩ := weighted_interval
  refine ⟨C,hC,?_⟩
  intro N q r _ _ hq lo hi hl hN χ hχ
  by_cases hh : ∀ i, lo i ≤ hi i
  · have hp (i : Fin r) : 1 ≤ hi i := (show 1 ≤ lo i from (hl i).trans' (by decide)).trans (hh i)
    have hu (i : Fin r) : hi i ≤ N :=
      (single_le_prod (f := hi) (s := univ) (fun j _ => hp j) (mem_univ i)).trans hN
    let S (i : Fin r) := (Icc (lo i) (hi i)).filter Nat.Prime
    let w (i : Fin r) (p : ℕ) : ℂ :=
      ((Real.log p / Real.log (lo i) : ℝ) : ℂ) * χ (p : ZMod q)
    let A := C * Real.log (2 * (N:ℝ)^2)^2
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hA : 0 ≤ A := by unfold A; positivity
    have he : ∑ p ∈ box lo hi, (wt lo p : ℂ) * χ ((∏ i, p i : ℕ) : ZMod q) =
        ∏ i, ∑ p ∈ S i, w i p := by
      rw [prod_univ_sum S w]
      refine sum_congr rfl ?_
      intro p _
      dsimp only [wt, w]
      rw [Complex.ofReal_prod, Nat.cast_prod, map_prod, prod_mul_distrib]
    rw [he, norm_prod]
    calc
      _ ≤ ∏ i, Real.sqrt (hi i) * A :=
        prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => h hq (hl i) (hh i) (hu i) χ hχ
      _ = Real.sqrt ((∏ i, hi i : ℕ) : ℝ) * A^r := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod,
          Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (Nat.cast_le.mpr hN)) (pow_nonneg hA _)
  · have hempty : box lo hi = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hmem => hh (fun i => ?_)
      exact ((mem_box.mp hmem) i).1.trans ((mem_box.mp hmem) i).2.1
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    rw [hempty, sum_empty, norm_zero]
    positivity

end Lin2.Bricks
end

end

/- TwoBricks -/
section

/-! Extracting a single reduced residue class of the product by orthogonality. -/

noncomputable section
namespace Lin2.Bricks

open Finset

private theorem orthogonal {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (f : ι → ZMod q) (hu : ∀ x ∈ s, IsUnit (f x))
    (c : ZMod q) (hc : IsUnit c) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ x ∈ s, (w x : ℂ) * χ (f x)‖ ≤ E) :
    |(∑ x ∈ s.filter (fun x => f x = c), w x)
      - (∑ x ∈ s, w x) / (q.totient : ℝ)| ≤ E := by
  classical
  let Z (χ : DirichletCharacter ℂ q) := χ c⁻¹ * ∑ x ∈ s, (w x : ℂ) * χ (f x)
  let S : Finset (DirichletCharacter ℂ q) := univ.erase 1
  have hq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have htotal : ∑ χ, Z χ = (q.totient:ℂ) *
      ∑ x ∈ s.filter (fun x => f x = c), (w x : ℂ) := by
    unfold Z
    simp_rw [mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [mul_left_comm _ (w x : ℂ), ← mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc (f x)]
    by_cases hx : f x = c
    · simp [hx, mul_comm]
    · simp [hx, Ne.symm hx]
  have hone : Z 1 = ∑ x ∈ s, (w x : ℂ) := by
    unfold Z
    have hci : IsUnit c⁻¹ :=
      ⟨⟨c⁻¹,c,ZMod.inv_mul_of_unit c hc, (mul_comm _ _).trans (ZMod.inv_mul_of_unit c hc)⟩,rfl⟩
    rw [MulChar.one_apply hci, one_mul]
    exact sum_congr rfl fun x hx => by rw [MulChar.one_apply (hu x hx), mul_one]
  have he : ∑ χ ∈ S, Z χ =
      (q.totient:ℂ) * ∑ x ∈ s.filter (fun x => f x = c), (w x : ℂ)
      - ∑ x ∈ s, (w x : ℂ) := by
    rw [show S = univ.erase 1 from rfl, sum_erase_eq_sub (mem_univ _), htotal, hone]
  have hcard : S.card ≤ q.totient := by
    apply card_erase_le.trans
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hnorm : ‖∑ χ ∈ S, Z χ‖ ≤ (q.totient:ℝ)*E := by
    calc
      _ ≤ ∑ _χ ∈ S, E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ h => ?_)
        unfold Z
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (DirichletCharacter.norm_le_one χ _)).trans (hχ χ (mem_erase.mp h).1)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hE
  rw [he, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hnorm
  apply le_of_mul_le_mul_left _ hq
  rwa [← abs_of_pos hq, ← abs_mul, mul_sub, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']

theorem progression :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N q r : ℕ} [NeZero q], 2 ≤ N → q ≤ N →
      ∀ (lo hi : Fin r → ℕ), (∀ i, 3 ≤ lo i) → (∏ i, hi i) ≤ N →
      (∀ p ∈ box lo hi, (∏ i, p i : ℕ).Coprime q) →
      ∀ c : ZMod q, IsUnit c →
        |(∑ p ∈ (box lo hi).filter (fun p => ((∏ i, p i : ℕ) : ZMod q) = c), wt lo p)
          - (∑ p ∈ box lo hi, wt lo p) / (q.totient : ℝ)| ≤
          Real.sqrt N * (C * Real.log (2 * (N:ℝ)^2)^2)^r := by
  obtain ⟨C,hC,h⟩ := character
  refine ⟨C,hC,?_⟩
  intro N q r _ hN hq lo hi hl hprod hu c hc
  have hC' := zero_lt_one.trans_le hC
  exact orthogonal (box lo hi) (wt lo) (fun p => ((∏ i, p i : ℕ) : ZMod q))
    (fun p hp => (ZMod.isUnit_iff_coprime _ _).mpr (hu p hp))
    c hc (by positivity) (h hN hq lo hi hl hprod)

end Lin2.Bricks
end

end
