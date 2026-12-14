import Mathlib
import Conjectures.Goldbach.DynShiftFactorMean

open Finset Filter Topology GoldbachSquareMean

namespace GapVariance
noncomputable section

def p := Nat.nth Nat.Prime
def gap (i : ℕ) := p (i+1) - p i

lemma monoP : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma primeP (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

lemma gap_pos (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (monoP (Nat.lt_succ_self i))

lemma gap_add (i : ℕ) : p i + gap i = p (i+1) :=
  Nat.add_sub_of_le (monoP (Nat.lt_succ_self i)).le

lemma gap_even (i : ℕ) (hi : 0 < i) : Even (gap i) := by
  have h : ∀ j > 0, ¬ Even (p j) := by
    intro j hj
    have hl : 2 < p j := by
      simpa [p, Nat.nth_prime_zero_eq_two] using monoP hj
    exact Nat.not_even_iff_odd.mpr ((primeP j).odd_of_ne_two hl.ne')
  rw [gap,Nat.even_sub (monoP (Nat.lt_succ_self i)).le]
  simp [h i hi,h (i+1) (by omega)]

lemma pnt (κ : ℝ) (hk : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ)+1) * Real.log N ≤ (1+κ) * p N := by
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by simp)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp monoP.tendsto_atTop)
  simp only [Nat.totient_one,Nat.cast_one,inv_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (1:ℝ) < 1+κ by linarith)),
    eventually_ge_atTop (1:ℕ)] with N h hn
  have hcount : ((Ioc 0 (p N)).filter (fun q => q.Prime ∧ q ≡ 0 [MOD 1])).card = N+1 := by
    have he : (Ioc 0 (p N)).filter (fun q => q.Prime ∧ q ≡ 0 [MOD 1]) =
        (range (p N + 1)).filter Nat.Prime := by
      ext q
      simp only [mem_filter, mem_Ioc, Nat.modEq_one, and_true, mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
    rw [he, ← Nat.count_eq_card_filter_range, Nat.count_succ, ite_eq_left (primeP _)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq N)
  have hpos : 0 < (p N:ℝ) := by exact_mod_cast (primeP N).pos
  simp only [Function.comp_apply,Nat.floor_natCast,hcount,Nat.cast_add,Nat.cast_one] at h
  have hle : N ≤ p N := monoP.id_le N
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hn : 0 < (N:ℝ)) (by exact_mod_cast hle)) (by positivity)).trans
    ((div_lt_iff₀ hpos).mp h).le

lemma narrow_sum (T : Finset ℕ) (L k : ℝ) (hl : 4 ≤ L) (hk : 1 ≤ k)
    (hz : 1000*k^2 ≤ L)
    (hb : ∀ d ∈ T, 0 < d ∧ |(d:ℝ)-L| < L/(1000*k^2)) :
    (∑ d ∈ T, Sf d) ≤ L / (4*k) := by
  have hk' : 0 < k := by linarith
  have hl' : 0 < L := by linarith
  let w := L / (1000*k^2)
  have hw : 1 ≤ w := (one_le_div (by positivity)).mpr hz
  have hwL : w ≤ L/2 := by
    apply div_le_div_of_nonneg_left hl'.le (by norm_num)
    nlinarith
  have hcard : (T.card:ℝ) ≤ 3*w := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]; linarith
    have hsub : T ⊆ Icc (T.min' h) (T.max' h) := fun d hd =>
      mem_Icc.mpr ⟨T.min'_le _ hd,T.le_max' _ hd⟩
    have h1 := (abs_lt.mp (hb _ (T.min'_mem h)).2).1
    have h2 := (abs_lt.mp (hb _ (T.max'_mem h)).2).2
    have hc : (T.card:ℝ) ≤ ((Icc (T.min' h) (T.max' h)).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    rw [Nat.card_Icc,Nat.cast_sub (by have := T.min'_le _ (T.max'_mem h);omega),
        Nat.cast_add,Nat.cast_one] at hc
    unfold w at *
    linarith
  have hsub : T ⊆ Icc 1 ⌊2*L⌋₊ := by
    intro d hd
    obtain ⟨hdp,hdw⟩ := hb d hd
    refine mem_Icc.mpr ⟨hdp,Nat.le_floor ?_⟩
    unfold w at *
    linarith [(abs_lt.mp hdw).2]
  have hs : ∑ d ∈ T, Sf d ^ 2 ≤ 8*L := calc
    _ ≤ ∑ d ∈ Icc 1 ⌊2*L⌋₊, Sf d ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := (Sf_sq_sum _).trans (by linarith [Nat.floor_le (by positivity : 0 ≤ 2*L)])
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) Sf
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have h2 : (∑ d ∈ T, Sf d)^2 ≤ (L/(4*k))^2 := calc
    _ ≤ 3*w * (8*L) := hcs.trans (mul_le_mul hcard hs (by positivity) (by linarith))
    _ ≤ _ := by unfold w; field_simp; nlinarith [sq_nonneg L]
  nlinarith [show 0 < L/(4*k) by positivity]

lemma sparse_near (N : ℕ) (L K : ℝ) (hK : 0 < K) (hl : 4 ≤ L)
    (hz : 1000*(K+1)^2 ≤ L) (hlp : L ≤ Real.log (p N))
    (hpair : ∀ d : ℕ, 0 < d → Even d → d ≤ p N →
      (((Icc 0 (0+p N)).filter (fun m => m.Prime ∧ (m + d).Prime)).card : ℝ) ≤
      K * (p N:ℝ) * Sf d / (Real.log (p N))^2) :
    let B := (range N).filter (fun i => |(gap i:ℝ) - L| < L / (1000*(K+1)^2))
    (B.card : ℝ) * L ≤ p N / 4 := by
  intro B
  let T := B.image gap
  have hl' : 0 < L := by linarith
  have hw : L / (1000*(K+1)^2) ≤ L / 2 :=
    div_le_div_of_nonneg_left hl'.le (by norm_num) (by nlinarith)
  have witness (d : ℕ) (hd : d ∈ T) : ∃ i ∈ B, gap i = d := mem_image.mp hd
  have he : ∀ d ∈ T, 0 < d ∧ Even d ∧ d ≤ p N ∧ |(d:ℝ) - L| < L / (1000*(K+1)^2) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := witness _ hd
    obtain ⟨hN, hw'⟩ := mem_filter.mp hi
    have hip : 0 < i := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      norm_num [gap,p,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three] at hw'
      linarith [(abs_lt.mp hw').1]
    have hle : p (i+1) ≤ p N := monoP.monotone (mem_range.mp hN)
    exact ⟨gap_pos i,gap_even i hip,(Nat.sub_le _ _).trans hle,hw'⟩
  have inner (d : ℕ) (hd : d ∈ T) :
      (∑ _ ∈ B.filter (fun i => gap i = d), (1:ℝ)) ≤
        K * p N / Real.log (p N)^2 * Sf d := by
    obtain ⟨hp,he',hle,_⟩ := he d hd
    have hi : (B.filter (fun i => gap i = d)).card ≤
        ((Icc 0 (0+p N)).filter (fun m => m.Prime ∧ (m + d).Prime)).card := by
      apply card_le_card_of_injOn p _ monoP.injective.injOn
      intro i h
      obtain ⟨hi,hi'⟩ := mem_filter.mp h
      have hN := mem_range.mp (mem_filter.mp hi).1
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, by rw [zero_add];exact monoP.monotone hN.le⟩,
        primeP _,?_⟩
      rw [← hi',gap_add]
      exact primeP _
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [div_mul_eq_mul_div]
    exact (Nat.cast_le.mpr hi).trans (hpair d hp he' hle)
  have hs := narrow_sum T L (K+1) hl (by linarith) hz
    (fun d hd => ⟨(he d hd).1,(he d hd).2.2.2⟩)
  have hb := sum_le_sum inner
  rw [sum_fiberwise_of_maps_to (g:=gap) (s:=B) (t:=T)
    (fun i hi => mem_image_of_mem _ hi) (fun _ => (1:ℝ)), ← mul_sum] at hb
  simp only [sum_const, nsmul_eq_mul,mul_one] at hb
  have hlp' : 0 < Real.log (p N) := hl'.trans_le hlp
  calc
    _ ≤ ((K+1) * p N / L^2 * (L/(4*(K+1)))) * L := by
      apply mul_le_mul_of_nonneg_right _ hl'.le
      refine hb.trans (mul_le_mul ?_ hs (sum_nonneg (fun i _ => Sf_nonneg i)) (by positivity))
      gcongr
      linarith
    _ = _ := by field_simp

lemma variance (N : ℕ) (L : ℝ) :
    (∑ i ∈ range N, (gap i : ℝ)^2) =
      (∑ i ∈ range N, ((gap i:ℝ)-L)^2) + 2*L*((p N:ℝ)-2) - N*L^2 := by
  have htel : ∑ i ∈ range N, (gap i:ℝ) = (p N:ℝ) - 2 := by
    simp only [gap,Nat.cast_sub (monoP (Nat.lt_succ_self _)).le]
    rw [sum_range_sub (fun i => (p i:ℝ))]
    simp [p,Nat.nth_prime_zero_eq_two]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,← sum_mul,← mul_sum,htel]
  ring

lemma combine (N : ℕ) (L w : ℝ) (hn : 1 ≤ N) (hl : 4 ≤ L)
    (hw : 0 < w) (hw1 : w ≤ 1)
    (hp : ((N:ℝ)+1)*L ≤ (1+w^2/8) * p N)
    (hb : (((range N).filter (fun i => |(gap i:ℝ) - L| < w*L)).card : ℝ) * L ≤ p N / 4) :
    (1+w^2/4) * (N:ℝ) * L^2 ≤ ∑ i ∈ range N, (gap i:ℝ)^2 := by
  rw [variance N L]
  let V := ∑ i ∈ range N, ((gap i:ℝ)-L)^2
  have hl' : 0 < L := by linarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hnl : 4 ≤ N*L := by nlinarith
  have hw' : w^2 ≤ 1 := by nlinarith
  by_cases h : 2*(N:ℝ)*L ≤ p N
  · have hv : 0 ≤ V := sum_nonneg (fun _ _ => sq_nonneg _)
    have h2 : 3/2 * (N:ℝ)*L ≤ (p N:ℝ) - 2 := by linarith
    unfold V at hv
    linarith [mul_le_mul_of_nonneg_left h2 hl'.le,
      mul_le_mul_of_nonneg_right hw' (show 0 ≤ (N:ℝ) * L^2 by positivity),
      show 0 ≤ (N:ℝ)*L^2 by positivity]
  let A := (range N).filter (fun i => ¬ |(gap i:ℝ) - L| < w*L)
  have ha : (N:ℝ)/2 ≤ A.card := by
    have hcard := card_filter_add_card_filter_not (s:=range N)
      (fun i => |(gap i:ℝ) - L| < w*L)
    rw [card_range] at hcard
    have hc := congrArg (fun n : ℕ => (n:ℝ)) hcard
    rw [Nat.cast_add] at hc
    apply le_of_mul_le_mul_right _ hl'
    unfold A
    linarith [congrArg (fun x : ℝ => x*L) hc]
  have hv : (N:ℝ)/2 * (w*L)^2 ≤ V := calc
    _ ≤ (A.card:ℝ) * (w*L)^2 := by gcongr
    _ = ∑ _ ∈ A, (w*L)^2 := by simp
    _ ≤ ∑ i ∈ A, ((gap i:ℝ)-L)^2 := by
      refine sum_le_sum (fun i hi => ?_)
      rw [← sq_abs ((gap i:ℝ)-L)]
      exact pow_le_pow_left₀ (by positivity) (le_of_not_gt (mem_filter.mp hi).2) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have h2 : (1-w^2/8)*(N:ℝ)*L ≤ (p N:ℝ) - 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+w^2/8 by positivity)
    linarith [show 0 ≤ w^4 * (N:ℝ) * L by positivity]
  unfold V at hv
  linarith [mul_le_mul_of_nonneg_left h2 hl'.le]

end
end GapVariance

open GapVariance
theorem Conjectures.Erdos.PrimeGapSecondMomentStrictSurplus : (by
  classical
  exact
    let gap := fun i : ℕ => Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1+δ)*(N:ℝ)*Real.log N^2 ≤ ∑ i ∈ Finset.range N, (gap i : ℝ)^2) := by
  classical
  intro g
  obtain ⟨K,hK,Z₀,hu⟩ := shifted_pair_upper
  let w := 1 / (1000*(K+1)^2)
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := (div_le_one (by positivity : 0 < 1000*(K+1)^2)).mpr (by nlinarith)
  refine ⟨w^2/4,by positivity,?_⟩
  apply eventually_atTop.mp
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Z₀,
    ht.eventually (eventually_ge_atTop 4), ht.eventually (eventually_ge_atTop (1000*(K+1)^2)),
    pnt (w^2/8) (by positivity)] with N hn hz hl hk hp
  have hle : N ≤ p N := monoP.id_le N
  refine combine N (Real.log N) w hn hl hw hw1 hp ?_
  rw [show w * Real.log N = Real.log N / (1000*(K+1)^2) by unfold w; ring]
  exact sparse_near N (Real.log N) K hK hl hk
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hle)) (hu (p N) (hz.trans hle) 0)
