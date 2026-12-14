import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FiveAtoms
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FlatLength
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SingleAtom
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.HardBox
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.SharpLayer
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Spectrum

/-! A short group in the same hard box. No cutoff is inserted into a
Dirichlet polynomial by changing the observation angles. -/

namespace Worst23.HardBox
open WnqmGoldbach19 WnqmGoldbach19.Boxes WnqmGoldbach19.Multiplier Finset AddCircle Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- The five-group case would have all ten pair products larger
than N^(2/5). Multiplying them forces total length greater than N. -/
theorem choose_group {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {M X : ℝ} (hw : ∀ i, 1 ≤ w i) (hm : 1 ≤ M) (hx : M ≤ X)
    (hp : ∏ i, w i = M) (ha : ∀ i, w i ≤ X^(2/5:ℝ)) :
    ∃ A : Finset ι, M ≤ (∏ i ∈ A, w i)^4 ∧ (∏ i ∈ A, w i) ≤ X^(2/5:ℝ) := by
  have hx1 := hm.trans hx
  have hx0 : 0 < X := zero_lt_one.trans_le hx1
  rcases hm.eq_or_lt with he|h
  · exact ⟨∅, by simp [← he], by simpa using Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 2/5)⟩
  by_contra! hn
  let T := X^(2/15:ℝ)
  have ht : 1 ≤ T := Real.one_le_rpow hx1 (by norm_num)
  have ht3 : T^3 = X^(2/5:ℝ) := by
    unfold T
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have ht8 : M ≤ T^8 := by
    unfold T
    rw [← Real.rpow_mul_natCast hx0.le]
    apply hx.trans
    exact Real.self_le_rpow_of_one_le hx1 (by norm_num)
  have hgap (A : Finset ι) (hh : (∏ i ∈ A, w i) ≤ T^3) : (∏ i ∈ A, w i)^4 < M := by
    by_contra! hl
    exact (hn _ hl).not_ge (hh.trans_eq ht3)
  let S := univ.filter fun i => T < w i
  obtain ⟨hc,_,hpair⟩ := Collision.five_atoms w hw h ht hp ht8 (fun i => (ha i).trans_eq ht3.symm) hgap
  change S.card = 5 at hc
  have hu : (∏ i ∈ S, w i) ≤ X := by
    apply le_trans _ hx
    rw [← hp]
    exact prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
      (fun i _ => zero_le_one.trans (hw i)) (fun i _ _ => hw i)
  have hpos (i : ι) : 0 < w i := zero_lt_one.trans_le (hw i)
  let W := ∏ i ∈ S, w i
  have he (i) (hi : i ∈ S) : (T^3)^4 < (w i)^3 * W := by
    have hk : (S.erase i).card = 4 := by rw [card_erase_of_mem hi,hc]
    have he' := prod_lt_prod_of_nonempty₀ (s:=S.erase i)
      (f:=fun _ => T^3) (g:=fun j => w i * w j)
      (fun _ _ => pow_pos (zero_lt_one.trans_le ht) 3)
      (fun j hj => hpair i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      (card_pos.mp (by omega))
    rw [prod_const,prod_mul_distrib,prod_const,hk] at he'
    exact he'.trans_eq (by unfold W; rw [← mul_prod_erase _ w hi]; ring)
  have hw0 : 0 < W := prod_pos fun i _ => hpos i
  have hh : (∏ _i ∈ S, (T^3)^4) < ∏ i ∈ S, ((w i)^3 * W) :=
    prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos (pow_pos (zero_lt_one.trans_le ht) 3) 4)
      he (card_pos.mp (by omega))
  rw [prod_const,prod_mul_distrib,prod_const,prod_pow,hc,ht3,← pow_mul,
    ← Real.rpow_mul_natCast hx0.le,show (2/5:ℝ)*↑(4*5:ℕ) = 8 by norm_num,
    Real.rpow_ofNat] at hh
  exact hh.not_ge (by change W^3 * W^5 ≤ _; rw [← pow_add]; exact pow_le_pow_left₀ hw0.le hu 8)

variable {N j M : ℕ} {Q : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {V D : ℝ} {s : Shape (4*N) j}

private theorem cap_layer (h : Target.Layer N Q θ V) {q : ℕ} (hq : q ∈ Q)
    (hM : 0 < M) (b : ℕ) (hW : M * 2^b ≤ 2^80 * N) :
    (∑ m ∈ Icc 1 M, cap (2^b) (m • θ q)) ≤
      (b+1:ℝ) * (10*M + 4*((2:ℝ)^80*N+N)/q) := by
  obtain ⟨hqp,_,hhi⟩ := h.band hq
  apply folded_cap (Icc 1 M) (fun m => m • θ q) b
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
    linarith only [show 0 ≤ (M:ℝ) by positivity,show 0 ≤ 4*((2:ℝ)^80*N+N)/q by positivity]
  intro i hi
  have hB : (M:ℝ)*2^i ≤ 2^80*(N:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)).trans hW
  have ht := count_hits (θ q) (M:=(M:ℝ)) (s:=1/(2:ℝ)^i) (Y:=N) (H:=q)
    (by positivity) (by positivity) (by positivity) (by positivity) (fun k hk => by
      have hb := Orbit.height (h.order hq) hhi ((mem_hits (by positivity) k).mp hk).1
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hb)
  simp only [hits,Nat.floor_natCast] at ht
  apply (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^i)).trans
  field_simp
  linarith

private theorem flat_inner (i : FlatIndex j) (hN : 0 < N) {b : ℕ} (hb : 2^b ≤ 4*N)
    (m : ℕ) (x : (AddCircle (1:ℝ))) :
    ‖∑ k ∈ Ico (2^b) (2*2^b), (band (atom (4*N) j (.inr i)) b k:ℂ) *
      ((cut N m k:ℂ) * fourier ((k*m:ℕ):ℤ) x)‖ ≤ logCost (4*N) * cap (2^b) (m • x) := by
  obtain ⟨ha,ha0,ha1⟩ := cut_bounds N m
  have hy : 0 < 4*N := by omega
  obtain ⟨hb',hb0,hb1⟩ := flat_values hy i
  have hw : 0 < (2:ℕ)^b := by positivity
  have hh := flat_abel hw (fun k => (fourier 1 (m • x))^k) _ _
    (logCost_pos hy).le (cap_nonneg (by positivity : 0 < (2:ℝ)^b) (m • x))
    ha hb' ha0 ha1 hb0 (fun k hk => hb1 k ((mem_Ico.mp hk).2.trans_le (Nat.mul_le_mul_left 2 hb)))
    (fun l u hl hr hu => by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using partial_sum hw hl hr hu (m • x))
  apply le_trans _ hh
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [band_value _ hk,fourier_apply,fourier_one,natCast_zsmul,mul_smul,toCircle_nsmul,Circle.coe_pow]
  exact (mul_assoc ..).symm


private theorem flat_row (h : Target.Layer N Q θ V) (hh : Selected N Q θ V j s)
    (i : FlatIndex j) (hN : 0 < N) {q : ℕ} (hq : q ∈ Q)
    (hD : 0 < D) (hc : ∀ n ≤ 4*N, |rest s (.inr i) n| ≤ D)
    (hM : 0 < M) (hm : M ≤ 4*N) (hW : M * width s (.inr i) ≤ 2^80*N)
    (hz : ∀ n ≤ 4*N, rest s (.inr i) n ≠ 0 → n ≤ M) :
    ‖∑ n ∈ range N, (piece (4*N) j s n:ℂ) * fourier (n:ℤ) (θ q)‖ ≤
      D * logCost (4*N) * (depth (4*N):ℝ) * (10*M + 8*(2^80+1)*Real.sqrt N) := by
  let b := level s (.inr i)
  let W := 2^b
  let f := band (atom (4*N) j (.inr i)) b
  let g := rest s (.inr i)
  let w (n : ℕ) := if n < N then fourier (n:ℤ) (θ q) else (0:ℂ)
  let u (m : ℕ) := (g m:ℂ) * ∑ k ∈ Ico W (2*W), (f k:ℂ) * w (k*m)
  have hupper := hh.upper
  have hpos : 0 < 4*N := by omega
  have hw : 0 < W := width_pos _ _
  have hw' (n : ℕ) (hn : 4*N ≤ n) : w n = 0 := ite_eq_right (by omega)
  have he : (∑ n ∈ range N, (piece (4*N) j s n:ℂ) * fourier (n:ℤ) (θ q)) =
      ∑ m ∈ Icc 1 M, u m := by
    trans ∑ n ∈ range (4*N), (piece (4*N) j s n:ℂ) * w n
    · rw [← sum_subset (range_mono (by omega : N ≤ 4*N))
        (f:=fun n => (piece (4*N) j s n:ℂ) * w n) (fun n _ hn => by
          rw [show w n = 0 from ite_eq_right (mt mem_range.mpr hn), mul_zero])]
      exact sum_congr rfl fun n hn => by rw [show w n = fourier (n:ℤ) (θ q) from ite_eq_left (mem_range.mp hn)]
    rw [split_piece s (.inr i)]
    apply (rectangle (4*N) W hw f g w hw'
      (fun _ h => ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
    symm
    apply sum_subset (Icc_subset_Icc le_rfl hm)
    intro m hm' hne
    have h := mem_Icc.mp hm'
    have h0 : g m = 0 := by
      by_contra ha
      exact hne (mem_Icc.mpr ⟨h.1,hz m h.2 ha⟩)
    simp only [u,h0,Complex.ofReal_zero,zero_mul]
  have ht : W ≤ 4*N := (width_le s (.inr i)).trans (by omega)
  have hs (m : ℕ) (hm' : m ∈ Icc 1 M) : ‖u m‖ ≤ D * logCost (4*N) * cap (2^b) (m • θ q) := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc D]
    apply mul_le_mul (hc m ((mem_Icc.mp hm').2.trans hm)) _ (norm_nonneg _) hD.le
    apply le_trans _ (flat_inner i hN ht m (θ q))
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases hkm : k*m < N <;> simp only [f,cut,w,hkm,ite_false,ite_true,Complex.ofReal_zero,
      Complex.ofReal_one,one_mul,zero_mul]
  have hb : b + 1 ≤ depth (4*N) := level_lt_depth s _
  have hb' : (b:ℝ)+1 ≤ depth (4*N) := by exact_mod_cast hb
  obtain ⟨hqp,hlo,_⟩ := h.band hq
  have ht' : 4*((2:ℝ)^80*N+N)/q ≤ 8*(2^80+1)*Real.sqrt N := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 8*(2^80+1)*Real.sqrt N))
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hs).trans
  rw [← mul_sum,mul_assoc (D * logCost _)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hD (logCost_pos hpos)).le
  exact (cap_layer h hq hM b hW).trans (mul_le_mul hb' (add_le_add le_rfl ht')
    (by positivity) (by positivity))

set_option maxRecDepth 4096 in
theorem Selected.flat_length (hh : Selected N Q θ V j s) (h : Target.Layer N Q θ V)
    (i : FlatIndex j) (hN : 0 < N) (hD : 0 < D)
    (hc : ∀ n ≤ 4*N, |rest s (.inr i) n| ≤ D) :
    ∃ M : ℕ, M * width s (.inr i) ≤ 2^80*N ∧
      V ≤ loss (4*N) * (D * logCost (4*N) * (depth (4*N):ℝ) *
        (10*M + 8*(2^80+1)*Real.sqrt N)) := by
  have hupper := hh.upper
  obtain ⟨M,hM,hm,hW,hz⟩ := rest_range s hh.order (by omega) (.inr i)
  have hW' := hW.trans (Nat.mul_le_mul_left _ hupper.le)
  refine ⟨M,hW',?_⟩
  have hQ : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  apply le_of_mul_le_mul_left _ hQ
  apply hh.large.trans
  rw [evaluate_test, mul_left_comm (Q.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos (4*N)).le
  simp_rw [mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  have he : (∑ n ∈ range N, (piece (4*N) j s n:ℂ) *
      (rowPhase N θ q * fourier (n:ℤ) (θ q))) =
      rowPhase N θ q * ∑ n ∈ range N, (piece (4*N) j s n:ℂ) * fourier (n:ℤ) (θ q) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rowPhase_le ..)).trans
    (flat_row h hh i hN hq hD hc hM hm hW' hz)


private theorem width_cut {x W M F : ℝ} (hx : 1 < x) (hm : M*W ≤ 2^80*x)
    (hF : 0 ≤ F) (hv : x^(17/24:ℝ) ≤ V)
    (hl : V ≤ F*(10*M + 8*(2^80+1)*Real.sqrt x))
    (hb : F * (32*(2^80+1)) ≤ x^(1/16:ℝ)) : W ≤ x^(2/5:ℝ) := by
  by_contra! hw
  have hx0 := zero_lt_one.trans hx
  have hh : M ≤ 2^80 * x^(3/5:ℝ) := by
    apply le_of_mul_le_mul_right _ ((by positivity : 0 < x^(2/5:ℝ)).trans hw)
    apply hm.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hw.le
      (by positivity : 0 ≤ (2:ℝ)^80 * x^(3/5:ℝ)))
    rw [mul_assoc, ← Real.rpow_add hx0,show (3/5:ℝ)+2/5=1 by norm_num, Real.rpow_one]
  have hs : Real.sqrt x ≤ x^(3/5:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  apply (Real.rpow_lt_rpow_of_exponent_lt hx (show (1/16+3/5:ℝ) < 17/24 by norm_num)).not_ge
  rw [Real.rpow_add hx0]
  apply (hv.trans hl).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^(3/5:ℝ)))
  rw [mul_assoc F]
  apply mul_le_mul_of_nonneg_left _ hF
  linarith only [hh,hs,show 0 ≤ x^(3/5:ℝ) by positivity]

set_option maxRecDepth 4096 in
theorem width_bound : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ), Target.Layer N Q θ V →
    ∀ j (s : Shape (4*N) j), Selected N Q θ V j s →
    ∀ i, (width s i:ℝ) ≤ (N:ℝ)^(2/5:ℝ) := by
  obtain ⟨C,hC,hc⟩ := rest_bound (by norm_num : (0:ℝ)<1/16/8)
  obtain ⟨N₀,h₀⟩ := flat_budget (by norm_num : (0:ℝ)<1/16) hC
    (by positivity : (0:ℝ) < 32*(2^80+1))
  refine ⟨max 4 N₀,?_⟩
  intro N hn Q θ V h j s hh i
  have hx : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hn4 : 4 ≤ (N:ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  have hy : 0 < 4*N := by omega
  have hp := zero_lt_one.trans hx
  rcases i with i|i
  · apply (hh.restricted i).trans
    have hs : (⌊Real.sqrt (4*N : ℕ)⌋₊:ℝ) ≤ N := by
      apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
      rw [Real.sqrt_le_iff]
      push_cast
      exact ⟨hp.le, by nlinarith only [hn4]⟩
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num : (0:ℝ) ≤ 1/16)).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  · let B := C * ((4*N:ℕ):ℝ)^(1/16/8:ℝ)
    have hb : 0 < B := by unfold B; positivity
    obtain ⟨M,hw,hv⟩ := hh.flat_length h i (by omega) hb (hc _ _ s _ hh.order)
    rw [← mul_assoc (loss _)] at hv
    have hl := loss_pos (4*N)
    have hg := logCost_pos hy
    exact width_cut hx (M:=(M:ℝ)) (by exact_mod_cast hw) (by positivity) h.threshold hv
      (h₀ N (by omega))

/-- At each actual high layer the same selected piece admits a short side
of length between the fourth root of the box and N^(2/5). The long side
and the original positive collision table are not changed. -/
theorem grouped_box {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ),
    Target.Layer N Q θ V →
    ∃ j, ∃ s : Shape (4*N) j, ∃ T : Finset (Part j),
      Selected N Q θ V j s ∧ (length s:ℝ) ≤ (mass s T:ℝ)^4 ∧
      (mass s T:ℝ) ≤ (N:ℝ)^(2/5:ℝ) ∧
      (Q.card:ℝ)*V^2 ≤ (N:ℝ)^ε * N * (length s:ℝ) ∧
      ((Q.card:ℝ)*V)^2 ≤ (N:ℝ)^ε * (groupEnd N s T:ℝ)^2 *
        Collision.closePairs (Q ×ˢ groupShort N s T) (fun p => p.2 • θ p.1) (groupEnd N s T) := by
  obtain ⟨N₁,h₁⟩ := width_bound
  obtain ⟨N₂,h₂⟩ := hard_box hε
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro N hn Q θ V h
  have hp : 0 < N := by omega
  have hv := lt_of_lt_of_le (by positivity : 0 < (N:ℝ)^(17/24:ℝ)) h.threshold
  obtain ⟨j,s,hh,hl,hg⟩ := h₂ N (by omega) Q θ V h.nonempty hv h.lower
  have hw := h₁ N (by omega) Q θ V h j s hh
  have he : (∏ i, (width s i:ℝ)) = (length s:ℝ) := by rw [← Nat.cast_prod]; rfl
  obtain ⟨T,ht,hu⟩ := choose_group (fun i => (width s i:ℝ))
    (fun i => by exact_mod_cast width_pos s i) (by exact_mod_cast length_pos s)
    (Nat.cast_le.mpr hh.upper.le) he hw
  rw [← Nat.cast_prod] at ht hu
  refine ⟨j,s,T,hh,ht,hu,hl N le_rfl ?_,hg T⟩
  intro i hi k hk hne
  rw [← dist_eq_norm]
  apply lt_of_lt_of_le _ (h.separated hp i hi k hk hne)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [show (0:ℝ) < N by positivity])


end Worst23.HardBox
