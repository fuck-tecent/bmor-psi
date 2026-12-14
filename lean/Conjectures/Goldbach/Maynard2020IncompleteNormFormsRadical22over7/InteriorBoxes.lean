import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction

/- Dependency from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.InteriorBoxes (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open NumberField CMGold MaynardHarman MaynardTruncated MaynardMaximal Finset Filter
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ M H Y z : ℕ} {a c ε : ℝ}

private theorem window_height (hn : 0 < n) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, (⌊c*(H:ℝ)^n⌋₊:ℝ) + 2 ≤ (H:ℝ)^(2*n) := by
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop hn.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (c+2))] with H hH
  change c+2 ≤ (H:ℝ)^n at hH
  have h1 : 1 ≤ (H:ℝ)^n := by linarith
  rw [two_mul,pow_add]
  exact (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ c*(H:ℝ)^n)) 2).trans
    ((show c*(H:ℝ)^n + 2 ≤ (c+2)*(H:ℝ)^n by linarith).trans
      (mul_le_mul_of_nonneg_right hH (by positivity)))

theorem window_ball_subset (K : Type) [Field K] [NumberField K] (hn : 0 < n) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, idealBall K ⌊c*(H:ℝ)^n⌋₊ ⊆ idealBall K (H^(2*n)) := by
  filter_upwards [window_height hn hc] with H h
  apply idealBall_mono
  exact_mod_cast ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans h)

theorem crossed_subset_power (K : Type) [Field K] [NumberField K]
    (hH : 1 ≤ (H:ℝ)) (hε : buffer n ε) (k z : ℕ) (r : Ideal (𝓞 K) → ℕ) :
    crossed (pool K H z (lowerCut n k ε)) r ((H:ℝ)^((k:ℝ)+2*ε)) ⊆ idealBall K (H^(2*n)) := by
  intro D hD
  obtain ⟨hd,_,_,hu⟩ := crossed_in_range hD
  apply mem_idealBall.mpr
  refine ⟨hd,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  rw [Nat.cast_pow,← Real.rpow_natCast]
  rw [← Real.rpow_add (zero_lt_one.trans_le hH)] at hu
  refine hu.trans (Real.rpow_le_rpow_of_exponent_le hH ?_)
  unfold lowerCut
  push_cast
  linarith [hε.1,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) n]

theorem primePool_subset_power (K : Type) [Field K] [NumberField K]
    (hH : 1 ≤ (H:ℝ)) (hε : buffer n ε) {u : ℝ} (hu : u ≤ upperCut n ε) :
    primePool K H u ⊆ idealBall K (H^(2*n)) := by
  intro D hD
  obtain ⟨hd,_,hx⟩ := (mem_primePool K H u D).mp hD
  apply mem_idealBall.mpr
  refine ⟨hd,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  rw [Nat.cast_pow,← Real.rpow_natCast]
  refine hx.trans (Real.rpow_le_rpow_of_exponent_le hH (hu.trans ?_))
  unfold upperCut
  have he : ε ≤ 1/100 := by
    nlinarith only [hε.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hε.1.le]
  push_cast
  nlinarith only [he,Nat.cast_nonneg (α:=ℝ) n]

private theorem card_union_eventually (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ S T : Finset (Ideal (𝓞 K)), S ⊆ idealBall K (H^(2*n)) →
      T ⊆ idealBall K (H^(2*n)) → (S ∪ T).card ≤ H^(2*n+1) := by
  obtain ⟨L,hL⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop L),
    eventually_gt_atTop (0:ℕ)] with H hH hpos
  intro S T hs ht
  have h : (↑(idealBall K (H^(2*n))).card : ℝ) / ((H^(2*n):ℕ):ℝ) ≤ L :=
    hL (Set.mem_range_self (H^(2*n)))
  apply (card_le_card (union_subset hs ht)).trans
  rw [pow_succ]
  exact_mod_cast (div_le_iff₀ (by positivity : 0 < ((H^(2*n):ℕ):ℝ))).mp
    (h.trans (show L ≤ (H:ℝ) from hH)) |>.trans_eq (mul_comm _ _)

omit [NumberField K] in
private theorem depth_le_log {S T : Finset (Ideal (𝓞 K))} {m : ℕ}
    (hcard : (S ∪ T).card ≤ H^m) (hl : 1 ≤ Real.log H) :
    ((depth S T + 1 : ℕ):ℝ) ≤ ((m:ℝ)/Real.log 2 + 2) * Real.log H := by
  have hle : (Nat.log 2 (S ∪ T).card : ℝ) ≤ (m:ℝ)*Real.log H/Real.log 2 := by
    refine (Nat.cast_le.mpr (Nat.log_mono_right hcard)).trans ?_
    simpa only [Real.logb,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using
      Real.natLog_le_logb (H^m) 2
  rw [depth,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [show ((m:ℝ)/Real.log 2 + 2) * Real.log H =
    (m:ℝ)*Real.log H/Real.log 2 + 2*Real.log H by ring]
  linarith only [hle,hl]

theorem block_depth_bound (K : Type) [Field K] [NumberField K] (hn : 0 < n) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      let Y := ⌊c*(H:ℝ)^n⌋₊
      ∀ S T : Finset (Ideal (𝓞 K)), S ⊆ idealBall K Y → T ⊆ idealBall K (H^(2*n)) →
        (((depth S T+1) * Fintype.card (ClassGroup (𝓞 K)) * rowDepth K Y : ℕ):ℝ) ≤
          C * (Real.log H)^2 := by
  obtain ⟨L,hL,hrow⟩ := rowDepth_bound K
  let A : ℝ := ((2*n+1:ℕ):ℝ)/Real.log 2 + 2
  let B : ℝ := L * (1+((2*n:ℕ):ℝ))
  let D : ℝ := Fintype.card (ClassGroup (𝓞 K))
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hA : 0 < A := by unfold A; positivity
  have hL0 := zero_lt_one.trans_le hL
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨A * D * B,by positivity,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [window_height hn hc,window_ball_subset K hn hc,card_union_eventually K n,
    ht.eventually (eventually_ge_atTop 1)] with H hy hsub hcard hl
  intro Y S T hS hT
  change 1 ≤ Real.log (H:ℝ) at hl
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)+2) hy
  rw [Real.log_pow] at hlog
  have hb : (rowDepth K Y:ℝ) ≤ B*Real.log H := by
    apply (hrow Y).trans
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hl]) hL0.le
  have ha : ((depth S T+1:ℕ):ℝ) ≤ A * Real.log H :=
    depth_le_log (hcard S T (hS.trans hsub) hT) hl
  rw [Nat.cast_mul,Nat.cast_mul]
  have hl0 := zero_lt_one.trans_le hl
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ha hD.le) hb (Nat.cast_nonneg _)
    (by positivity)).trans_eq ?_
  ring

theorem totalCost_le (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H Y : ℕ) (a c C : ℝ)
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
    (h : Approximation K) {W : ℝ}
    (hw : ∀ i ∈ range (depth S T+1), ∀ D, ∀ t ∈ range (rowDepth K Y),
      rowCost hn E b H Y a c C S T U r g i D t (h i D t) ≤ W) :
    totalCost hn E b H Y a c C S T U r g h ≤
      (((depth S T+1) * Fintype.card (ClassGroup (𝓞 K)) * rowDepth K Y : ℕ):ℝ) * W := by
  calc
    _ ≤ ∑ _i ∈ range (depth S T+1), ∑ _D : ClassGroup (𝓞 K), ∑ _t ∈ range (rowDepth K Y), W :=
      sum_le_sum fun i hi => sum_le_sum fun D _ => sum_le_sum (hw i hi D)
    _ = _ := by simp [mul_assoc]

theorem totalCost_scale_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a : ℝ) (hc : 0 < c) (C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop,
      let Y := ⌊c*(H:ℝ)^n⌋₊
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
        (h : Approximation K), S ⊆ idealBall K Y → T ⊆ idealBall K (H^(2*n)) →
        (∀ i ∈ range (depth S T+1), ∀ D, ∀ t ∈ range (rowDepth K Y),
          rowCost hn E b H Y a c C S T U r g i D t (h i D t) ≤
            (H:ℝ)^(n-k)/(Real.log H)^4) →
        totalCost hn E b H Y a c C S T U r g h / MaynardStatement.scale (n-k) H ≤
          D / Real.log H := by
  obtain ⟨D,hD,hdepth⟩ := block_depth_bound K hn hc
  refine ⟨D,hD,?_⟩
  filter_upwards [hdepth,eventually_gt_atTop (1:ℕ)] with H hdep hH
  intro Y S T U r g h hS hT hw
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH'
  have hl := Real.log_pos hH'
  rw [MaynardStatement.scale]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (totalCost_le hn E b H Y a c C S T U r g h hw).trans
    ((mul_le_mul_of_nonneg_right (hdep S T hS hT) (by positivity)).trans_eq (by field_simp))

end MaynardBilinear

namespace MaynardBilinear

open NumberField CMGold Finset Filter MaynardMaximal MaynardCell MaynardComparison MaynardHarman
open MaynardTruncated MaynardClassOrbit MaynardIdealLift MaynardPureNorm MaynardOrderPartition
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ H Y z i j t : ℕ}
variable {a c l u τ ε : ℝ} {J J₀ F : Ideal (𝓞 K)} {S T U : Finset (Ideal (𝓞 K))}
variable {r : Ideal (𝓞 K) → ℕ} {D : ClassGroup (𝓞 K)}

abbrev bandColumns (K : Type) [Field K] [NumberField K] (H : ℕ) (l u : ℝ) :=
  (primePool K H u).filter (fun P => (H:ℝ)^l < P.absNorm)

abbrev crossingBase (K : Type) [Field K] [NumberField K] (Y z : ℕ) :=
  (idealBall K Y).filter fun J => (primorial z).Coprime J.absNorm

theorem paired_first (hJ : J ∈ rowPart (rowSet S T U r i j) D t)
    (hF : F ∈ columnSet S T U r i j) :
    first U r F ≤ first U r J := by
  obtain ⟨hm,hpos⟩ := mem_filter.mp (mem_rowPart.mp hJ).1
  exact (position_le_iff S T U r F hm).mp (block_order (mem_filter.mp hF).2 hpos)

theorem band_row_coprime_of_degree (hdeg : Module.finrank ℚ K = n)
    (hτ : τ*n ≤ l) (hH : 1 ≤ (H:ℝ))
    (ho : ∀ P ∈ primePool K H u, ∀ Q ∈ primePool K H u, P.absNorm < Q.absNorm → r P < r Q)
    (hcol : (columnSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j).Nonempty)
    (hJ : J ∈ rowPart (rowSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j) D t) :
    (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm := by
  obtain ⟨F,hF⟩ := hcol
  obtain ⟨hFU,hFl⟩ := mem_filter.mp (mem_filter.mp hF).1
  have hFu := ((mem_primePool K H u F).mp hFU).2.2
  have hJ0 := (mem_idealBall.mp (mem_filter.mp (mem_rowPart.mp hJ).1).1).1
  have hprime (P : Ideal (𝓞 K)) (hP : P ∈ primePool K H u) : Prime P := by
    obtain ⟨h0,hp,_⟩ := (mem_primePool K H u P).mp hP
    exact Ideal.prime_of_isPrime h0 hp
  have hfirst := paired_first hJ hF
  rw [first_prime _ _ hprime hFU] at hfirst
  apply rough_coprime_primorial
  intro P hp hdiv
  have hPl : (H:ℝ)^l < P.absNorm := by
    by_contra! hsmall
    have hpf := hsmall.trans_lt hFl
    have hP : P ∈ primePool K H u := (mem_primePool K H u P).mpr
      ⟨ne_zero_of_dvd_ne_zero hJ0 hdiv,hp,hpf.le.trans hFu⟩
    exact (ho P hP F hFU (Nat.cast_lt.mp hpf)).not_ge
      (WithTop.coe_le_coe.mp (hfirst.trans (first_le r hP hdiv)))
  rw [hdeg]
  have hfloor : (⌊(H:ℝ)^τ⌋₊:ℝ)^n ≤ (H:ℝ)^l := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^τ)) n).trans
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
    exact Real.rpow_le_rpow_of_exponent_le hH hτ
  exact_mod_cast hfloor.trans_lt hPl

theorem band_row_coprime (E : RationalOrder n θ ≃ₐ[ℚ] K) (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hε : buffer n ε) (hτ : τ ≤ ε) (hl : (k:ℝ)+ε ≤ l) (hH : 1 ≤ (H:ℝ))
    (ho : ∀ P ∈ primePool K H u, ∀ Q ∈ primePool K H u, P.absNorm < Q.absNorm → r P < r Q)
    (hcol : (columnSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j).Nonempty)
    (hJ : J ∈ rowPart (rowSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j) D t) :
    (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm := by
  have hd : Module.finrank ℚ K = n := E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank (by omega) θ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hτn : τ*n < (k:ℝ) := by
    have hle := mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [hε.1,hε.2,hk',hle]
  exact band_row_coprime_of_degree hd (by linarith only [hτn,hl,hε.1]) hH ho hcol hJ

theorem crossing_row_coprime
    (hJ : J ∈ rowPart (rowSet (crossingBase K Y z) T U r i j) D t) :
    (primorial z).Coprime J.absNorm :=
  (mem_filter.mp (mem_filter.mp (mem_rowPart.mp hJ).1).1).2

theorem window_scaled_row_norm {L : ℝ} (hkn : k ≤ n) (hc : 0 < c) (hH : 1 ≤ (H:ℝ))
    (hL : 0 ≤ L) (hscale : L*c ≤ (H:ℝ)^(ε/2))
    (hl : (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm) (hw : F*J ∈ window K n a c H) :
    L * (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) := by
  have hH0 := zero_lt_one.trans_le hH
  have hi := (mem_idealBall.mp (mem_sdiff.mp hw).1).2
  have hprod : (F.absNorm:ℝ) * J.absNorm ≤ c*(H:ℝ)^n := by
    rw [map_mul] at hi
    rw [← Nat.cast_mul]
    exact (Nat.le_floor_iff (by positivity : 0 ≤ c*(H:ℝ)^n)).mp hi
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hH0 ((k:ℝ)+ε))
  calc
    _ ≤ L * J.absNorm * (F.absNorm:ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = L * ((F.absNorm:ℝ) * J.absNorm) := by ring
    _ ≤ L * (c*(H:ℝ)^n) := mul_le_mul_of_nonneg_left hprod hL
    _ ≤ (H:ℝ)^(ε/2) * (H:ℝ)^n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by
      rw [Nat.cast_sub hkn, ← Real.rpow_natCast (H:ℝ) n,
        ← Real.rpow_add hH0,← Real.rpow_add hH0]
      congr 1
      ring

theorem window_row_norm (hkn : k ≤ n) (hc : 0 < c) (hH : 1 ≤ (H:ℝ))
    (hscale : c ≤ (H:ℝ)^(ε/2))
    (hl : (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm) (hw : F*J ∈ window K n a c H) :
    (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) := by
  simpa only [one_mul] using window_scaled_row_norm hkn hc hH zero_le_one
    (by simpa only [one_mul] using hscale) hl hw

theorem rowPart_relative (hdeg : Module.finrank ℚ K = n)
    (hJ : J ∈ rowPart S D t) (hJ₀ : J₀ ∈ rowPart T D t) :
    (J.absNorm:ℝ) ≤ (2:ℝ)^n * J₀.absNorm := by
  let I := representative K D
  have hA : rowSize I J ≤ 2 * rowSize I J₀ := by
    have hu := (mem_rowPart.mp hJ).2.2.2
    rw [pow_succ'] at hu
    exact hu.le.trans (mul_le_mul_of_nonneg_left (mem_rowPart.mp hJ₀).2.2.1 (by norm_num))
  have hd : deg K = n := (deg_eq K).trans hdeg
  have hn : n ≠ 0 := hd ▸ (deg_pos K).ne'
  have hpow (P : Ideal (𝓞 K)) : rowSize I P ^ n = (P.absNorm:ℝ) * (paired I).val.absNorm := by
    rw [rowSize,hd,one_div,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn,map_mul,Nat.cast_mul]
  have hp : 0 ≤ rowSize I J := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh := pow_le_pow_left₀ hp hA n
  rw [mul_pow,hpow,hpow,← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors _))

theorem row_scale_eventually (n : ℕ) (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (2:ℝ)^n*c ≤ (H:ℝ)^(ε/2) :=
  ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

theorem rowPart_window_norm (hdeg : Module.finrank ℚ K = n)
    (hkn : k ≤ n) (hc : 0 < c) (hH : 1 ≤ (H:ℝ)) (hscale : (2:ℝ)^n*c ≤ (H:ℝ)^(ε/2))
    (hl : (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm) (hw : F*J₀ ∈ window K n a c H)
    (hJ₀ : J₀ ∈ rowPart T D t) (hJ : J ∈ rowPart S D t) :
    (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) :=
  (rowPart_relative hdeg hJ hJ₀).trans
    (window_scaled_row_norm hkn hc hH (by positivity) hscale hl hw)

theorem band_column_lower {S : Finset (Ideal (𝓞 K))} (hl : (k:ℝ)+ε ≤ l) (hH : 1 ≤ (H:ℝ))
    (hF : F ∈ columnSet S (bandColumns K H l u) U r i j) :
    (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm :=
  (Real.rpow_le_rpow_of_exponent_le hH hl).trans (mem_filter.mp (mem_filter.mp hF).1).2.le

theorem crossing_column_lower (hε : 0 < ε) (hH : 1 ≤ (H:ℝ))
    (hF : F ∈ columnSet S (crossed (pool K H z u) r ((H:ℝ)^((k:ℝ)+2*ε))) U r i j) :
    (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm := by
  have hl := (crossed_in_range (mem_filter.mp hF).1).2.2.1
  exact (Real.rpow_le_rpow_of_exponent_le hH (by linarith only [hε] : (k:ℝ)+ε ≤ k+2*ε)).trans hl.le

private theorem paired_rows (hdeg : Module.finrank ℚ K = n) (hkn : k ≤ n) (hc : 0 < c)
    (hH : 1 ≤ (H:ℝ)) (hscale : c ≤ (H:ℝ)^(ε/2))
    (hl : (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm) (hw : F*J ∈ window K n a c H)
    (hJ : J ∈ rowPart S D t)
    (hcop : ∀ J' ∈ rowPart S D t, (primorial z).Coprime J'.absNorm) :
    (primorial z).Coprime J.absNorm ∧
    (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) ∧
    ∀ J' ∈ rowPart S D t, (primorial z).Coprime J'.absNorm ∧
      (J'.absNorm:ℝ) ≤ (2:ℝ)^n * (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) := by
  have hj := window_row_norm hkn hc hH hscale hl hw
  exact ⟨hcop J hJ,hj,fun J' hh => ⟨hcop J' hh,(rowPart_relative hdeg hh hJ).trans
    (mul_le_mul_of_nonneg_left hj (by positivity))⟩⟩

theorem band_rows (E : RationalOrder n θ ≃ₐ[ℚ] K) (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hε : buffer n ε) (hτ : τ ≤ ε) (hl : (k:ℝ)+ε ≤ l) (hc : 0 < c) (hH : 1 ≤ (H:ℝ))
    (hscale : c ≤ (H:ℝ)^(ε/2))
    (ho : ∀ P ∈ primePool K H u, ∀ Q ∈ primePool K H u, P.absNorm < Q.absNorm → r P < r Q)
    (hJ : J ∈ rowPart (rowSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j) D t)
    (hF : F ∈ columnSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j)
    (hw : F*J ∈ window K n a c H) :
    (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm ∧
    (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) ∧
    ∀ J' ∈ rowPart (rowSet (idealBall K Y) (bandColumns K H l u) (primePool K H u) r i j) D t,
      (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J'.absNorm ∧
      (J'.absNorm:ℝ) ≤ (2:ℝ)^n * (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) := by
  have hd : Module.finrank ℚ K = n := E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank (by omega) θ)
  exact paired_rows hd (by omega) hc hH hscale (band_column_lower hl hH hF) hw hJ
    (fun _ h => band_row_coprime E hk hn hε hτ hl hH ho ⟨F,hF⟩ h)

theorem crossing_rows (E : RationalOrder n θ ≃ₐ[ℚ] K) (hn : 0 < n) (hkn : k ≤ n)
    (hε : 0 < ε) (hc : 0 < c) (hH : 1 ≤ (H:ℝ)) (hscale : c ≤ (H:ℝ)^(ε/2))
    (hJ : J ∈ rowPart (rowSet (crossingBase K Y z)
      (crossed (pool K H z u) r ((H:ℝ)^((k:ℝ)+2*ε))) U r i j) D t)
    (hF : F ∈ columnSet (crossingBase K Y z)
      (crossed (pool K H z u) r ((H:ℝ)^((k:ℝ)+2*ε))) U r i j)
    (hw : F*J ∈ window K n a c H) :
    (primorial z).Coprime J.absNorm ∧
    (J.absNorm:ℝ) ≤ (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) ∧
    ∀ J' ∈ rowPart (rowSet (crossingBase K Y z)
        (crossed (pool K H z u) r ((H:ℝ)^((k:ℝ)+2*ε))) U r i j) D t,
      (primorial z).Coprime J'.absNorm ∧
      (J'.absNorm:ℝ) ≤ (2:ℝ)^n * (H:ℝ)^(((n-k:ℕ):ℝ)-ε/2) := by
  have hd : Module.finrank ℚ K = n := E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  exact paired_rows hd hkn hc hH hscale (crossing_column_lower hε hH hF) hw hJ
    (fun _ h => crossing_row_coprime h)

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold Filter MaynardStatement MaynardMaximal MaynardTruncated
open MaynardHarman MaynardCell MaynardComparison MaynardLocalization MaynardMacroPartition
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ} {a c : ℝ}

def ranked (U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) : Prop :=
  Set.InjOn r ↑U ∧ (∀ P ∈ U, ∀ Q ∈ U, P.absNorm<Q.absNorm → r P<r Q)

def budget (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (a c C η : ℝ)
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) : Prop :=
  ∃ h : Approximation K, totalCost hn E b H ⌊c*(H:ℝ)^n⌋₊ a c C S T U r g h ≤ η*MaynardStatement.scale (n-k) H

theorem budget_of_rows (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a : ℝ) (hc : 0 < c) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop,
      let Y := ⌊c*(H:ℝ)^n⌋₊
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
        (h : Approximation K), S ⊆ idealBall K Y → T ⊆ idealBall K (H^(2*n)) →
        (∀ i ∈ range (depth S T+1), ∀ D, ∀ t ∈ range (rowDepth K Y),
          rowCost hn E b H Y a c C S T U r g i D t (h i D t) ≤
            (H:ℝ)^(n-k)/(Real.log H)^4) →
        budget hn E b H a c C η S T U r g := by
  obtain ⟨D,_,hD⟩ := totalCost_scale_bound hn E b a hc C
  have hlim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop D
  filter_upwards [hD,hlim.eventually_lt_const hη,eventually_gt_atTop (1:ℕ)] with H hH hl h1
  intro Y S T U r g h hs ht hw
  have hp : 0 < MaynardStatement.scale (n-k) H := div_pos (by positivity) (Real.log_pos (by exact_mod_cast h1))
  exact ⟨h,(div_le_iff₀ hp).mp ((hH S T U r g h hs ht hw).trans hl.le)⟩

def bandBudget (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a c : ℝ) : Prop :=
  ∀ ε : ℝ, buffer n ε → ∀ lo hi : ℝ, (k:ℝ)+ε ≤ lo → lo < hi → hi ≤ (n:ℝ)-2*k-ε →
    lowerCut n k ε ≤ lo → hi ≤ upperCut n ε → ∀ C : ℝ, 1 ≤ C → ∀ η : ℝ, 0 < η →
    ∀ᶠ H : ℕ in atTop,
      let U := primePool K H hi
      ∀ r, ranked U r → budget hn E b H a c C η (idealBall K ⌊c*(H:ℝ)^n⌋₊)
        (U.filter (fun P => (H:ℝ)^lo < P.absNorm)) U r (fun _ => 1)

def crossingBudget (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a c : ℝ) : Prop :=
  ∀ ε : ℝ, buffer n ε → ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ C : ℝ, 1 ≤ C → ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      let z := ⌊(H:ℝ)^τ⌋₊
      let U := pool K H z (lowerCut n k ε)
      ∀ r, ranked U r → budget hn E b H a c C η
        ((idealBall K ⌊c*(H:ℝ)^n⌋₊).filter fun J => (primorial z).Coprime J.absNorm)
        (crossed U r ((H:ℝ)^((k:ℝ)+2*ε))) U r (parity U)

set_option maxHeartbeats 800000 in
theorem estimates_of_budgets (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hcross : crossingBudget hn E b a c) (hband : bandBudget hn E b a c) :
    typeIITruncation K n k a c (discrepancy hn E b a c) ∧
      typeIIBandEstimate K n k a c (discrepancy hn E b a c) := by
  obtain ⟨C,hC,hdisp⟩ := ordered_dispersion hn E M
  have bound {H : ℕ} (hH : 1 < H) {η : ℝ} (hη : 0 < η)
      {S T U : Finset (Ideal (𝓞 K))} {r : Ideal (𝓞 K) → ℕ} {g : Ideal (𝓞 K) → ℝ}
      (hs : S ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊)
      (h : budget hn E b H a c C (η/2) S T U r g) :
      dist (orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H) /
        MaynardStatement.scale (n-k) H) 0 < η := by
    obtain ⟨h,hh⟩ := h
    have hp : 0 < MaynardStatement.scale (n-k) H := div_pos (by positivity) (Real.log_pos (by exact_mod_cast hH))
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr ((hdisp k H (by omega) b a c ha hac hb S T U r g h hs).trans hh)).trans_lt
      (half_lt_self hη)
  constructor
  · intro ε hε
    filter_upwards [hcross ε hε] with τ ht
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [ht C hC _ (half_pos hη),eventually_gt_atTop (1:ℕ)] with H hh hH
    have hB : 1 ≤ (H:ℝ)^((k:ℝ)+2*ε) := Real.one_le_rpow (by exact_mod_cast hH.le)
      (by have := hε.1; positivity)
    obtain ⟨r,hi,ho,he⟩ := ordered_crossing (window K n a c H) ⌊c*(H:ℝ)^n⌋₊ sdiff_subset
      H ⌊(H:ℝ)^τ⌋₊ (lowerCut n k ε) hB (discrepancy hn E b a c H)
    rw [he]
    exact bound hH hη (filter_subset ..) (hh r ⟨hi,ho⟩)
  · intro ε hε lo hi hlow hlt hhigh hl hu
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hband ε hε lo hi hlow hlt hhigh hl hu C hC _ (half_pos hη),
      eventually_gt_atTop (1:ℕ)] with H hh hH
    obtain ⟨r,hi',ho,he⟩ := ordered_band (window K n a c H) ⌊c*(H:ℝ)^n⌋₊ sdiff_subset
      (show 1 < (H:ℝ) by exact_mod_cast hH) hlt (discrepancy hn E b a c H)
    rw [he]
    exact bound hH hη (Subset.refl _) (hh r ⟨hi',ho⟩)

theorem limit_of_budgets (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hθ2 : 2 ≤ θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hi : ∀ M, 0<M → ∀ b ∈ positiveBoxes n k θ M, ∀ a c, 0<a → a<c →
      MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      crossingBudget (by omega) E b a c ∧ bandBudget (by omega) E b a c) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  apply positive_limit_of_typeII hk hn hθ2 hθ E
  intro M hM b hb a c ha hac hband
  obtain ⟨h₁,h₂⟩ := hi M hM b hb a c ha hac hband
  exact estimates_of_budgets (by omega) E ha hac hband h₁ h₂

end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardMaximal MaynardCell MaynardComparison MaynardTruncated
open MaynardFullLocalIdeals MaynardMacroPartition MaynardBoxPreSieve MaynardOrderPartition MaynardTypeILevel
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H z : ℕ} {a c : ℝ}
  {J : Ideal (𝓞 K)}

def roughWeight (z : ℕ) (h : Ideal (𝓞 K) → ℝ) (D : Ideal (𝓞 K)) : ℝ :=
  if (primorial z).Coprime D.absNorm then h D else 0

def rowSupport (K : Type) [Field K] [NumberField K] (n : ℕ) (a c : ℝ) (H z : ℕ)
    (J : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊c*(H:ℝ)^n⌋₊).filter fun D =>
    D*J ∈ window K n a c H ∧ (primorial z).Coprime D.absNorm

def rowModel (K : Type) [Field K] [NumberField K] (n k θ : ℕ) (a c : ℝ) (H : ℕ)
    (q : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) : ℝ :=
  ∑ D ∈ idealBall K ⌊c*(H:ℝ)^n⌋₊, q D * modelWeight K n k θ a c H (D*J)

def rowCount (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H z : ℕ) (J : Ideal (𝓞 K)) : ℝ :=
  (W (rootInteger hn E) (fun i => blockOffset H b i + 1) H z J).card

theorem rowSupport_count (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (hJ : J ≠ 0) (hcop : (primorial z).Coprime J.absNorm) :
    ∑ D ∈ rowSupport K n a c H z J, multiplicity hn E b H (D*J) = rowCount hn E b H z J := by
  let V := window K n a c H
  have hs : V.filter (fun I => (primorial z).Coprime I.absNorm) ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊ :=
    (filter_subset ..).trans sdiff_subset
  rw [rowCount,← presift_multiplicity hn E ha hac hb hH z J,preSift,← filter_filter,
    cofactor_sum_eq _ _ hs J hJ]
  simp only [rowSupport,mem_filter,map_mul,Nat.coprime_mul_iff_right,V,mul_comm J]
  apply sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨h,hcop⟩,And.left⟩

theorem rowSupport_sum (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (z : ℕ) (h : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) :
    (∑ D ∈ idealBall K ⌊c*(H:ℝ)^n⌋₊, roughWeight z h D * multiplicity hn E b H (D*J)) =
      ∑ D ∈ rowSupport K n a c H z J, h D * multiplicity hn E b H (D*J) := by
  rw [rowSupport,sum_filter]
  apply sum_congr rfl
  intro D _
  by_cases ht : D*J ∈ window K n a c H
  · simp only [ht,true_and,roughWeight,ite_mul,zero_mul]
  have hnil : (univ.filter fun u : Fin (n-k) → Fin H => cellIdeal hn E b u = D*J) = ∅ :=
    filter_eq_empty_iff.mpr fun u _ he => ht (he ▸ cellIdeal_mem hn E ha hac hb hH u)
  simp [MaynardCell.multiplicity,hnil]

private theorem transfer {ι : Type*} (s : Finset ι) (f v : ι → ℝ)
    {d δ R P Q : ℝ} (hp : 0 ≤ δ) (hv : ∀ i, 0 ≤ v i) (hR : ∑ i ∈ s, v i = R)
    (h : ∀ i ∈ s, |f i-d| ≤ δ) :
    |(∑ i ∈ s, f i*v i) - Q| ≤
      (|d|+δ) * |R-P| + (δ*P + |d*P-Q|) := by
  have hvary : |(∑ i ∈ s, f i*v i)-d*R| ≤ δ*R := by
    rw [← hR,mul_sum,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    exact sum_le_sum fun i hi => by
      rw [← sub_mul,abs_mul,abs_of_nonneg (hv i)]
      exact mul_le_mul_of_nonneg_right (h i hi) (hv i)
  have hres : |d*R-Q| ≤ |d| * |R-P|+|d*P-Q| := by
    rw [← abs_mul,mul_sub]
    exact abs_sub_le _ _ _
  apply (abs_sub_le _ (d*R) Q).trans
  refine (add_le_add hvary hres).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (R-P)) hp]

theorem weighted_row_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (q h : Ideal (𝓞 K) → ℝ) (hJ : J ≠ 0) (hcop : (primorial z).Coprime J.absNorm)
    {d δ : ℝ} (hδ : 0 ≤ δ) (hvar : ∀ D ∈ rowSupport K n a c H z J, |h D - d| ≤ δ) :
    let P := mainTerm hn (Nat.sub_le n k) E H z J
    |(∑ D ∈ idealBall K ⌊c*(H:ℝ)^n⌋₊, roughWeight z h D * multiplicity hn E b H (D*J)) -
      rowModel K n k θ a c H q J| ≤ (|d|+δ) * |rowCount hn E b H z J - P| +
        (δ*P + |d*P-rowModel K n k θ a c H q J|) := by
  intro P
  rw [rowSupport_sum hn E ha hac hb hH]
  exact transfer _ h (fun D => multiplicity hn E b H (D*J)) hδ
    (fun _ => Nat.cast_nonneg _) (rowSupport_count hn E ha hac hb hH hJ hcop) hvar

def rowRemainder (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H z : ℕ) (J : Ideal (𝓞 K)) : ℝ :=
  |rowCount hn E b H z J - mainTerm hn (Nat.sub_le n k) E H z J|

def rowVariation (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (k H z : ℕ) (a c : ℝ)
    (q d δ : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) : ℝ :=
  let P := mainTerm hn (Nat.sub_le n k) E H z J
  δ J * P + |d J * P - rowModel K n k θ a c H q J|

theorem bilinear_error_rough (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (S : Finset (Ideal (𝓞 K))) (q h d δ : Ideal (𝓞 K) → ℝ)
    (hs : ∀ J ∈ S, J ≠ 0 ∧ (primorial z).Coprime J.absNorm)
    (hp : ∀ J ∈ S, 0 ≤ δ J ∧ |d J|+δ J ≤ 1)
    (hv : ∀ J ∈ S, ∀ D ∈ rowSupport K n a c H z J, |h D - d J| ≤ δ J) :
    |bilinearError hn E b H a c S (idealBall K ⌊c*(H:ℝ)^n⌋₊)
      (fun _ => 1) q (roughWeight z h)| ≤
      (∑ J ∈ S, rowRemainder hn E b H z J) +
      ∑ J ∈ S, rowVariation hn E k H z a c q d δ J := by
  simp only [bilinearError,bilinear,one_mul]
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro J hJ
  obtain ⟨h₀,hcop⟩ := hs J hJ
  refine (weighted_row_bound hn E ha hac hb hH q h h₀ hcop (hp J hJ).1 (hv J hJ)).trans ?_
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hp J hJ).2) le_rfl

theorem sum_rough_error (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    {ι : Type*} (A : Finset ι) (S : ι → Finset (Ideal (𝓞 K)))
    (q h d δ : ι → Ideal (𝓞 K) → ℝ) (σ : ℝ)
    (hdis : Set.PairwiseDisjoint (↑A : Set ι) S)
    (hs : ∀ j ∈ A, S j ⊆ levelIdeals K (n-k) σ H (primorial z))
    (hp : ∀ j ∈ A, ∀ J ∈ S j, 0 ≤ δ j J ∧ |d j J|+δ j J ≤ 1)
    (hv : ∀ j ∈ A, ∀ J ∈ S j, ∀ D ∈ rowSupport K n a c H z J, |h j D - d j J| ≤ δ j J) :
    (∑ j ∈ A, |bilinearError hn E b H a c (S j) (idealBall K ⌊c*(H:ℝ)^n⌋₊)
      (fun _ => 1) (q j) (roughWeight z (h j))|) ≤
      (∑ J ∈ levelIdeals K (n-k) σ H (primorial z), rowRemainder hn E b H z J) +
      ∑ j ∈ A, ∑ J ∈ S j, rowVariation hn E k H z a c (q j) (d j) (δ j) J := by
  have hj (j) (hj : j ∈ A) (J) (hJ : J ∈ S j) : J ≠ 0 ∧ (primorial z).Coprime J.absNorm := by
    obtain ⟨hne,hc,_⟩ := (mem_levelIdeals K).mp (hs j hj hJ)
    exact ⟨hne,hc⟩
  refine (sum_le_sum fun j hm => bilinear_error_rough hn E ha hac hb hH
    (S j) (q j) (h j) (d j) (δ j) (hj j hm) (hp j hm) (hv j hm)).trans ?_
  rw [sum_add_distrib,← sum_biUnion hdis]
  apply add_le_add_left
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hs) (fun _ _ _ => abs_nonneg _)

end
end MaynardBilinear

namespace MaynardLocalization

open Filter Finset MaynardStatement
open scoped Topology Classical

noncomputable def interiorBoxes (n k θ M : ℕ) : Finset (Fin (n-k) → Fin M) :=
  (positiveBoxes n k θ M).filter (fun b => ∀ i, 1 ≤ (b i).val)

theorem mem_interiorBoxes {n k θ M : ℕ} {b : Fin (n-k) → Fin M} :
    b ∈ interiorBoxes n k θ M ↔ b ∈ positiveBoxes n k θ M ∧ ∀ i, 1 ≤ (b i).val :=
  mem_filter

theorem missing_card {m M : ℕ} (hM : 0<M) (S : Finset (Fin m → Fin M)) :
    (S \ S.filter (fun b => ∀ i, 1 ≤ (b i).val)).card ≤ m * M^(m-1) := by
  classical
  let face (i : Fin m) (j : Fin m) : Finset (Fin M) := if j=i then {⟨0,hM⟩} else univ
  let F (i : Fin m) := Fintype.piFinset (face i)
  have hcard (i : Fin m) : (F i).card = M^(m-1) := by
    have hp : ∏ j ∈ univ.erase i, (face i j).card = ∏ _j ∈ univ.erase i, M := by
      apply prod_congr rfl
      intro j hj
      simp [face,(mem_erase.mp hj).1]
    unfold F
    rw [Fintype.card_piFinset,←prod_erase_mul univ _ (mem_univ i),hp,prod_const,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    simp [face]
  have hsub : S \ S.filter (fun b => ∀ i, 1 ≤ (b i).val) ⊆ univ.biUnion F := by
    intro b hb
    obtain ⟨hs,hx⟩ := mem_sdiff.mp hb
    have h : ¬ ∀ i, 1 ≤ (b i).val := fun hh => hx (mem_filter.mpr ⟨hs,hh⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases he : j=i
    · subst j
      have hz : b i = ⟨0,hM⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
      simp [face,hz]
    · simp [face,he]
  calc
    _ ≤ ∑ i, (F i).card := (card_le_card hsub).trans card_biUnion_le
    _ = _ := by simp [hcard]

theorem missing_density_zero (n k θ : ℕ) (hm : 0 < n-k) :
    Tendsto (fun M : ℕ => ((positiveBoxes n k θ M \ interiorBoxes n k θ M).card:ℝ) /
      (M:ℝ)^(n-k)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((n-k:ℕ):ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcard : ((positiveBoxes n k θ M \ interiorBoxes n k θ M).card:ℝ) ≤
      ((n-k:ℕ):ℝ) * (M:ℝ)^(n-k-1) := by
    exact_mod_cast missing_card hM (positiveBoxes n k θ M)
  apply (div_le_div_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ (M:ℝ)^(n-k))).trans_eq
  rw [show (M:ℝ)^(n-k) = (M:ℝ)^(n-k-1)*M by rw [←pow_succ,Nat.sub_add_cancel hm]]
  field_simp

theorem exists_interior_box (n k θ : ℕ) (hm : 0 < n-k) :
    ∃ M : ℕ, 0 < M ∧ ∃ b : Fin (n-k) → Fin M, b ∈ interiorBoxes n k θ M := by
  obtain ⟨M,hM,b,hb⟩ := exists_positive_macrobox n k θ hm
  let b' : Fin (n-k) → Fin (2*M) := fun i => ⟨2*(b i).val+1,by have := (b i).isLt; omega⟩
  refine ⟨2*M,by omega,b',mem_interiorBoxes.mpr ⟨?_,fun i => Nat.succ_pos _⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun x hx => (mem_filter.mp hb).2 x ?_⟩
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  intro i
  obtain ⟨hlo,hhi⟩ := hx i
  simp only [b',Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
  rw [div_le_iff₀ (by positivity : 0 < 2*(M:ℝ))] at hlo
  rw [le_div_iff₀ (by positivity : 0 < 2*(M:ℝ))] at hhi
  rw [Set.mem_Icc,div_le_iff₀ hMr,le_div_iff₀ hMr]
  constructor <;> linarith only [hlo,hhi]

theorem positive_limit_of_interior {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {c : ℝ} (hc : 0<c)
    (hlocal : ∀ M, 0<M → ∀ b ∈ positiveBoxes n k θ M, (∀ i, 1 ≤ (b i).val) →
      Tendsto (cellNormalized n k θ M b) atTop (𝓝 c)) :
    ∃ L : ℝ, 0<L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  have hm : 0 < n-k := by omega
  have hrow (M : ℕ) (hM : 0<M) (b : Fin (n-k) → Fin M) (hb : b ∈ interiorBoxes n k θ M) :
      Tendsto (cellNormalized n k θ M b) atTop (𝓝 c) := by
    obtain ⟨hpos,hint⟩ := mem_interiorBoxes.mp hb
    exact hlocal M hM b hpos hint
  obtain ⟨L,hL⟩ := exists_normalized_limit_of_partial hk hn hθ2 hθ (interiorBoxes n k θ)
    (fun _ => filter_subset ..) (missing_density_zero n k θ hm) (fun _ _ => c) hrow
  obtain ⟨M,hM,b,hb⟩ := exists_interior_box n k θ hm
  exact ⟨L,normalized_limit_positive_of_one_cell hM b hL (hrow M hM b hb) hc,hL⟩

end MaynardLocalization

namespace MaynardBilinear

open NumberField Filter MaynardStatement MaynardMaximal MaynardCell MaynardLocalization
open MaynardFrozenSeries
open scoped Topology Classical

theorem limit_of_interior_budgets {K : Type} [Field K] [NumberField K] {n k θ : ℕ}
    (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hi : ∀ M, 0<M → ∀ b ∈ positiveBoxes n k θ M, (∀ i, 1 ≤ (b i).val) →
      ∀ a c, 0<a → a<c → MaynardCell.inBand (n:=n) (k:=k) θ b a c →
        crossingBudget (by omega) E b a c ∧ bandBudget (by omega) E b a c) :
    ∃ L : ℝ, 0<L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  have hn0 : 0<n := by omega
  have hθpos : 0<θ := by omega
  have hc : 0 < singularRatio K n θ (n-k) / dedekindZeta_residue K / (n:ℝ) := by
    have hs := (singular_ratio_convergence K (by omega) (by omega) (Nat.sub_le n k)
      hθpos hθ E).2.2.1
    exact div_pos (div_pos hs (dedekindZeta_residue_pos K)) (Nat.cast_pos.mpr hn0)
  apply positive_limit_of_interior hk hn hθ2 hθ hc
  intro M hM b hb hint
  obtain ⟨a,c,ha,hac,hband⟩ := positive_norm_band hM hb
  have hcell : MaynardCell.inBand (n:=n) (k:=k) θ b a c := hband
  obtain ⟨hcross,hmid⟩ := hi M hM b hb hint a c ha hac hcell
  obtain ⟨htrunc,hest⟩ := estimates_of_budgets hn0 E ha hac hcell hcross hmid
  have hlow := initial_sift_of_typeII hk hn E hθpos hθ ha hac hcell htrunc
  apply cell_limit_of_sieve hk hn E ha hac hcell
  rcases hn.eq_or_lt with he|he
  · subst n
    exact critical_comparison hk E hθpos hθ ha hac b hlow hest
  · exact strict_comparison hk he ha hac _ hlow hest

end MaynardBilinear
