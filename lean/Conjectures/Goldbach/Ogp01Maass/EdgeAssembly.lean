import Conjectures.Goldbach.Ogp01Maass.EdgeError

open Finset Filter
namespace MaassReduction
open Edge

lemma tapered_cost {q l u : ℕ} {X C R A : ℝ} {a : ℕ → ℂ} {h : ℤ}
    (hA : 0 < A) (hC : 1 ≤ C) (hx : 1 < X) (hr : 0 < R)
    (hhX : |(h:ℝ)| ≤ X)
    (hJ : ∀ n ∈ Icc l u, (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h)
    (ha : ∑ n ∈ Icc l u, ‖a n‖^2 ≤ A*X)
    (hQ : remaining q (support (Icc l u) h) (pool X) (shifted (tapered X l u a) h)
      ⌊2*X⌋₊ C X R 1) :
    cost q (supp (Icc l u) h) (pool X) (shifted (tapered X l u a) h) ⌊2*X⌋₊ C ≤
      ((A+1+1)*(2+C))*X*R := by
  have hx' := zero_lt_one.trans hx
  have hi : Set.InjOn (fun n : ℕ => ((n:ℤ)+h).toNat) (↑(Icc l u) : Set ℕ) := by
    intro n hn m hm he
    have := (hJ n hn).2
    have := (hJ m hm).2
    dsimp at he
    omega
  unfold support at hQ
  rw [filter_true_of_mem (fun n hn => (hJ n hn).2)] at hQ
  refine cost_of_remaining q _ _ _ _ hA hC hx.le hr one_pos ?_
    (Nat.floor_le (by positivity)) ?_ ?_ hQ
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hne,hp⟩ := hJ n hn
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hp.le, Int.cast_add, Int.cast_natCast]
    linarith [le_abs_self (h:ℝ)]
  · unfold supp
    rw [sum_image hi]
    refine (sum_le_sum ?_).trans ha
    intro n hn
    simp only [shifted,Int.toNat_of_nonneg (hJ n hn).2.le,add_sub_cancel_right,Int.toNat_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) (tapered_le _ _ _ _ _) _
  · let g := fun t => (tau C t : ℂ)
    have hg (t : ℕ) (_ : 0 < t) : ‖g t‖ ≤ MaassMode.weight C t := by
      change ‖(tau C t : ℂ)‖ ≤ tau C t
      rw [Complex.norm_real,Real.norm_of_nonneg (tau_nonneg hC t)]
    have h4 := MaassMode.weightFourth hC hx.le hhX hJ hg
    unfold supp
    rw [sum_image hi]
    simpa only [g,MaassMode.shift,Complex.norm_real,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h4

set_option maxHeartbeats 1000000 in
theorem via_smooth (hs : Harcos.Positive)
    (hu : ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
      Form χ f a → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
        tags (pool X) ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h), ‖a n‖^2 ≤
          X * Real.log X ^ (-1+ε)) : (by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      a n * g ((n : ℤ)+h).toNat‖ ≤ K*X*Real.log X ^ (-1+ε)) := by
  classical
  intro N χ f a hN hf hd ht hm ha τ mult B C ε hB hC he
  have H : Form χ f a := ⟨hN,hf,hd,ht,hm,ha⟩
  obtain ⟨A,hA,hsecond⟩ := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  have hC' : 0 < C := by linarith
  obtain ⟨X₀,h0⟩ := eventually_atTop.1 ((eventually_gt_atTop (1:ℝ)).and
    ((window_budget hB hC he).and ((offdiag_estimate (Edge.reduction hs H)).and
      ((hu H he).and ((divisor_bound hC he).and (scales.and large_z))))))
  refine ⟨(A+1)+(A+1+1)*(2+C),X₀,by positivity,?_⟩
  intro X h b q I g hx hh hhX hq hqx hi ho hmul hg
  obtain ⟨hx1,hw,hoF,hm',hd',⟨hwidth,hz'⟩,hz⟩ := h0 X hx
  have hx0 := zero_lt_one.trans hx1
  have hz1 : 1 ≤ ceilingZ X := by linarith
  obtain ⟨hw,hwin⟩ := hw q hqx
  let R := Real.log X ^ (-1+ε)
  have hr : 0 < R := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  let J := I.filter (fun n : ℕ => 0 < (n:ℤ)+h)
  have hfilter : I.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)] ∧ 0 < (n:ℤ)+h) =
      J.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]) := by
    ext n
    simp only [J,mem_filter]
    tauto
  rw [hfilter]
  by_cases hJ : J.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hJ,filter_empty,sum_empty,norm_zero]
    exact le_of_lt (mul_pos (by positivity) hr)
  let l := J.min' hJ
  let u := J.max' hJ
  obtain ⟨hli,hpos⟩ := mem_filter.mp (show l ∈ J from min'_mem J hJ)
  have hui := (mem_filter.mp (show u ∈ J from max'_mem J hJ)).1
  have hlu : l ≤ u := min'_le J _ (max'_mem _ _)
  have hl := (hi l hli).1
  have hup := (hi u hui).2
  have heq : J = Icc l u := by
    ext n
    constructor
    · intro hn
      exact mem_Icc.mpr ⟨min'_le J _ hn,le_max' J _ hn⟩
    · intro hn
      obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨ho.out hli hui ⟨hn,hn'⟩, by omega⟩
  rw [heq]
  have hi' (n) (hn : n ∈ Icc l u) : 1 ≤ n ∧ (n:ℝ) ≤ X :=
    hi n (mem_filter.mp (show n ∈ J by rwa [heq])).1
  have hj' (n) (hn : n ∈ Icc l u) : (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h :=
    ⟨(hi' n hn).2,(mem_filter.mp (show n ∈ J by rwa [heq])).2⟩
  have ha' := hsecond X hx0.le (Icc l u) hi'
  have hrem : remaining q (support (Icc l u) h) (pool X) (shifted (tapered X l u a) h)
      ⌊2*X⌋₊ C X R 1 := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact ⟨(pool_mem hp).1,Nat.cast_lt.mp (hw.trans_lt (pool_mem hp).2.1)⟩
    · have hnn : 0 ≤ harmonic ⌊2*X⌋₊ C := sum_nonneg fun _ _ => by positivity
      exact absorb_offdiag (show 0 < ceilingZ X from Real.exp_pos _) (by positivity) hwin
        (hoF h l u hh hhX hl hlu hup hpos)
    · rw [one_mul,sq]
      have h₁ := (sieve_transfer (a := a) (h := h) hi').trans (hm' h hh hhX)
      have h₂ := (sum_le_sum_of_subset_of_nonneg (support_le hi' hhX)
        (f := fun t => tau C t ^ 2) (fun _ _ _ => sq_nonneg _)).trans hd'
      refine mul_le_mul ((sum_le_sum ?_).trans h₁) h₂ (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hx0.le hr.le)
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _) (tapered_le _ _ _ _ _) _
  have hc := tapered_cost hA hC hx1 hr hhX hj' ha' hrem
  have hs' := (shift_bound q hq b (tapered X l u a) g
    (fun _ hp => (pool_mem hp).1) hC hhX hj' hmul hg).trans hc
  have herr := edge_error hx1 hC hr hA hz1 (hw.trans hz) hwidth hhX hup hpos ha' hg
    ((Icc l u).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)])) (filter_subset _ _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add herr hs').trans_eq ?_)
  unfold R
  ring

end MaassReduction
