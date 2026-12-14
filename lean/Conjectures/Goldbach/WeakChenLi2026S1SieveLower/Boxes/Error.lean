import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Moments
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

section

/-!
An auxiliary prime may be transferred into the positive frequency
in the rectangular range. For the final range the left divisor is one
and the congruence is retained in the square.
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset WangS1 Goldbach.Dyadic2k.HighModulus

def rectangular (L N W e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (Ico (N*W) (4*(N*W)+1) ×ˢ Ioc N (2*N)) P ξ (fun _ => 1)

def Choice (L N W e F B : ℕ) (P : Finset (ℕ × ℕ)) (w Z : ℝ) : Prop :=
  (∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) →
     rectangular L N W e F B P ξ ≤ Z) ∨
  (w = 0 ∧ ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) →
     physical L N W e F B P ξ ≤ Z)

variable {H L M N Q D R W T e F B k j J : ℕ} {P : Finset (ℕ × ℕ)}
  {x : R6Axis565} {s : Bool}

theorem Rows.one (h : Rows L R T e P) : Rows L R T 1 P := by
  refine ⟨h.coords,fun r hr => ?_⟩
  obtain ⟨ho,ho',_,_,hs⟩ := h.arith r hr
  exact ⟨ho,ho',Nat.coprime_one_right _,Nat.coprime_one_right _,hs⟩

theorem absorb (he : 0 < e) (L N W F B : ℕ) (P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    rectangular L N W e F B P ξ ≤ physical L N W 1 (e*F) B P ξ := by
  have hu : r3Congruent 1 (slot N W 1) (Ioc N (2*N)) =
      Ico (N*W) (4*(N*W)+1) ×ˢ Ioc N (2*N) := by
    ext v
    simp [slot,r3Congruent,Nat.ModEq,Nat.mod_one]
  have hsub : (Icc 1 F).image (e*·) ⊆ Icc 1 (e*F) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨Nat.mul_pos he (mem_Icc.mp hv).1,
      Nat.mul_le_mul_left _ (mem_Icc.mp hv).2⟩
  have hi : Set.InjOn (e*·) (Icc 1 F : Finset ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he h
  unfold rectangular physical
  rw [hu]
  unfold r3SecondExponentialSquare
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    sum_nonneg fun _ _ => mul_nonneg zero_le_one (sq_nonneg _))
  rw [sum_image hi]
  simp only [Nat.cast_mul,Nat.cast_one,mul_one,mul_assoc,le_refl]

variable [hh : R6Large H]

theorem make_choice (p : Plan565 x.n)
    (hk : H = 2^k) (hl : R6Slow H k J) (hH : 64 ≤ H) (hg : CompleteAt H)
    (hj : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (hL : H ≤ 2*L) (hLH : L ≤ H)
    (hf : R6Fit565 H M N Q D R s x)
    (hw : 0 < W) (ht : 0 < T) (hw' : W*T ≤ 2*R) (ht' : R ≤ 4*W*T)
    (hwH : (W:ℝ) ≤ (H:ℝ)^p.w) (htH : (T:ℝ) ≤ (H:ℝ)^p.t)
    (hF : R6Up H F x.f) (hB : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hp : Rows L R T e P) :
    Choice L N W e F B P p.w ((H:ℝ)^(costExp x (r6Log H W)-1591*r6ι)) := by
  have hb := Pay565.make_box hf hw ht ht' hw'
  have hw₁ : r6Log H W ≤ p.w := r6_exp_le ((r6_log_eq hw).le.trans hwH)
  have ht₁ : r6Log H T ≤ p.t := r6_exp_le ((r6_log_eq ht).le.trans htH)
  have hlo : r6Log H W + r6Log H T ≤ x.r + r6ι := by linarith only [hb.hi]
  have hhi : x.r ≤ r6Log H W + r6Log H T + r6ι := by linarith only [hb.lo]
  obtain ⟨hel,heu⟩ := r6_fit_e565 hf he
  by_cases h : x.n < 448/1000
  · have hs : Sizes H N R W T 1 (e*F) B x (r6Log H W) (r6Log H T) 0 := by
      refine ⟨⟨hb.w0,hb.t0,hlo,hhi,⟨p,hw₁,ht₁⟩,Or.inl ⟨h,rfl⟩⟩,hf.n,hf.r,
        r6_log_eq hw,r6_log_eq ht,by simp,?_,?_,hB⟩
      · rw [Nat.cast_one]
        exact (r6_unit H).raise (by linarith [r6_ιpos])
      · rw [Nat.cast_mul]
        exact (heu.times hF).raise (by unfold freq;linarith [r6_ιpos])
    left
    intro ξ hξ
    exact (absorb (r4_aux_pos he) L N W F B P ξ).trans
      (hs.square hk hl hH hg hj hL hLH (by decide) (Or.inl rfl) ht' hp.one ξ hξ)
  · have hs : Sizes H N R W T e F B x (r6Log H W) (r6Log H T) x.a := by
      refine ⟨⟨hb.w0,hb.t0,hlo,hhi,⟨p,hw₁,ht₁⟩,Or.inr ⟨le_of_not_gt h,rfl⟩⟩,hf.n,hf.r,
        r6_log_eq hw,r6_log_eq ht,hel,heu,?_,hB⟩
      exact hF.raise (by unfold freq;linarith [r6_ιpos])
    have he₂ : 2 ≤ r4E H := by
      apply Nat.cast_le (α := ℝ) |>.mp
      refine le_trans ?_ (Nat.le_ceil _)
      norm_num
      exact ((by norm_num : (2:ℝ) ≤ 64).trans hh.small).trans
        (r6_mono (by norm_num [r6ι]))
    have hw₀ : p.w = 0 := by
      rcases p.costs.2 with h₁|h₂|h₃
      · linarith [h₁.1]
      · exact (h h₂.2.1).elim
      · exact h₃.2
    exact Or.inr ⟨hw₀,fun ξ hξ =>
      hs.square hk hl hH hg hj hL hLH (r6_aux_odd he₂ he) (r6_aux_prime he) ht' hp ξ hξ⟩

end WeakChenS1.Geo
end

/-!
A mixed rectangle with an optional retained congruence. Adapted from
PortWangSieveS1BaseCountLowerPremise.MixedMoment (Goldbach-Proofs,
Apache-2.0). The two squared estimates share the same first
Cauchy–Schwarz cost and truncation estimate.
-/

noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold WeakChenS1.Geo
open scoped FourierTransform SchwartzMap

theorem rows (x : Block) : Rows x.L x.R x.T x.e x.right := by
  refine ⟨fun _ hr => mem_product.mp (x.right_sub hr),fun r hr => ?_⟩
  obtain ⟨⟨hr₁,hr₂⟩,h₁,h₂,hcop,hne⟩ := right_iff.mp hr
  exact ⟨(mem_filter.mp (mem_filter.mp hr₁).1).2.1,(mem_filter.mp hr₂).2.2.1,h₁,h₂,
    x.units _ _ hne,(mem_filter.mp hr₂).2.2.2.1,hcop⟩

def uncut565 (x : Block) (J F k : ℕ) (δ Z₀ : ℝ) :=
  (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 * (
    r5CSCost (4*x.N*x.W) x.d x.M ((x.R:ℝ)*x.T) ((x.Q:ℝ)*x.W) ((x.H:ℝ)/((x.M:ℝ)*x.N))
      Z₀ (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap x.M x.Q x.D x.R) δ
      (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W))
      (Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T)))

namespace Valid

variable {x : Block} {J F B : ℕ} {δ U Y : ℝ} {g b : ℕ → ℂ}
  (v : Valid x J F B δ U Y)
include v

set_option maxHeartbeats 1500000 in
theorem estimate565 {w Z₀ : ℝ} (hsw : ∀ u ∈ x.ws, (u:ℝ) ≤ (x.H:ℝ)^w)
    (hsq : Choice x.L x.N x.W x.e F B x.right w Z₀) (k : ℕ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ‖x.residual g b t‖ ≤ x.uncut565 J F k δ Z₀ := by
  have hQ : 0 < (x.Q:ℝ)*x.W := by exact_mod_cast Nat.mul_pos v.Qpos v.Wpos
  have hR : 0 < (x.R:ℝ)*x.T := by exact_mod_cast Nat.mul_pos v.Rpos v.Tpos
  have hp (p : R3Outer) (h₁ : p ∈ x.branch t) : (x.Q:ℝ)*x.W / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (bounds h₁).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ x.right) : (x.R:ℝ)*x.T ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (right_bounds h₁).1
  have hvt (p : R3Outer) (h₁ : p ∈ x.branch t) :
      p.n*p.w ∈ Ico (x.N*x.W) (4*(x.N*x.W)+1) ∧ p.b ∈ Ioc x.N (2*x.N) :=
    ⟨(bounds h₁).1,(bounds h₁).2.1⟩
  have hx (p : R3Outer) (h₁ : p ∈ x.branch t) : p.n*p.w ≤ 4*x.N*x.W := by
    rw [mul_assoc]
    exact Nat.le_of_lt_succ (mem_Ico.mp (bounds h₁).1).2
  have hu : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have hv : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have hα : 0 < (r5DispU x.H x.N)^2 * r5DispV J x.D x.R := by positivity
  have hβ : 0 < (r5DispV J x.D x.R)^2 := by positivity
  have h₀ : 0 ≤ r5LengthCap x.M x.Q x.D x.R := by unfold r5LengthCap; positivity
  have hd : 0 < x.d := by rw [x.hd]; exact one_pos
  have hM := v.Mpos
  have hN := v.Npos
  have hm₀ : ‖x.residual g b t‖ ≤
      ((r5DispU x.H x.N)^2 * r5DispV J x.D x.R * (r5DispV J x.D x.R)^2) *
        (r5CSCost (4*x.N*x.W) x.d x.M ((x.R:ℝ)*x.T) ((x.Q:ℝ)*x.W)
          ((x.H:ℝ)/((x.M:ℝ)*x.N)) Z₀ (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N))
          (Icc x.W (2*x.W)) +
         r5TruncCost r5DispersionSchwartzTest k (r5LengthCap x.M x.Q x.D x.R) δ
          (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) x.right) := by
    rcases hsq with hsq|⟨hw,hsq⟩
    · exact paired_CS (Y := (x.H:ℝ)/((x.M:ℝ)*x.N)) (a := x.outer g) (c := x.inner b)
        hd x.he ht (admissible v.Npos v.dband v.aux v.cut t) x.L B
        r5_test_closed r5_test_norm (by exact_mod_cast hM) hR hQ (by positivity) hp
        (fun p h₁ => by
          have hl := (bounds h₁).2.2.2.2.2
          have hh : (x.L:ℝ) ≤ x.H := Nat.cast_le.mpr v.Lle
          rw [abs_of_nonneg (by positivity)]
          gcongr) hp' (fun _ h₁ => (right_bounds h₁).2.2.2)
        hα hβ (fun _ h₁ => v.outer_bound hg h₁) (fun _ h₁ => v.inner_bound hb h₁)
        _ _ hvt hx (fun _ => 1) (fun _ _ => zero_le_one)
        (fun _ _ => le_rfl) hsq (r5MS x.M) (r5_sample_support hM) k v.dpos h₀ v.length
        (fun _ hp _ hr => cap v.Dpos v.wmax hp hr)
    · have had := admissible v.Npos v.dband v.aux v.cut t
      have hslot (p : R3Outer) (h₁ : p ∈ x.branch t) : x.e = 1 ∨ p.w = 1 := by
        have hu' : p.w ∈ x.ws := (left_iff.mp (original h₁)).1.2.2.2
        have hm := hsw p.w hu'
        rw [hw,Real.rpow_zero] at hm
        exact Or.inr (le_antisymm (by exact_mod_cast hm) (mem_filter.mp hu').2.2.1.pos)
      have hslot' (p : R3Outer) (h₁ : p ∈ x.branch t) :
          p.n*p.w ∈ slot x.N x.W x.e ∧ p.b ∈ Ioc x.N (2*x.N) := by
        obtain ⟨hmem,hb'⟩ := hvt p h₁
        exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hmem).1,
          Nat.le_of_lt_succ (mem_Ico.mp hmem).2⟩,r3_outer_e_coprime (had p h₁) (hslot p h₁)⟩,hb'⟩
      exact r5_paired_CS (Y := (x.H:ℝ)/((x.M:ℝ)*x.N)) (a := x.outer g) (c := x.inner b)
          hd x.he ht (admissible v.Npos v.dband v.aux v.cut t) x.L B
          r5_test_closed r5_test_norm (by exact_mod_cast hM) hR hQ (by positivity) hp
          (fun p h₁ => by
            have hl := (bounds h₁).2.2.2.2.2
            have hh : (x.L:ℝ) ≤ x.H := Nat.cast_le.mpr v.Lle
            rw [abs_of_nonneg (by positivity)]
            gcongr) hp' (fun _ h₁ => (right_bounds h₁).2.2.2)
          hα hβ (fun _ h₁ => v.outer_bound hg h₁) (fun _ h₁ => v.inner_bound hb h₁)
          hslot _ _ hslot' hx (fun _ => 1) (fun _ _ => zero_le_one)
          (fun _ _ => le_rfl) hsq (r5MS x.M) (r5_sample_support hM) k v.dpos h₀ v.length
          (fun _ hp _ hr => cap v.Dpos v.wmax hp hr)
  refine hm₀.trans ?_
  unfold uncut565
  rw [show (r5DispU x.H x.N)^2 * r5DispV J x.D x.R * (r5DispV J x.D x.R)^2 =
      (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hcard := card_le_card x.right_sub
  have ht' : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1
      (r5LengthCap x.M x.Q x.D x.R) δ := by
    have hδ := v.dpos
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  unfold r5TruncCost
  gcongr

theorem good565 {w Z₀ : ℝ} (hsw : ∀ u ∈ x.ws, (u:ℝ) ≤ (x.H:ℝ)^w)
    (hsq : Choice x.L x.N x.W x.e F B x.right w Z₀) (k : ℕ) (hlog : 1 ≤ Real.log x.H) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))‖ ≤
    2*physCost x.H x.M x.N x.Q x.D x.R x.W x.T x.d F k (r5DispU x.H x.N)
      (r5DispV J x.D x.R) δ Z₀ := by
  have hmaster (g b : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) :
      ‖∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2‖ ≤ 2 * x.uncut565 J F k δ Z₀ := by
    rw [signed,two_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (v.estimate565 hsw hsq k hg hb (Or.inl rfl)) (v.estimate565 hsw hsq k hg hb (Or.inr rfl)))
  have hC := (norm_nonneg _).trans (hmaster 1 1 (by simp) (by simp))
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := v.large; omega)
  have hs (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.w ∧ z.1.w ≤ x.H ∧ 0 < z.2.2 ∧ z.2.2 ≤ x.H := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans v.Rle,ht.2.1.pos,ht.1.le.trans v.Rle⟩
  rw [reindex]
  refine (remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) x.item v.Rpos v.Rle
    hH hlog le_rfl hs hC hmaster).trans_eq ?_
  unfold uncut565 physCost
  ring

end Valid
end WangS1.Phase.Block
end

noncomputable section
namespace WeakChenS1.Geo
open WangS1 WangS1.Phase Finset FIGold Goldbach.Dyadic2k.HighModulus

theorem mixed_good {H L M N Q D R W T J P k j : ℕ} {x : R6Axis565} [R6Large H]
    {A₀ A a b : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} (p : Plan565 x.n)
    (hk : H = 2^k) (hl : R6Slow H k J) (hH : 64 ≤ H) (hg : CompleteAt H)
    (hj : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (hL : H ≤ 2*L) (hLH : L ≤ H)
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale565 H (r4X H N) Q D R)
    (hv : R4Lambda J D R H ell) (hc : RightUnits L ell)
    (hd : R6DispRanges565 H M N Q D R (r6BoxU H))
    (hf : R6Fit565 H M N Q D R (r5DispShort H N) x)
    (hw : 0 < W) (ht : 0 < T) (hw' : W*T ≤ 2*R) (ht' : R ≤ 4*W*T)
    (hwH : (W:ℝ) ≤ (H:ℝ)^p.w) (htH : (T:ℝ) ≤ (H:ℝ)^p.t)
    (hab : ∀ n, |a n| ≤ (n.divisors.card : ℝ)^J ∧ |b n| ≤ (n.divisors.card : ℝ)^J)
    (ha : ∀ n, a n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w)
    (hb : ∀ n, b n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t)
    (hu : ∀ w t, a w ≠ 0 → b t ≠ 0 → HasPart H p.u (span565 x.n - p.u) (w*t))
    (hwa : InBox W a) (htb : InBox T b)
    (hℓ : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R,
      ell d r = if d = 1 then (divisorConvolution a b r : ℂ) else 0) :
    let F := r6DispF N Q D (r4ZeroE H N)
    let Z := (H:ℝ)^(costExp x (r6Log H W)-1591*r6ι)
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ _e ∈ r4Aux H N,
        2*Phase.physCost H M N Q D R W T d F j (r5DispU H N) (r5DispV J D R) (r6BoxU H) Z := by
  intro F Z
  let B := r6DispB M Q D R (r6BoxU H)
  let U := (H:ℝ)^p.u
  let δ := r6BoxU H
  have hδ : 0 < δ := Real.rpow_pos_of_pos r6_pos _
  have hL₀ : 0 < L := by omega
  have hranges := hd
  let E (d _e : ℕ) := 2*physCost H M N Q D R W T d F j (r5DispU H N)
      (r5DispV J D R) δ Z
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have he₀ := r4_zero_e_pos (show 0 < H by omega) N
  obtain ⟨hf₀,hb'⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he₀ hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf₀ hb' hranges.height
  have hlog : 1 ≤ Real.log H := by
    have h4 : (2:ℝ)^2 ≤ H := by norm_num; exact_mod_cast (show 4 ≤ H by omega)
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    norm_num at h
    linarith
  refine sum_reduction E fun d hd e he => ?_
  have hd' := (mem_filter.mp hd).1
  by_cases h1 : d = 1
  swap
  · have hz (r : ℕ) (hr : r ∈ r4Rs H R) : ell d r = 0 := by rw [hℓ _ hd' _ hr, ite_eq_right h1]
    rw [sum_eq_zero (fun _ _ => zero_pairs hz),norm_zero]
    exact mul_nonneg (by norm_num) (cost_nn (by unfold r5DispV; positivity) hδ _)
  have he' : e ≤ H := by
    have hdz : r4ZeroE H N ≤ N :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs.qpos hs.dpos)).trans hranges.qde
    have h2 : 2 ≤ M := (show 2 ≤ 4 by decide).trans (hp.short.trans hp.order)
    exact (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h2 hdz).trans hp.upper)
  let y : Block := ⟨H,L,M,N,Q,D,R,W,T,d,e,A,ell,a,b,r4_aux_pos he,h1,hwa,htb,
    fun n hn => (ha n hn).1,fun n hn => (hb n hn).1,hc,
    fun r hr => by rw [hℓ _ hd' _ hr,ite_eq_left h1]⟩
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ H by omega)) p.u₀
  have valid : y.Valid J F B δ U ((H:ℝ)^(span565 x.n-p.u)) :=
    ⟨hH,hL₀,hLH,hm,hn,hN,hs.qpos,hs.dpos,hs.rpos,hranges.rmax,hw,ht,hF,hB,he,he',hd',
      hw',ht',hranges.f_lower,hδ,hranges.first,hU,by positivity,
      fun w t hw ht => part_bound (hu w t hw ht),r5_coefA hp,r5_coefC hv hd',
      slice_bound hs.dpos (fun n => (hab n).1),slice_bound hs.dpos (fun n => (hab n).2)⟩
  have hsw (u : ℕ) (hr : u ∈ y.ws) : (u:ℝ) ≤ (H:ℝ)^p.w :=
    (ha u (mem_filter.mp hr).2.2.2.2).2
  have hsq : Choice L N W e F B y.right p.w Z :=
    make_choice p hk hl hH hg hj hL hLH hf hw ht hw' ht' hwH htH
      (r6_fit_F565 hf hranges) (r6_fit_B565 hf) he y.rows
  exact valid.good565 hsw hsq j hlog

end WeakChenS1.Geo
end

end

section

/-!
The nonzero-frequency bound for a moving residue.
The complete-sum estimate is used in each mixed box, with the same
truncation order for the two square estimates.
-/

noncomputable section
namespace WangS1.Pay565
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

theorem null_cost {H L M N Q D R a : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (h : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = 0) :
    goodCost H L M N Q D R A ell ≤ r4V0 H M N Q D a := by
  have he : goodCost H L M N Q D R A ell = 0 := by
    unfold goodCost moveSum
    refine sum_eq_zero fun q _ => ?_
    refine sum_eq_zero fun d hd => ?_
    refine sum_eq_zero fun e _ => ?_
    dsimp only
    rw [Phase.zero_pairs (h d (mem_filter.mp hd).1),Complex.zero_re]
  have hl := Real.log_natCast_nonneg H
  rw [he,r4V0]
  positivity

theorem good (hg : WeakChenS1.Geo.CompleteInput) : AdaptedBound565 goodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  obtain ⟨j,hj⟩ := r6_rapid 2 (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges565,r6_slow J,
    ht.eventually hg,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    ht.eventually_ge_atTop 64,ht.eventually hj]
    with k hh hr hl hcomplete hP ha hH htail H L _ hL hLH M N A₀ A hp _ Q D R hs _ ell hv hc hbox
  have : R6Large H := hh
  obtain ⟨x,hx⟩ := r6_fit565 hp hs hP
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hd := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    hδ (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  change RightShape565 H J D R (r6Log H N) ell at hbox
  rw [← n_eq_log hx] at hbox
  obtain ⟨β,⟨W,T,hw,ht',hhi,hlo,hsh⟩,hell⟩ := hbox
  by_cases hz : ∀ r, β r = 0
  · apply null_cost
    intro d hd r hr
    simp [hell d hd r hr,hz]
  push Not at hz
  obtain ⟨r,hβ⟩ := hz
  obtain ⟨p,w,t,hab,hwa,htb,hu,iw,it,rfl⟩ := hsh
  obtain ⟨u,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hβ
  have hu₁ := left_ne_zero_of_mul hne
  have hu₂ := right_ne_zero_of_mul hne
  have hw' : (W:ℝ) ≤ (H:ℝ)^p.w :=
    (Nat.cast_le.mpr (iw u hu₁).1).trans (hwa u hu₁).2
  have ht'' : (T:ℝ) ≤ (H:ℝ)^p.t :=
    (Nat.cast_le.mpr (it _ hu₂).1).trans (htb _ hu₂).2
  refine (WeakChenS1.Geo.mixed_good p (k := k) rfl hl hH hcomplete htail hL hLH
    hp hs hv hc hd hx hw ht' hhi hlo hw' ht'' hab hwa htb hu iw it hell).trans ?_
  exact mixed_sum hp hs hH hd hx hl htail
    (by simpa only [Function.comp_apply,one_mul] using ha) hw ht' hlo hhi
    (dBand H L D) (filter_subset _ _)
    (fun _ => (H:ℝ)^(z x (r6Log H W)-1591*r6ι)) (fun _ _ => r6_exact _ _)

end WangS1.Pay565
end

end
