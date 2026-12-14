import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Coupling
import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Graph

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Recovery.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## RecoveryTail -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Truncation of integer ambiguity transforms. -/

variable {n : ℕ} {a b : Vec n} {f g : ℤ → ℂ} {L : ℝ}

def loss (n : ℕ) (f g : ℤ → ℂ) (s : ℤ) : ℝ :=
  ∑ x ∈ side n, ‖diff f s x - diff g s x‖

theorem loss_nonneg (n : ℕ) (f g : ℤ → ℂ) (s : ℤ) : 0 ≤ loss n f g s :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem loss_le (n : ℕ) (f g : ℤ → ℂ) (s : ℤ) (ξ : ℝ) :
    ‖amb n f s (phase ξ)‖ ≤ ‖amb n g s (phase ξ)‖ + loss n f g s := by
  have hh : ‖amb n f s (phase ξ) - amb n g s (phase ξ)‖ ≤ loss n f g s := by
    rw [amb,amb,freq,freq,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [← sub_mul,norm_mul,norm_zpow,phase_norm,one_zpow,mul_one]
  linarith only [hh,norm_sub_norm_le (amb n f s (phase ξ)) (amb n g s (phase ξ))]

theorem cut_small (L : ℝ) (ha : Small a) : Small (cut L a) := by
  rw [Small,EuclideanSpace.norm_sq_eq] at ha ⊢
  refine (sum_le_sum fun i _ => ?_).trans ha
  simp only [cut,PiLp.toLp_apply]
  split
  · exact le_rfl
  · simpa using sq_nonneg ‖a i‖

theorem conv_sum (a b : Vec n) :
    ∑ s ∈ side (2*n), ∑ x ∈ side n, ‖signal a (x+s)‖*‖signal b x‖ =
       absSum a*absSum b := by
  rw [sum_comm]
  have he (c : Vec n) : ∑ x ∈ side n, ‖signal c x‖ = absSum c := by
    rw [sum_signal c (fun _ z => ‖z‖) (by simp)]
    simp [absSum]
  conv_rhs => rw [← he b,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul,shifted_sum hx (fun y => ‖signal a y‖)
    (by intro y hy; simp [signal_supp a y hy]),he]

theorem loss_total (ha : Small a) (hl : 0 ≤ L) :
    L * (∑ s ∈ side (2*n), loss n (signal a) (signal (cut L a)) s) ≤ 2*(n:ℝ)^2 := by
  let b := cut L a
  have h (s x : ℤ) :
      ‖diff (signal a) s x - diff (signal b) s x‖ ≤
        ‖signal (a-b) (x+s)‖*‖signal a x‖ + ‖signal b (x+s)‖*‖signal (a-b) x‖ := by
    have he (x : ℤ) : signal (a-b) x = signal a x - signal b x := by
      simp only [signal,value_sub,Complex.ofReal_sub]
    rw [show diff (signal a) s x - diff (signal b) s x =
      signal (a-b) (x+s)*conj (signal a x) + signal b (x+s)*conj (signal (a-b) x) by
        rw [diff,diff,he,he,map_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun s _ => sum_le_sum fun x _ => h s x) hl).trans ?_
  simp_rw [sum_add_distrib]
  rw [conv_sum,conv_sum]
  have ht : L * absSum (a-b) ≤ n := cut_tail L ha
  have hb : absSum b ≤ n := absSum_le (cut_small L ha)
  have h0 : 0 ≤ L*absSum (a-b) := by unfold absSum; positivity
  have h1 := mul_le_mul ht (absSum_le ha) (by unfold absSum; positivity) (by positivity)
  have h2 := mul_le_mul hb ht h0 (by positivity)
  linarith only [h1,h2]

theorem diff_l1 (hf : Supported n f) (hb : size n f ≤ n) (s : ℤ) :
    ∑ x ∈ side n, ‖diff f s x‖ ≤ (n:ℝ) := by
  have hx : ∑ x ∈ side n, ‖f (x+s)‖^2 ≤ size n f := by
    rw [← sum_image (f:=fun x => ‖f x‖^2) (g:=fun x => x+s)
      (fun _ _ _ _ he => add_right_cancel he)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (subset_union_left (s₂:=side n)) (fun _ _ _ => sq_nonneg _)) ?_
    exact le_of_eq (sum_subset subset_union_right fun y _ hy => by simp [hf y hy]).symm
  have hh (x : ℤ) (_ : x ∈ side n) :
      2*‖diff f s x‖ ≤ ‖f (x+s)‖^2 + ‖f x‖^2 := by
    rw [diff,norm_mul,Complex.norm_conj]
    nlinarith only [sq_nonneg (‖f (x+s)‖ - ‖f x‖)]
  have he := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib] at he
  unfold size at hb hx
  linarith only [he,hx,hb]

theorem lipschitz (hf : Supported n f) (hb : size n f ≤ n) (s : ℤ)
    {ξ η δ : ℝ} (h : NearZ (ξ-η) δ) :
    ‖amb n f s (phase ξ)‖ ≤ ‖amb n f s (phase η)‖ + 8*δ*(n:ℝ)^2 := by
  have hδ : 0 ≤ δ := by obtain ⟨a,ha⟩ := h; exact (abs_nonneg _).trans ha
  have hh : ‖amb n f s (phase ξ) - amb n f s (phase η)‖ ≤ 8*δ*(n:ℝ)^2 := by
    rw [amb,amb,freq,freq,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ side n, ‖diff f s x‖ * (8*((n:ℝ)*δ)) := by
        refine sum_le_sum fun x hx => ?_
        rw [← mul_sub,norm_mul,phase_pow,phase_pow]
        refine mul_le_mul_of_nonneg_left (phase_diff ?_) (norm_nonneg _)
        obtain ⟨j,hj⟩ := h
        have hx' := mem_Icc.mp hx
        refine ⟨-x*j,?_⟩
        rw [Int.cast_mul,← mul_sub,← mul_sub,abs_mul]
        have hxn : |((-x:ℤ):ℝ)| ≤ n := by exact_mod_cast (show |-x| ≤ (n:ℤ) from abs_le.mpr (by omega))
        exact mul_le_mul hxn hj (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (diff_l1 hf hb s) (by positivity)).trans_eq ?_
        ring
  linarith only [hh,norm_sub_norm_le (amb n f s (phase ξ)) (amb n f s (phase η))]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryCover -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! One finite cover for both the Q7 and Q8 frequency errors. -/

variable {n : ℕ} {D E L x : ℝ}

def Approx (n : ℕ) (D E x : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D ∧ NearZ (d*x) (E/n)

def centers (n : ℕ) (D E L : ℝ) : Finset ℝ :=
  ((range (⌊D⌋₊+1) ×ˢ range (⌊D⌋₊+1)) ×ˢ side ⌊E*L+1⌋₊).image
    fun p => (p.1.2:ℝ)/p.1.1 + (p.2:ℝ)/(n*L)

theorem center_count (n : ℕ) (hd : 1 ≤ D) (he : 1 ≤ E) (hl : 1 ≤ L) :
    ((centers n D E L).card:ℝ) ≤ 20*D^2*E*L := by
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,card_product,card_range,side_card]
  push_cast
  have hd' : (⌊D⌋₊:ℝ)+1 ≤ 2*D := by linarith [Nat.floor_le (by linarith : 0 ≤ D)]
  have he' : 2*(⌊E*L+1⌋₊:ℝ)+1 ≤ 5*(E*L) := by
    linarith [Nat.floor_le (by positivity : 0 ≤ E*L+1),one_le_mul_of_one_le_of_one_le he hl]
  calc
    _ ≤ (2*D)*(2*D)*(5*(E*L)) := by gcongr
    _ = _ := by ring

theorem periodic_part {a : ℤ} {d : ℕ} (hd : 0 < d) :
    ∃ b : ℕ, b < d ∧ ∃ j : ℤ, (a:ℝ)/d = (b:ℝ)/d+j := by
  have h : 0 < (d:ℤ) := by omega
  have hp := Int.emod_nonneg a h.ne'
  have hq := Int.emod_lt_of_pos a h
  refine ⟨(a % d).toNat,by omega,a/d,?_⟩
  have he : ((a % d).toNat:ℤ) + d*(a/d) = a := by
    rw [Int.toNat_of_nonneg hp]
    exact Int.emod_add_mul_ediv _ _
  have he' : ((a % d).toNat:ℝ) + d*((a/d:ℤ):ℝ) = a := by exact_mod_cast he
  have hd' : (d:ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [he']

theorem Approx.center (h : Approx n D E x) (hn : 0 < n) (hl : 0 < L) :
    ∃ ρ ∈ centers n D E L, NearZ (x-ρ) (1/(n*L)) := by
  obtain ⟨d,hd,hD,a,ha⟩ := h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : |x-(a:ℝ)/d| ≤ E/n := by
    rw [← mul_div_cancel_left₀ x (show (d:ℝ) ≠ 0 by positivity),← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (d:ℝ))]
    exact (div_le_self (abs_nonneg _) hd').trans ha
  let u := (x-(a:ℝ)/d)*(n*L)
  have hu : |u| ≤ E*L := by
    unfold u
    rw [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)*L)]
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)*L)).trans_eq ?_
    field_simp
  have hr : |(round u:ℝ)| ≤ E*L+1 := by
    linarith [abs_sub_round u,abs_sub_abs_le_abs_sub u (round u:ℝ),
      abs_sub_abs_le_abs_sub (round u:ℝ) u, abs_sub_comm (round u:ℝ) u]
  obtain ⟨b,hb,j,hj⟩ := periodic_part (a:=a) hd
  have hdc : d < ⌊D⌋₊+1 := Nat.lt_succ_of_le (Nat.le_floor hD)
  refine ⟨(b:ℝ)/d + (round u:ℝ)/(n*L),mem_image.mpr ⟨((d,b),round u),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr hdc,mem_range.mpr (hb.trans hdc)⟩,mem_side_floor hr⟩,rfl⟩,j,?_⟩
  have hmul : 0 < (n:ℝ)*L := by positivity
  rw [le_div_iff₀ hmul,← abs_of_pos hmul,← abs_mul]
  have hh : (x-((b:ℝ)/d + round u/(n*L))-j)*(n*L) = u - round u := by
    unfold u
    rw [hj]
    field_simp
    <;> ring
  rw [abs_of_pos hmul,hh]
  linarith [abs_sub_round u]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryProgressions -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Common representation of progression witnesses and their additive errors. -/

open Classical

variable {n : ℕ} {V D E : ℝ} {a : Vec n} {S : Finset ℤ} {θ : ℤ → ℝ} {t s : ℤ}

def ks (n : ℕ) := side ⌊2*K n⌋₊

def Witness (a : Vec n) (V : ℝ) (s : ℤ) (x : ℝ) : Prop :=
  s ≠ 0 ∧ s ∈ side (2*n) ∧ ∃ ξ : ℝ, (n:ℝ) ≤ V*‖amb n (signal a) s (phase ξ)‖ ∧
    Approx n V V (ξ-x)

structure Progressions (a : Vec n) (V : ℝ) (S : Finset ℤ) (θ : ℤ → ℝ) : Prop where
  many : 2*radius n ≤ V*S.card
  bound : ∀ t ∈ S, |(t:ℝ)| ≤ 400*(2*radius n)
  peaks : ∀ t ∈ S, ∃ I ⊆ ks n, K n ≤ V*I.card ∧
    ∀ k ∈ I, Witness a V (k*t) (k*θ t)

def cost (n : ℕ) (f : ℤ → ℂ) (C : Finset ℝ) (s : ℤ) (x : ℝ) : ℝ :=
  ∑ ρ ∈ C, ‖amb n f s (phase (x+ρ))‖^2

theorem cost_nonneg (n : ℕ) (f : ℤ → ℂ) (C : Finset ℝ) (s : ℤ) (x : ℝ) :
    0 ≤ cost n f C s x := sum_nonneg fun _ _ => sq_nonneg _

theorem witness_arith {u v w : ℝ} (hn : 0 < n) (hv : 32 ≤ V)
    (hp : (n:ℝ) ≤ V*u) (ha : u ≤ v + 8*(1/((n:ℝ)*V^2))*n^2 + w)
    (hw : 0 ≤ w) :
    (n:ℝ)^2 ≤ 4*V^2*v^2 + 4*V*n*w := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hv' : 0 < V := by linarith
  have he : V*(8*(1/((n:ℝ)*V^2))*n^2) ≤ n/4 := by
    field_simp
    <;> nlinarith
  by_cases h : (n:ℝ) ≤ 4*V*w
  · exact le_add_of_nonneg_of_le (by positivity) (by
      linarith only [mul_le_mul_of_nonneg_right h hn'.le])
  have hb : (n:ℝ) ≤ 2*V*v := by
    linarith only [mul_le_mul_of_nonneg_left ha hv'.le,h,hp,he]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  linarith only [pow_le_pow_left₀ hn'.le hb 2]

theorem witness_cost {ξ x : ℝ} {g : ℤ → ℂ} (hn : 0 < n) (hv : 32 ≤ V)
    (hg : Supported n g) (hb : size n g ≤ n)
    (hp : (n:ℝ) ≤ V*‖amb n (signal a) s (phase ξ)‖) (he : Approx n D E (ξ-x)) :
    (n:ℝ)^2 ≤ 4*V^2*cost n g (centers n D E (V^2)) s x +
      4*V*n*loss n (signal a) g s := by
  have hv' : 0 < V := by linarith
  obtain ⟨ρ,hρ,hh⟩ := he.center hn (by positivity : 0 < V^2)
  rw [sub_sub] at hh
  have ht := (loss_le n (signal a) g s ξ).trans
    (add_le_add_left (lipschitz hg hb s hh) _)
  refine (witness_arith hn hv hp ht (loss_nonneg _ _ _ _)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun r => ‖amb n g s (phase (x+r))‖^2)
      (fun _ _ => sq_nonneg _) hρ) (by positivity)) _

theorem ks_card (hk : 1 ≤ K n) : ((ks n).card:ℝ) ≤ 5*K n := by
  rw [ks,side_card]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*K n)]

theorem ks_range (hn : 0 < n) (hk : 1 ≤ K n)
    (ht : |(t:ℝ)| ≤ 400*(2*radius n)) {k : ℤ} (hh : k ∈ ks n) :
    k*t ∈ side (2000*n) := by
  have hb : |(k:ℝ)| ≤ 2*K n := by
    have h := mem_Icc.mp hh
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ 2*K n))
    exact_mod_cast (show |k| ≤ (⌊2*K n⌋₊:ℤ) from abs_le.mpr h)
  have hl : |((k*t:ℤ):ℝ)| ≤ ((2000*n:ℕ):ℝ) := by
    rw [Int.cast_mul,abs_mul]
    refine (mul_le_mul hb ht (abs_nonneg _) (by linarith)).trans ?_
    push_cast
    linarith only [scale_product n hn,Nat.cast_nonneg (α:=ℝ) n]
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hl))

def valid (n : ℕ) (t : ℤ) := (ks n).filter fun k => k*t ≠ 0 ∧ k*t ∈ side (2*n)

theorem products_le {U : ℝ} (hu : 0 ≤ U) (hc : Cap n U) (S : Finset ℤ) (F : ℤ → ℝ)
    (hF : ∀ x, 0 ≤ F x) :
    (∑ t ∈ S, ∑ k ∈ valid n t, F (k*t)) ≤ 2*U * ∑ s ∈ side (2*n), F s := by
  let I := (S ×ˢ ks n).filter fun p => p.2*p.1 ≠ 0 ∧ p.2*p.1 ∈ side (2*n)
  let f : ℤ × ℤ → ℤ := fun p => p.2*p.1
  have hi : (∑ t ∈ S, ∑ k ∈ valid n t, F (k*t)) = ∑ p ∈ I, F (f p) := by
    simp only [I,f,valid,sum_filter,sum_product]
  have hm (p : ℤ × ℤ) (hp : p ∈ I) : f p ∈ side (2*n) := (mem_filter.mp hp).2.2
  rw [hi,← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun s hs => ?_
  let B := I.filter fun p => f p = s
  have hj (p : ℤ × ℤ) (hp : p ∈ B) : p.2*p.1 = s := (mem_filter.mp hp).2
  have hnz (p : ℤ × ℤ) (hp : p ∈ B) : s ≠ 0 := by
    rw [← hj p hp]
    exact (mem_filter.mp (mem_filter.mp hp).1).2.1
  have he : (∑ p ∈ B, F (f p)) = (B.card:ℝ)*F s := by
    rw [sum_congr rfl (fun p hp => congrArg F (hj p hp)),sum_const,nsmul_eq_mul]
  rw [he]
  by_cases hne : B.Nonempty
  · obtain ⟨p,hp⟩ := hne
    have h0 := hnz p hp
    apply mul_le_mul_of_nonneg_right _ (hF _)
    have hm' : Set.MapsTo Prod.fst (B : Set (ℤ × ℤ)) (signedFactors s) := by
      intro z hz
      apply mem_signed _ h0
      rw [← hj z hz]
      exact dvd_mul_left _ _
    have hinj : Set.InjOn Prod.fst (B : Set (ℤ × ℤ)) := by
      intro x hx y hy he
      have hx' := hj x hx
      have hy' := hj y hy
      have h1 : x.1 ≠ 0 := fun h => h0 (by rw [← hx',h,mul_zero])
      rw [← he] at hy'
      exact Prod.ext he (mul_right_cancel₀ h1 (hx'.trans hy'.symm))
    have := mem_Icc.mp hs
    exact (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst hm' hinj)).trans
      (signed_bound hc h0 (by omega))
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (hF _)


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryBoxes -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Uniform finite boxes for every horizontal difference and graph. -/

open Classical

abbrev Triple := ℤ × ℤ × ℤ

def integers (R : ℝ) := side ⌊R⌋₊
def steps (n : ℕ) := integers (800 * radius n)
def verts (n : ℕ) := integers (4 * K n)
def triples (n : ℕ) := steps n ×ˢ verts n ×ˢ verts n

structure Region (n : ℕ) (Y : ℝ) : Prop where
  hn : 0 < n
  large : 10^40 ≤ Y
  gap : Y^100 ≤ K n
  comp : K n ≤ radius n
  cap : Cap (2*n) Y

theorem region_eventually {c : ℝ} (hc : 0 < c) (h : c ≤ 1/10^20) :
    ∀ᶠ n : ℕ in atTop, Region n ((n:ℝ)^c) := by
  obtain ⟨C,hC,hdiv⟩ := divisor_growth (show 0 < c/2 by linarith)
  filter_upwards [eventually_ge_atTop 1,
    absorb (10^40) hc,
    absorb (C*4^(c/2)) (show c/2 < c by linarith)] with n hn hh hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨hn,by simpa using hh,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  · intro m hm hm'
    have hh : (m:ℝ) ≤ 4*n := by exact_mod_cast (show m ≤ 4*n by omega)
    refine (hdiv m hm).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh
      (by positivity : 0 ≤ c/2)) (by linarith : 0 ≤ C)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]
    exact hd

variable {n : ℕ} {Y R : ℝ}

theorem Region.one (h : Region n Y) : 1 ≤ Y := by linarith only [h.large]
theorem Region.pos (h : Region n Y) : 0 < Y := by linarith only [h.one]
theorem Region.big (h : Region n Y) : 20000 ≤ Y := by linarith only [h.large]
theorem Region.k (h : Region n Y) : 1 ≤ K n := (one_le_pow₀ h.one).trans h.gap
theorem Region.r (h : Region n Y) : 1 ≤ radius n := h.k.trans h.comp

theorem Region.small (h : Region n Y) {a : ℕ} (ha : a ≤ 100) : Y^a ≤ K n :=
  (pow_le_pow_right₀ h.one ha).trans h.gap

theorem mem_integers {k : ℤ} (hr : 0 ≤ R) : k ∈ integers R ↔ |(k:ℝ)| ≤ R := by
  refine ⟨fun hk => ?_,mem_side_floor⟩
  exact (show |(k:ℝ)| ≤ (⌊R⌋₊:ℝ) by
    exact_mod_cast (show |k| ≤ (⌊R⌋₊:ℤ) from abs_le.mpr (mem_Icc.mp hk))).trans (Nat.floor_le hr)

theorem int_count (hr : 1 ≤ R) : ((integers R).card:ℝ) ≤ 3*R := by
  rw [integers,side_card]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ R)]

theorem step_count (h : Region n Y) : ((steps n).card:ℝ) ≤ 2400*radius n := by
  refine (int_count (by linarith only [h.r])).trans_eq ?_
  ring

theorem vert_count (h : Region n Y) : ((verts n).card:ℝ) ≤ 12*K n := by
  refine (int_count (by linarith only [h.k])).trans_eq ?_
  ring

theorem ks_verts (h : Region n Y) : ks n ⊆ verts n := by
  intro x hx
  have h' := (mem_integers (R:=2*K n) (by linarith only [h.k])).mp hx
  exact (mem_integers (by linarith only [h.k])).mpr (by linarith only [h',h.k])

theorem sub_verts (h : Region n Y) {i j : ℤ} (hi : i ∈ ks n) (hj : j ∈ ks n) :
    i-j ∈ verts n := by
  have hh (k : ℤ) := (mem_integers (k:=k) (R:=2*K n) (by linarith only [h.k]))
  apply (mem_integers (by linarith only [h.k])).mpr
  rw [Int.cast_sub]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ((hh i).mp hi)).1,(abs_le.mp ((hh i).mp hi)).2,
    (abs_le.mp ((hh j).mp hj)).1,(abs_le.mp ((hh j).mp hj)).2]

theorem steps_bound (h : Region n Y) {t : ℤ} (ht : t ∈ steps n) :
    |(t:ℝ)| ≤ 400*(2*radius n) := by
  refine ((mem_integers (by linarith only [h.r])).mp ht).trans_eq ?_
  ring


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoverySelection -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Finite selection without probabilistic choices of vertex labels. -/

open Classical
variable {ι κ : Type} {A : Finset ι} {B : Finset κ} {S : Finset (ι × κ)}
  {H K' X Y : ℝ}

def row (S : Finset (ι × κ)) (B : Finset κ) (i : ι) := B.filter fun j => (i,j) ∈ S

theorem mem_row {i : ι} {j : κ} : j ∈ row S B i ↔ j ∈ B ∧ (i,j) ∈ S := mem_filter

theorem row_total (hs : S ⊆ A ×ˢ B) :
    ∑ i ∈ A, ((row S B i).card:ℝ) = S.card := by
  calc
    _ = ∑ p ∈ A ×ˢ B, if p ∈ S then (1:ℝ) else 0 := by
      simp only [sum_product,row,← sum_boole]
    _ = _ := by rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem select_rows (hs : S ⊆ A ×ˢ B)
    (hh : 0 < H) (hk : 0 < K') (hx : 0 < X) (hy : 0 < Y)
    (ha : 2*(A.card:ℝ) ≤ Y*H) (hb : 2*(B.card:ℝ) ≤ Y*K')
    (hm : H*K' ≤ X*S.card) :
    ∃ T ⊆ A, H ≤ Y*X*T.card ∧ ∀ i ∈ T, K' ≤ Y*X*(row S B i).card := by
  let T := A.filter fun i => K' ≤ Y*X*(row S B i).card
  refine ⟨T,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have he (i : ι) (_ : i ∈ A) : Y*X*(row S B i).card ≤
      K' + (if K' ≤ Y*X*(row S B i).card then Y*X*B.card else 0) := by
    split
    · exact le_add_of_nonneg_of_le hk.le (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity))
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have h1 := sum_le_sum he
  rw [← mul_sum,row_total hs,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h1
  change Y*X*S.card ≤ A.card*K' + T.card*(Y*X*B.card) at h1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Y*K')
  linarith only [h1,mul_le_mul_of_nonneg_left hm hy.le,
    mul_le_mul_of_nonneg_right ha hk.le,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ Y*X*T.card by positivity)]

theorem assemble (A : Finset ι) (B : Finset κ) (P : ι → κ → Prop) (hx : 0 ≤ X)
    (h : ∀ i ∈ A, ∃ J ⊆ B, K' ≤ X*J.card ∧ ∀ j ∈ J, P i j) :
    ∃ S ⊆ A ×ˢ B, A.card*K' ≤ X*S.card ∧ ∀ p ∈ S, P p.1 p.2 := by
  let S := (A ×ˢ B).filter fun p => P p.1 p.2
  have hs : S ⊆ A ×ˢ B := filter_subset _ _
  refine ⟨S,hs,?_,fun _ hp => (mem_filter.mp hp).2⟩
  rw [← row_total hs,mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨J,hJ,hh,hp⟩ := h i hi
  refine hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hx)
  intro j hj
  exact mem_row.mpr ⟨hJ hj,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hJ hj⟩,hp _ hj⟩⟩

theorem fix_choice (A : Finset ι) (B : Finset κ) (hB : B.Nonempty)
    (P : ι → κ → Prop) (h : ∀ i ∈ A, ∃ j ∈ B, P i j) :
    ∃ j ∈ B, ∃ S ⊆ A, (A.card:ℝ) ≤ B.card*(S.card:ℝ) ∧ ∀ i ∈ S, P i j := by
  let S (j : κ) := A.filter fun i => P i j
  have he : (A.card:ℝ) ≤ ∑ j ∈ B, ((S j).card:ℝ) := by
    simp only [S,← sum_boole]
    rw [sum_comm]
    conv_lhs => rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨j,hj,hp⟩ := h i hi
    rw [sum_boole]
    exact_mod_cast (card_pos.mpr (show (B.filter fun j => P i j).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩))
  obtain ⟨j,hj,hmax⟩ := exists_max_image B (fun j => ((S j).card:ℝ)) hB
  refine ⟨j,hj,S j,filter_subset _ _,he.trans ?_,fun _ hi => (mem_filter.mp hi).2⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hmax

theorem fiber_bound [DecidableEq κ] {f : ι → κ} (hm : Set.MapsTo f A B)
    (h : ∀ j ∈ B, ((A.filter fun i => f i = j).card:ℝ) ≤ X) : (A.card:ℝ) ≤ B.card*X := by
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem density_transfer [DecidableEq κ] {f : ι → κ} (hm : Set.MapsTo f A B)
    (h : ∀ j ∈ B, ((A.filter fun i => f i = j).card:ℝ) ≤ X)
    (P : κ → Prop) (hp : ∀ i ∈ A, P (f i)) :
    ∃ J ⊆ B, (A.card:ℝ) ≤ X*J.card ∧ ∀ j ∈ J, P j := by
  refine ⟨B.filter P,filter_subset _ _,?_,fun j hj => (mem_filter.mp hj).2⟩
  rw [mul_comm]
  exact fiber_bound (f:=f) (fun i hi => mem_filter.mpr ⟨hm hi,hp i hi⟩)
    (fun j hj => h j (mem_filter.mp hj).1)

def readIndex (A : Finset ℂ) (i : ℕ) : ℂ :=
  if h : i < A.card then (A.equivFin.symm ⟨i,h⟩).val else 0

theorem has_index {A : Finset ℂ} {z : ℂ} (h : z ∈ A) (hc : (A.card:ℝ) ≤ Y) :
    ∃ i ∈ range ⌊Y⌋₊, readIndex A i = z := by
  let i := A.equivFin ⟨z,h⟩
  refine ⟨i.val,mem_range.mpr (i.isLt.trans_le (Nat.le_floor hc)),?_⟩
  rw [readIndex,dite_eq_left i.isLt]
  exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨z,h⟩)


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryRare -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Counting exclusions in the full signed triple box before considering any selected data. -/

open Classical
variable {n : ℕ} {Y C D : ℝ} {f : ℤ → ℂ} {P Q : Triple → Prop}

def Rare (n : ℕ) (Y C : ℝ) (P : Triple → Prop) :=
  ∀ S ⊆ triples n, (∀ p ∈ S, P p) → (S.card:ℝ)*Y^30 ≤ C*K n^2*radius n

theorem Rare.union (hp : Rare n Y C P) (hq : Rare n Y D Q) :
    Rare n Y (C+D) (fun p => P p ∨ Q p) := by
  intro S hs h
  have ha := hp (S.filter P) ((filter_subset _ _).trans hs) (fun _ he => (mem_filter.mp he).2)
  have hb := hq (S.filter fun p => ¬P p) ((filter_subset _ _).trans hs) (fun p he =>
    (h p (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2)
  have hc : ((S.filter P).card:ℝ) + ((S.filter fun p => ¬P p).card:ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) P
  rw [← hc,add_mul]
  linarith only [ha,hb]

theorem rare_zero (h : Region n Y) : Rare n Y 144 (fun p => p.1 = 0) := by
  intro S hs hp
  have he : S ⊆ ({0}:Finset ℤ) ×ˢ verts n ×ˢ verts n := fun p hj =>
    mem_product.mpr ⟨mem_singleton.mpr (hp p hj),(mem_product.mp (hs hj)).2⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) (by positivity)).trans ?_
  rw [card_product,card_product,card_singleton]
  push_cast
  have hK : 0 < K n := by linarith only [h.k]
  have ht := (h.small (by decide : 30 ≤ 100)).trans h.comp
  have hv := vert_count h
  calc
    _ ≤ 1*(12*K n*(12*K n))*radius n := by gcongr
    _ = _ := by ring

theorem rare_vertex (h : Region n Y) (first : Bool) :
    Rare n Y 86400 (fun p => |((if first then p.2.1 else p.2.2 : ℤ):ℝ)| < K n/Y^30) := by
  intro S hs hp
  have hy := h.pos
  have hK : 0 < K n := by linarith only [h.k]
  have hr : 0 < radius n := by linarith only [h.r]
  let B := integers (K n/Y^30)
  have hB : (B.card:ℝ) ≤ 3*(K n/Y^30) :=
    int_count ((one_le_div (by positivity : 0 < Y^30)).mpr (h.small (by decide)))
  have he : (S.card:ℝ) ≤ (steps n).card*((B.card:ℝ)*(verts n).card) := by
    have hj (p : Triple) (h' : p ∈ S) : (if first then p.2.1 else p.2.2) ∈ B :=
      (mem_integers (by positivity)).mpr (hp p h').le
    cases first
    · have hh : S ⊆ steps n ×ˢ verts n ×ˢ B := fun p h' =>
        mem_product.mpr ⟨(mem_product.mp (hs h')).1,
          mem_product.mpr ⟨(mem_product.mp (mem_product.mp (hs h')).2).1,hj p h'⟩⟩
      refine (Nat.cast_le.mpr (card_le_card hh)).trans_eq ?_
      rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,mul_comm ((verts n).card:ℝ)]
    · have hh : S ⊆ steps n ×ˢ B ×ˢ verts n := fun p h' =>
        mem_product.mpr ⟨(mem_product.mp (hs h')).1,
          mem_product.mpr ⟨hj p h',(mem_product.mp (mem_product.mp (hs h')).2).2⟩⟩
      refine (Nat.cast_le.mpr (card_le_card hh)).trans_eq ?_
      rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have ht := step_count h
  have hv := vert_count h
  calc
    _ ≤ ((steps n).card*((B.card:ℝ)*(verts n).card))*Y^30 := by gcongr
    _ ≤ (2400*radius n*(3*(K n/Y^30)*(12*K n)))*Y^30 := by gcongr
    _ = _ := by field_simp; ring

def factor (first neg : Bool) (p : Triple) : ℤ :=
  let k := if first then p.2.1 else p.2.2
  if neg then -k else k

def shift (first neg : Bool) (p : Triple) := factor first neg p * p.1

theorem factor_inj (first neg : Bool) {p q : Triple} (h₁ : p.1 = q.1)
    (h₂ : factor first neg p = factor first neg q)
    (h₃ : (if first then p.2.2 else p.2.1) = (if first then q.2.2 else q.2.1)) :
    p = q := by
  cases first <;> cases neg <;> simp [factor] at h₂ h₃ <;>
    exact Prod.ext h₁ (Prod.ext (by assumption) (by assumption))

set_option maxRecDepth 4000 in
theorem rare_list (h : Region n Y) (hf : Input n f) (first neg : Bool) :
    Rare n Y 12000000 (fun p => shift first neg p ≠ 0 ∧ Over n f Y (shift first neg p)) := by
  intro S hs hp
  have hy := h.pos
  have hK : 0 < K n := by linarith only [h.k]
  have hm : Set.MapsTo (shift first neg) S (bad_shifts n f Y) :=
    fun p h' => @over_mem n Y f (shift first neg p) hy (And.right (hp p h'))
  have hj (s : ℤ) (hs' : s ∈ bad_shifts n f Y) :
      ((S.filter fun p => shift first neg p = s).card:ℝ) ≤ 2*Y*(12*K n) := by
    let T := S.filter fun p => shift first neg p = s
    by_cases ht : T.Nonempty
    · obtain ⟨z,hz⟩ := ht
      have h0 : s ≠ 0 := by rw [← (mem_filter.mp hz).2]; exact (hp _ (mem_filter.mp hz).1).1
      let g := fun p : Triple => (p.1, if first then p.2.2 else p.2.1)
      have he (p : Triple) (hh : p ∈ T) : factor first neg p * p.1 = s := (mem_filter.mp hh).2
      have hg : Set.MapsTo g T (↑(signedFactors s ×ˢ verts n : Finset (ℤ × ℤ))) := by
        intro p h'
        have hh := mem_product.mp (mem_product.mp (hs (mem_filter.mp h').1)).2
        refine mem_product.mpr ⟨mem_signed ?_ h0,?_⟩
        · rw [← he p h']
          exact dvd_mul_left _ _
        · change (if first then p.2.2 else p.2.1) ∈ verts n
          split <;> tauto
      have hi : Set.InjOn g (T:Set Triple) := by
        intro p ha q hb h'
        have h₁ : p.1 = q.1 := congrArg (fun z : ℤ × ℤ => z.1) h'
        refine factor_inj first neg h₁ ?_ (congrArg (fun z : ℤ × ℤ => z.2) h')
        have hx := he q hb
        rw [← h₁] at hx
        have hn : p.1 ≠ 0 := fun hh => h0 (by rw [← he p ha,hh,mul_zero])
        exact mul_right_cancel₀ hn ((he p ha).trans hx.symm)
      have hh := mem_Icc.mp (mem_filter.mp hs').1
      refine (Nat.cast_le.mpr (card_le_card_of_injOn g hg hi)).trans ?_
      rw [card_product,Nat.cast_mul]
      exact mul_le_mul (signed_bound h.cap h0 (by omega)) (vert_count h)
        (Nat.cast_nonneg _) (by positivity)
    · change (T.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
      positivity
  have h1 := fiber_bound (X:=2*Y*(12*K n)) hm hj
  have h2 := bad_count h.hn hy hf
  have h3 : Y^31 ≤ Y^36 := pow_le_pow_right₀ h.one (by decide)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Y^30)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ (bad_shifts n f Y).card*K n by positivity),
    mul_le_mul_of_nonneg_right h2 hK.le,congrArg (K n*·) (scale_product n h.hn)]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryPruning -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! The same full-box pruning applies to triples (t,k,j) and to triples (t,d,k). -/

open Classical
variable {n : ℕ} {Y : ℝ} {a b c w : ℤ → ℂ} {S : Finset Triple}

structure Usable (n : ℕ) (Y : ℝ) (a b c w : ℤ → ℂ) (p : Triple) : Prop where
  t : p.1 ≠ 0
  k : K n/Y^30 ≤ |(p.2.1:ℝ)|
  j : K n/Y^30 ≤ |(p.2.2:ℝ)|
  first : ¬ Over n a Y (p.2.1*p.1)
  second : ¬ Over n b Y (-p.2.2*p.1)
  third : ¬ Over n c Y (p.2.1*p.1)
  fourth : ¬ Over n w Y (p.2.2*p.1)

theorem vertex_ne (h : Region n Y) {k : ℤ} (hk : K n/Y^30 ≤ |(k:ℝ)|) : k ≠ 0 := by
  have hy := h.pos
  have hK : 0 < K n := by linarith only [h.k]
  intro he
  rw [he,Int.cast_zero,abs_zero] at hk
  exact (by positivity : 0 < K n/Y^30).not_ge hk

set_option maxRecDepth 4000 in
theorem unusable_rare (h : Region n Y) (ha : Input n a) (hb : Input n b)
    (hc : Input n c) (hw : Input n w) :
    Rare n Y (144+86400+86400+12000000+12000000+12000000+12000000)
      (fun p => ¬Usable n Y a b c w p) := by
  have h1 := ((rare_zero h).union (rare_vertex h true)).union (rare_vertex h false)
  have h2 := (h1.union (rare_list h ha true false)).union (rare_list h hb false true)
  have h3 := (h2.union (rare_list h hc true false)).union (rare_list h hw false false)
  intro S hs hp
  apply h3 S hs
  intro p hj
  by_cases ht : p.1 = 0
  · exact .inl (.inl (.inl (.inl (.inl (.inl ht)))))
  by_cases hk : K n/Y^30 ≤ |(p.2.1:ℝ)|
  swap
  · exact .inl (.inl (.inl (.inl (.inl (.inr (lt_of_not_ge hk))))))
  by_cases hj' : K n/Y^30 ≤ |(p.2.2:ℝ)|
  swap
  · exact .inl (.inl (.inl (.inl (.inr (lt_of_not_ge hj')))))
  have hx := mul_ne_zero (vertex_ne h hk) ht
  have hy := mul_ne_zero (vertex_ne h hj') ht
  have hy' := mul_ne_zero (neg_ne_zero.mpr (vertex_ne h hj')) ht
  by_cases hA : Over n a Y (p.2.1*p.1)
  · exact .inl (.inl (.inl (.inr ⟨hx,hA⟩)))
  by_cases hB : Over n b Y (-p.2.2*p.1)
  · exact .inl (.inl (.inr ⟨hy',hB⟩))
  by_cases hC : Over n c Y (p.2.1*p.1)
  · exact .inl (.inr ⟨hx,hC⟩)
  by_cases hW : Over n w Y (p.2.2*p.1)
  · exact .inr ⟨hy,hW⟩
  exact (hp p hj ⟨ht,hk,hj',hA,hB,hC,hW⟩).elim

theorem prune_arith {L A B C : ℝ} (hy : 10^40 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : C ≤ 10^9) (hl : 0 ≤ L) (hh : L ≤ Y^20*(A+B)) (h : B*Y^30 ≤ C*L) :
    L ≤ Y^21*A := by
  have h1 : 1 ≤ Y := by linarith
  have h2 : 2*10^9*Y^20 ≤ Y^30 := by
    refine le_trans (b:=Y*Y^20) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have h3 : 2*Y^20 ≤ Y^21 := by
    rw [show Y^21 = Y*Y^20 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [h,hh,mul_le_mul_of_nonneg_right hc hl,
    mul_le_mul_of_nonneg_right h2 hb,mul_le_mul_of_nonneg_right h3 ha]

theorem prune (h : Region n Y) (ha : Input n a) (hb : Input n b)
    (hc : Input n c) (hw : Input n w) (hs : S ⊆ triples n)
    (hm : K n^2*radius n ≤ Y^20*S.card) :
    ∃ T ⊆ S, K n^2*radius n ≤ Y^21*T.card ∧ ∀ p ∈ T, Usable n Y a b c w p := by
  let P := Usable n Y a b c w
  let T := S.filter P
  let B := S.filter fun p => ¬P p
  have he : (T.card:ℝ)+B.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) P
  have hh := unusable_rare h ha hb hc hw B ((filter_subset _ _).trans hs)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [mul_assoc] at hh
  have hr : 0 < radius n := by linarith only [h.r]
  refine ⟨T,filter_subset _ _,?_,fun _ ht => (mem_filter.mp ht).2⟩
  rw [← he] at hm
  exact prune_arith h.large (by positivity) (by positivity) (by norm_num) (by positivity) hm hh


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryCodes -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! A single four-tuple of list indices works for a dense set of triples. -/

open Classical
variable {n : ℕ} {Y : ℝ} {a b c w : ℤ → ℂ} {S : Finset Triple}

abbrev Code := ℕ × ℕ × ℕ × ℕ
def ranks (Y : ℝ) := range ⌊Y^60⌋₊
def codes (Y : ℝ) := ranks Y ×ˢ ranks Y ×ˢ ranks Y ×ˢ ranks Y

def readPeak (n : ℕ) (f : ℤ → ℂ) (Y : ℝ) (i : ℕ) (s : ℤ) :=
  readIndex (hits n f (Y^12) s) i

theorem read_hit {f : ℤ → ℂ} {s : ℤ} {z : ℂ} (ho : ¬ Over n f Y s)
    (hz : Hit n f (Y^12) s z) :
    ∃ i ∈ ranks Y, readPeak n f Y i s = z :=
  has_index (mem_hits.mpr hz) (le_of_not_gt ho)

theorem codes_size (hy : 1 ≤ Y) : (codes Y).Nonempty ∧ ((codes Y).card:ℝ) ≤ Y^240 := by
  have h : (ranks Y).Nonempty := nonempty_range_iff.mpr (Nat.floor_pos.mpr (one_le_pow₀ hy)).ne'
  refine ⟨h.product (h.product (h.product h)),?_⟩
  simp only [codes,ranks,card_product,card_range,Nat.cast_mul]
  have hl := Nat.floor_le (by positivity : 0 ≤ Y^60)
  calc
    _ ≤ Y^60*(Y^60*(Y^60*Y^60)) := by gcongr
    _ = _ := by ring

theorem take_rows (h : Region n Y) (hs : S ⊆ triples n)
    (hm : K n^2*radius n ≤ Y^261*S.card) :
    ∃ T ⊆ steps n, 2*radius n ≤ Y^263*T.card ∧
      ∀ t ∈ T, K n^2 ≤ Y^262*(row S (verts n ×ˢ verts n) t).card := by
  have hy := h.pos
  have hk : 0 < K n := by linarith only [h.k]
  have hr : 0 < radius n := by linarith only [h.r]
  have ha : 2*((steps n).card:ℝ) ≤ Y*radius n := by
    linarith only [step_count h,
      mul_le_mul_of_nonneg_right (show 4800 ≤ Y by linarith only [h.large]) hr.le]
  have hb : 2*((verts n ×ˢ verts n).card:ℝ) ≤ Y*K n^2 := by
    rw [card_product,Nat.cast_mul,← sq]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (vert_count h) 2,
      mul_le_mul_of_nonneg_right (show 288 ≤ Y by linarith only [h.large]) (sq_nonneg (K n))]
  rw [mul_comm (K n^2)] at hm
  obtain ⟨T,hT,h1,h2⟩ := select_rows (A:=steps n) (B:=verts n ×ˢ verts n)
    hs hr (by positivity) (by positivity) hy ha hb hm
  rw [← pow_succ'] at h1
  refine ⟨T,hT,?_,fun t ht => ?_⟩
  · have he : 2 ≤ Y := by linarith only [h.big]
    refine (mul_le_mul (le_refl (2:ℝ)) h1 hr.le (by norm_num)).trans ?_
    rw [show (263:ℕ)=261+1+1 by decide,pow_succ' Y (261+1),mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  · rw [show Y^262 = Y*Y^261 by ring]
    exact h2 t ht

theorem uniform (h : Region n Y) (ha : Input n a) (hb : Input n b)
    (hc : Input n c) (hw : Input n w) (hs : S ⊆ triples n)
    (hm : K n^2*radius n ≤ Y^20*S.card)
    (P : Code → Triple → Prop)
    (choose : ∀ p ∈ S, Usable n Y a b c w p → ∃ j ∈ codes Y, P j p) :
    ∃ i : Code, ∃ T ⊆ steps n, 2*radius n ≤ Y^263*T.card ∧
      ∀ t ∈ T, ∃ E ⊆ verts n ×ˢ verts n, K n^2 ≤ Y^262*E.card ∧
        ∀ e ∈ E, P i (t,e) := by
  obtain ⟨A,hA,h1,h2⟩ := prune h ha hb hc hw hs hm
  obtain ⟨i,_,B,hB,h3,h4⟩ := fix_choice A (codes Y) (codes_size h.one).1
    (fun p j => P j p) (fun p hp => choose p (hA hp) (h2 p hp))
  have hh : K n^2*radius n ≤ Y^261*B.card := by
    have he := h3.trans (mul_le_mul_of_nonneg_right (codes_size h.one).2 (Nat.cast_nonneg _))
    refine h1.trans ((mul_le_mul_of_nonneg_left he (by have := h.pos; positivity)).trans_eq ?_)
    ring
  obtain ⟨T,hT,h5,h6⟩ := take_rows h (hB.trans (hA.trans hs)) hh
  exact ⟨i,T,hT,h5,fun t ht => ⟨row B (verts n ×ˢ verts n) t,fun _ hp => (mem_row.mp hp).1,h6 t ht,
    fun e he => h4 (t,e) (mem_row.mp he).2⟩⟩

theorem take_columns (h : Region n Y) {E : Finset Pair} (hs : E ⊆ verts n ×ˢ verts n)
    (hm : K n^2 ≤ Y^262*E.card) :
    ∃ D ⊆ verts n, K n ≤ Y^263*D.card ∧
      ∀ d ∈ D, K n ≤ Y^263*(row E (verts n) d).card := by
  have hy := h.pos
  have hk : 0 < K n := by linarith only [h.k]
  have hb : 2*((verts n).card:ℝ) ≤ Y*K n := by
    linarith only [vert_count h,
      mul_le_mul_of_nonneg_right (show 24 ≤ Y by linarith only [h.big]) hk.le]
  rw [sq] at hm
  rw [show Y^263 = Y*Y^262 by ring]
  exact select_rows hs hk hk (by positivity) hy hb hb hm


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryPairs -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Simultaneous differencing for four families of ambiguity peaks. -/

variable {n : ℕ} {Y : ℝ} {ι : Type} {I : Finset ι} {f : ℤ → ℂ}

structure Family (ι : Type) where
  f : ℤ → ℂ
  s : ι → ℤ
  z : ι → ℂ

namespace Family

def test (A : Family ι) (n : ℕ) : Test ι :=
  ⟨ℤ,side (6*n),fun i => atom A.f (A.s i) (A.z i),atom A.f 0 1⟩

def Fits (A : Family ι) (n : ℕ) (Y : ℝ) (I : Finset ι) : Prop :=
  Input n A.f ∧ ∀ i ∈ I, Hit n A.f Y (A.s i) (A.z i)

def Paired (A : Family ι) (n : ℕ) (Y : ℝ) (p : ι × ι) : Prop :=
  Hit n A.f (Y^12) (A.s p.1 - A.s p.2) (A.z p.1 / A.z p.2)

variable {A B C D : Family ι}

theorem dot_diag {s : ℤ} {z : ℂ} (hf : Input n f) (hs : s ∈ side (4*n)) (hz : ‖z‖ = 1) :
    ‖dot (side (6*n)) (atom f s z) (atom f s z)‖ ≤ 5*n := by
  rw [dot_atom hf hs hz hz,pairAmp,sub_self,div_self (norm_ne_zero_iff.mp (by rw [hz]; norm_num))]
  have he : amb (2*n) f 0 1 = (size (2*n) f:ℂ) := by
    simp [amb,freq,diff,size,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold size; positivity)]
  exact hf.2

theorem Fits.mass (h : A.Fits n Y I) : (A.test n).mass ≤ 5*n :=
  dot_diag h.1 (mem_Icc.mpr (by omega)) norm_one

theorem Fits.response (hn : 0 < n) (h : A.Fits n Y I) {i : ι} (hi : i ∈ I) :
    (n:ℝ)/Y ≤ (A.test n).response i := by
  obtain ⟨_,hz,hp⟩ := h.2 i hi
  change _ ≤ ‖dot (side (6*n)) (atom A.f (A.s i) (A.z i)) (atom A.f 0 1)‖
  rw [dot_atom h.1 (mem_Icc.mpr (by omega)) (grid_unit (by omega) hz) norm_one,
    pairAmp,sub_zero,div_one]
  exact hp

theorem Fits.bound (hn : 0 < n) (h : A.Fits n Y I) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    (A.test n).cross i j ≤ 5*n := by
  have hh (i : ι) (hi : i ∈ I) : (A.test n).cross i i ≤ 5*n :=
    dot_diag h.1 (h.2 i hi).1 (grid_unit (by omega) (h.2 i hi).2.1)
  have hq : (A.test n).cross i j ^ 2 ≤ (5*(n:ℝ))^2 := by
    rw [sq (5*(n:ℝ))]
    exact (dot_cs _ _ _).trans
      (mul_le_mul (hh i hi) (hh j hj) (norm_nonneg _) (by positivity))
  exact le_of_sq_le_sq hq (by positivity)

theorem Fits.pair (hn : 0 < n) (hy : 0 < Y) (h : A.Fits n Y I)
    {p : ι × ι} (hp : p ∈ I ×ˢ I) (hh : (n:ℝ)/Y^12 ≤ (A.test n).cross p.1 p.2) :
    A.Paired n Y p := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨_,hz,_⟩ := h.2 _ hi
  obtain ⟨hs,hw,_⟩ := h.2 _ hj
  refine hit_of_amp hn (by positivity) h.1 (grid_ratio hn hz hw) ?_
  change _ ≤ ‖dot (side (6*n)) (atom A.f (A.s p.1) (A.z p.1))
    (atom A.f (A.s p.2) (A.z p.2))‖ at hh
  rw [dot_atom h.1 hs (grid_unit (by omega) hz) (grid_unit (by omega) hw)] at hh
  exact hh

theorem force_one {N x a b c : ℝ} (hy : 20000 ≤ Y) (hn : 0 < N)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ 5*N) (hb' : b ≤ 5*N) (hc' : c ≤ 5*N)
    (h : N^4/Y^10 ≤ x*a*(b*c)) : N/Y^12 ≤ x := by
  have hy' : 0 < Y := by linarith
  have hu : N^4/Y^10 ≤ x*(5*N)*(5*N*(5*N)) := h.trans (by gcongr)
  have h1 : 125 ≤ Y^2 := by nlinarith only [hy]
  field_simp at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x*Y^10)]

theorem paired (hn : 0 < n) (hy : 20000 ≤ Y)
    (ha : A.Fits n Y I) (hb : B.Fits n Y I) (hc : C.Fits n Y I) (hd : D.Fits n Y I) :
    ∃ J ⊆ I ×ˢ I, (I.card:ℝ)^2 ≤ Y^10*J.card ∧ ∀ p ∈ J,
      A.Paired n Y p ∧ B.Paired n Y p ∧ C.Paired n Y p ∧ D.Paired n Y p := by
  let T := ((A.test n).prod (B.test n)).prod ((C.test n).prod (D.test n))
  have hy' : 0 < Y := by linarith
  have h0 : 0 < (n:ℝ) := by positivity
  have h1 : T.mass ≤ (5*(n:ℝ))^4 := by
    simp only [T,Test.mass_prod,show (4:ℕ)=2*2 by decide,pow_mul,sq]
    exact mul_le_mul
      (mul_le_mul ha.mass hb.mass (norm_nonneg _) (by positivity))
      (mul_le_mul hc.mass hd.mass (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have h2 (i : ι) (hi : i ∈ I) : ((n:ℝ)/Y)^4 ≤ T.response i := by
    simp only [T,Test.response_prod,show (4:ℕ)=2*2 by decide,pow_mul,sq]
    exact mul_le_mul
      (mul_le_mul (ha.response hn hi) (hb.response hn hi) (by positivity) (norm_nonneg _))
      (mul_le_mul (hc.response hn hi) (hd.response hn hi) (by positivity) (norm_nonneg _))
      (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) : T.cross i j ≤ (5*(n:ℝ))^4 := by
    simp only [T,Test.cross_prod,show (4:ℕ)=2*2 by decide,pow_mul,sq]
    exact mul_le_mul
      (mul_le_mul (ha.bound hn hi hj) (hb.bound hn hi hj) (norm_nonneg _) (by positivity))
      (mul_le_mul (hc.bound hn hi hj) (hd.bound hn hi hj) (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  obtain ⟨J,hJ,hm,h⟩ := Test.plentiful T h0 hy h1 h2 h3
  refine ⟨J,hJ,hm,fun p hp => ?_⟩
  have he := h p hp
  simp only [T,Test.cross_prod] at he
  have hij := hJ hp
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have a := ha.bound hn hi hj
  have b := hb.bound hn hi hj
  have c := hc.bound hn hi hj
  have d := hd.bound hn hi hj
  refine ⟨ha.pair hn hy' hij ?_,hb.pair hn hy' hij ?_,hc.pair hn hy' hij ?_,hd.pair hn hy' hij ?_⟩
  · exact force_one hy h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) b c d he
  · exact force_one hy h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) a c d
      (he.trans_eq (by simp only [Test.cross]; ring))
  · exact force_one hy h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) d a b
      (he.trans_eq (by simp only [Test.cross]; ring))
  · exact force_one hy h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) c a b
      (he.trans_eq (by simp only [Test.cross]; ring))

end Family


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryDifferences -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Q6. Compare two indices of the same progression and retain the actual differenced peaks. -/

open Classical
variable {n : ℕ} {W : ℝ} {a c : Vec n} {t : ℤ}

structure RowData where
  I : Finset ℤ
  x : ℤ → ℂ
  z : ℤ → ℂ
deriving Inhabited

namespace RowData

variable {R : RowData}

def A (R : RowData) (k : ℤ) := turn (R.x k) + turn (R.z k)
def B (R : RowData) (k : ℤ) := turn (R.x k) - turn (R.z k)

structure Good (R : RowData) (a c : Vec n) (W : ℝ) (t : ℤ) : Prop where
  many : K n / W ≤ R.I.card
  peaks : ∀ k ∈ R.I, k ∈ ks n ∧ k*t ≠ 0 ∧
    Hit n (signal a) W (k*t) (R.x k) ∧ Hit n (signal c) W (k*t) (R.z k)
  fit : ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ W ∧ ∃ θ T : ℝ, ∀ k ∈ R.I,
      NearZ (m*R.B k-k*θ) (W/n) ∧ NearZ (k*R.A k-T) (W*K n/n)

structure Edge (R : RowData) (a c : Vec n) (W : ℝ) (t d k : ℤ) : Prop where
  left : k ∈ R.I
  right : k+d ∈ R.I
  first : Hit n (signal a) (W^12) (d*t) (R.x (k+d) / R.x k)
  third : Hit n (signal c) (W^12) (d*t) (R.z (k+d) / R.z k)

theorem pairs (h : Region n W) (ha : Small a) (hc : Small c) (hg : R.Good a c W t) :
    ∃ E ⊆ verts n ×ˢ verts n, K n^2 ≤ W^12*E.card ∧ ∀ e ∈ E, R.Edge a c W t e.1 e.2 := by
  let F : Family ℤ := ⟨signal a,fun i => i*t,R.x⟩
  let G : Family ℤ := ⟨signal c,fun i => i*t,R.z⟩
  have hF : F.Fits n W R.I := ⟨input_signal ha,fun i hi => (hg.peaks i hi).2.2.1⟩
  have hG : G.Fits n W R.I := ⟨input_signal hc,fun i hi => (hg.peaks i hi).2.2.2⟩
  obtain ⟨J,hJ,hc',hh⟩ := Family.paired h.hn h.big hF hG hF hG
  let f := fun p : Pair => (p.1-p.2,p.2)
  have hinj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h'
    simp only [f,Prod.mk.injEq] at h' ⊢
    omega
  refine ⟨J.image f,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp (hJ hp)
    exact mem_product.mpr ⟨sub_verts h (hg.peaks _ hi).1 (hg.peaks _ hj).1,
      ks_verts h (hg.peaks _ hj).1⟩
  · rw [card_image_of_injective _ hinj]
    have hw := h.pos
    have hx := (div_le_iff₀ hw).mp hg.many
    have hk : 0 ≤ K n := by linarith only [h.k]
    linarith only [pow_le_pow_left₀ hk hx 2,mul_le_mul_of_nonneg_left hc' (sq_nonneg W)]
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp (hJ hp)
    change R.Edge a c W t (p.1-p.2) p.2
    refine ⟨hj,by rwa [add_sub_cancel],?_,?_⟩
    · rw [add_sub_cancel,sub_mul]
      exact (hh p hp).1
    · rw [add_sub_cancel,sub_mul]
      exact (hh p hp).2.1

theorem eq_mod {x y : ℝ} (hx : NearZ x 0) (hy : NearZ y 0) : NearZ (x+y) 0 := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [abs_nonpos_iff,sub_eq_zero] at ha hb
  exact ⟨a+b,by simp [ha,hb]⟩

theorem Edge.relation {d k : ℤ} (hn : 0 < n) (hg : R.Good a c W t) (he : R.Edge a c W t d k) :
    NearZ (R.A (k+d)-R.A k-(turn (R.x (k+d)/R.x k)+turn (R.z (k+d)/R.z k))) 0 := by
  obtain ⟨_,_,ha,hc⟩ := hg.peaks _ he.left
  obtain ⟨_,_,hb,hd⟩ := hg.peaks _ he.right
  have h := eq_mod (turn_ratio hn hb.2.1 ha.2.1) (turn_ratio hn hd.2.1 hc.2.1)
  convert h using 1
  unfold A
  ring

end RowData


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryGraph -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Recover a dense graph with one fixed pair of frequencies at every vertex. -/

open Classical
open scoped RealInnerProductSpace
variable {n : ℕ} {Y L : ℝ} {a b c : Vec n} {w : ℤ → ℂ} {S : Finset Triple}

def Joined (a b c : Vec n) (w : ℤ → ℂ) (Y : ℝ) (p : Triple) : Prop :=
  let t := p.1
  let k := p.2.1
  let j := p.2.2
  k ∈ ks n ∧ j ∈ ks n ∧
  ∃ x y z u : ℂ, Hit n (signal a) (Y^12) (k*t) x ∧ Hit n (signal b) (Y^12) (-j*t) y ∧
    Hit n (signal c) (Y^12) (k*t) z ∧ Hit n w (Y^12) (j*t) u ∧
    Coupling.Align (k,j) (turn x) (turn y) (turn z) (-turn u) (2*Y*K n/n)

def GraphEdge (a c : Vec n) (L : ℝ) (t : ℤ) (x y z u : ℤ → ℂ) (e : Pair) : Prop :=
  let k := e.1
  let j := e.2
  k ∈ ks n ∧ j ∈ ks n ∧ K n/L ≤ |(k:ℝ)| ∧ k*t ≠ 0 ∧
  Hit n (signal a) (L^1000) (k*t) (x k) ∧ Hit n (signal c) (L^1000) (k*t) (z k) ∧
  Coupling.Align e (turn (x k)) (turn (y j)) (turn (z k)) (-turn (u j)) (L*K n/n)

theorem Hit.weaken {s : ℤ} {f : ℤ → ℂ} {z : ℂ} (hh : Hit n f Y s z)
    (hy : 0 < Y) (hl : Y ≤ L) : Hit n f L s z :=
  ⟨hh.1,hh.2.1,(div_le_div_of_nonneg_left (by positivity) hy hl).trans hh.2.2⟩

theorem grow (h : Region n Y) (hl : Y^1000 ≤ L) :
    Y^12 ≤ L^1000 ∧ Y^30 ≤ L ∧ 2*Y*K n/n ≤ L*K n/n ∧ Y^263 ≤ L := by
  have hi : Y^263 ≤ L := (pow_le_pow_right₀ h.one (by decide : 263 ≤ (1000:ℕ))).trans hl
  have h₂ : Y^30 ≤ L := (pow_le_pow_right₀ h.one (by decide : 30 ≤ (263:ℕ))).trans hi
  have h₃ : 2*Y ≤ L := by
    have h' := (pow_le_pow_right₀ h.one (by decide : 2 ≤ (30:ℕ))).trans h₂
    linarith only [h',mul_le_mul_of_nonneg_right (show 2 ≤ Y by linarith only [h.big]) h.pos.le]
  have hL := (one_le_pow₀ h.one).trans hl
  have hk : 0 < K n := by linarith only [h.k]
  exact ⟨((pow_le_pow_right₀ h.one (by decide : 12 ≤ (30:ℕ))).trans h₂).trans
    (le_self_pow₀ hL (by decide)),h₂,div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ hk.le) (by positivity),hi⟩

theorem graphs (h : Region n Y) (hl : Y^1000 ≤ L)
    (ha : Small a) (hb : Small b) (hc : Small c) (hw : Input n w)
    (hs : S ⊆ triples n) (hm : K n^2*radius n ≤ Y^20*S.card)
    (hj : ∀ p ∈ S, Joined a b c w Y p) :
    ∃ T ⊆ steps n, 2*radius n ≤ L*T.card ∧ ∀ t ∈ T,
      ∃ x y z u : ℤ → ℂ, ∃ E : Finset Pair, K n^2 / L ≤ E.card ∧
        ∀ e ∈ E, GraphEdge a c L t x y z u e := by
  let X := fun (i : Code) (t k : ℤ) => readPeak n (signal a) Y i.1 (k*t)
  let B := fun (i : Code) (t j : ℤ) => readPeak n (signal b) Y i.2.1 (-j*t)
  let Z := fun (i : Code) (t k : ℤ) => readPeak n (signal c) Y i.2.2.1 (k*t)
  let U := fun (i : Code) (t j : ℤ) => readPeak n w Y i.2.2.2 (j*t)
  let P := fun (i : Code) (p : Triple) =>
    GraphEdge a c L p.1 (X i p.1) (B i p.1) (Z i p.1) (U i p.1) p.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := grow h hl
  have hy := h.pos
  have hk : 0 < K n := by linarith only [h.k]
  have he (p : Triple) (hp : p ∈ S) (hu : Usable n Y (signal a) (signal b) (signal c) w p) :
      ∃ j ∈ codes Y, P j p := by
    obtain ⟨hk',hj',x,y,z,u,hx,hy',hz,hw',ha'⟩ := hj p hp
    obtain ⟨i,hi,hix⟩ := read_hit hu.first hx
    obtain ⟨j,hj,hjy⟩ := read_hit hu.second hy'
    obtain ⟨k,hk'',hkz⟩ := read_hit hu.third hz
    obtain ⟨l,hl',hlu⟩ := read_hit hu.fourth hw'
    refine ⟨(i,j,k,l),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,mem_product.mpr ⟨hk'',hl'⟩⟩⟩,?_⟩
    simp only [P,GraphEdge,X,B,Z,U,hix,hjy,hkz,hlu]
    exact ⟨hk',hj',(div_le_div_of_nonneg_left hk.le (by positivity) h₂).trans hu.k,
      mul_ne_zero (vertex_ne h hu.k) hu.t,hx.weaken (by positivity) h₁,
      hz.weaken (by positivity) h₁,ha'.1.mono h₃,ha'.2.mono h₃⟩
  obtain ⟨i,T,hT,hsize,hG⟩ :=
    uniform h (input_signal ha) (input_signal hb) (input_signal hc) hw hs hm P he
  refine ⟨T,hT,hsize.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)),fun t ht => ?_⟩
  obtain ⟨E,_,hE,hP⟩ := hG t ht
  refine ⟨X i t,B i t,Z i t,U i t,E,?_,hP⟩
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hl),mul_comm]
  exact hE.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h.one
    (by decide : 262 ≤ (263:ℕ))).trans h₄) (Nat.cast_nonneg _))


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryHorizontal -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Q5. Difference the alignments with a genuinely fixed fourth reference. -/

open Classical Coupling
variable {n : ℕ} {Y τ : ℝ} {a b c : Vec n} {w : ℤ → ℝ}

abbrev Stem := Pair × Pair × ℤ

def point (v : Stem) (i : ℤ) : Coupling.Tuple := (v.1,v.2.1,(i,v.2.2))

def σ₁ (v : Stem) (i : ℤ) := (label v.1 (i,v.2.2)).x
def σ₂ (v : Stem) (i : ℤ) := (label v.1 (i,v.2.2)).y
def σ₃ (v : Stem) (i : ℤ) := (label v.1 (i,v.2.2)).u
def σ₄ (v : Stem) (i : ℤ) := (label v.1 (v.2.1+(i,v.2.2))).v
def refShift (v : Stem) := (label v.1 v.2.1).v

def Ready (a b c : Vec n) (w : ℤ → ℝ) (Y : ℝ) (v : Stem) (i : ℤ) (u : ℂ) :=
  ∃ p q r s : ℂ,
    Hit n (signal a) Y (σ₁ v i) p ∧ Hit n (signal b) Y (σ₂ v i) q ∧
    Hit n (signal c) Y (σ₃ v i) r ∧ Hit n (fun x => (w x:ℂ)) Y (σ₄ v i) s ∧
    Align v.1 (turn p) (turn q) (turn r) (turn u-turn s) (Y*K n/n)

theorem ready {v : Stem} {i : ℤ} (h : Good a b c w τ Y (point v i)) :
    ∃ u ∈ tops n w (refShift v) τ, Ready a b c w Y v i u := by
  obtain ⟨p,q,r,s,u,hp,hq,hr,hs,hu,hx,hy,hz,hw,_,hh⟩ := h.witnesses
  have hb : side n ⊆ side (4*n) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  refine ⟨u,hu,p,q,r,s,⟨hb h.x,hp,?_⟩,⟨hb h.y,hq,?_⟩,⟨hb h.third,hr,?_⟩,
    ⟨h.fourth,(mem_filter.mp hs).1,hw⟩,hh⟩
  · rw [signal_amb]; exact hx
  · rw [signal_amb]; exact hy
  · rw [signal_amb]; exact hz

theorem align_diff {z : Pair} {p q r s p' q' r' s' u E : ℝ}
    {x y v w : ℝ} (h : Align z p q r (u-s) E) (h' : Align z p' q' r' (u-s') E)
    (ha : NearZ (p-p'-x) 0) (hb : NearZ (q-q'-y) 0)
    (hc : NearZ (r-r'-v) 0) (hd : NearZ (s-s'-w) 0) :
    Align z x y v (-w) (E+E) := by
  have h₁ := (h.1.sub h'.1).sub (Lattice.near_int (Lattice.near_add ha hc) z.1)
  have h₂ := Lattice.near_add h₁ (Lattice.near_int (Lattice.near_add hd hb) z.2)
  have h₃ := (h.2.sub h'.2).sub (Lattice.near_int (ha.sub hc) z.2)
  have h₄ := h₃.sub (Lattice.near_int (hb.sub hd) z.1)
  constructor
  · convert h₂ using 1 <;> ring
  · convert h₄ using 1 <;> ring

variable {v : Stem} {i j : ℤ}

theorem slope_ks (h : Region n Y) {z : Pair} (hz : z ∈ slopes n) :
    z.1 ∈ ks n ∧ z.2 ∈ ks n := by
  have hk : 0 < K n := by linarith only [h.k]
  have ht := (mem_filter.mp hz).2.2.2.2
  unfold lengthSq at ht
  constructor
  · apply mem_side_floor
    nlinarith only [ht,sq_nonneg (z.2:ℝ),sq_abs (z.1:ℝ),abs_nonneg (z.1:ℝ),hk]
  · apply mem_side_floor
    nlinarith only [ht,sq_nonneg (z.1:ℝ),sq_abs (z.2:ℝ),abs_nonneg (z.2:ℝ),hk]

theorem horizontal (h : Region n Y) (hs : v.1 ∈ slopes n)
    {p q r s : ℤ → ℂ} {u : ℂ}
    (hh : ∀ l ∈ ({i,j}:Finset ℤ),
      Hit n (signal a) Y (σ₁ v l) (p l) ∧ Hit n (signal b) Y (σ₂ v l) (q l) ∧
      Hit n (signal c) Y (σ₃ v l) (r l) ∧ Hit n (fun x => (w x:ℂ)) Y (σ₄ v l) (s l) ∧
      Align v.1 (turn (p l)) (turn (q l)) (turn (r l)) (turn u-turn (s l)) (Y*K n/n))
    (h₁ : Hit n (signal a) (Y^12) (σ₁ v i-σ₁ v j) (p i/p j))
    (h₂ : Hit n (signal b) (Y^12) (σ₂ v i-σ₂ v j) (q i/q j))
    (h₃ : Hit n (signal c) (Y^12) (σ₃ v i-σ₃ v j) (r i/r j))
    (h₄ : Hit n (fun x => (w x:ℂ)) (Y^12) (σ₄ v i-σ₄ v j) (s i/s j)) :
    Joined a b c (fun x => (w x:ℂ)) Y (i-j,v.1) := by
  obtain ⟨hi,hj⟩ := slope_ks h hs
  obtain ⟨hx,hy,hz,hw,ha⟩ := hh i (by simp)
  obtain ⟨hx',hy',hz',hw',hb⟩ := hh j (by simp)
  refine ⟨hi,hj,p i/p j,q i/q j,r i/r j,s i/s j,?_,?_,?_,?_,?_⟩
  · rw [← show σ₁ v i-σ₁ v j = v.1.1*(i-j) by simp [σ₁,label,Label.x]; ring]
    exact h₁
  · rw [← show σ₂ v i-σ₂ v j = -v.1.2*(i-j) by simp [σ₂,label,Label.y]; ring]
    exact h₂
  · rw [← show σ₃ v i-σ₃ v j = v.1.1*(i-j) by simp [σ₃,label,Label.u]; ring]
    exact h₃
  · rw [← show σ₄ v i-σ₄ v j = v.1.2*(i-j) by simp [σ₄,label,Label.v]; ring]
    exact h₄
  · rw [show 2*Y*K n/n = Y*K n/n + Y*K n/n by ring]
    exact align_diff ha hb (turn_ratio h.hn hx.2.1 hx'.2.1)
      (turn_ratio h.hn hy.2.1 hy'.2.1) (turn_ratio h.hn hz.2.1 hz'.2.1)
      (turn_ratio h.hn hw.2.1 hw'.2.1)


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryStem -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Parameter boxes and multiplicities in the passage from labelled inputs to differences. -/

open Classical Coupling
variable {n : ℕ} {Y : ℝ} {a b c : Vec n} {w : ℤ → ℝ} {τ : ℝ}

def heights (n : ℕ) := integers (1000*radius n)
def stems (n : ℕ) := (ks n ×ˢ ks n) ×ˢ (heights n ×ˢ heights n) ×ˢ heights n

def splitPoint (p : Coupling.Tuple) : Stem × ℤ :=
  ((p.1,p.2.1,p.2.2.2),p.2.2.1)

theorem height_bound (h : Region n Y) : ((heights n).card:ℝ) ≤ 3000*radius n := by
  refine (int_count (by linarith only [h.r])).trans_eq ?_
  ring

theorem stems_bound (h : Region n Y) :
    2*((stems n).card:ℝ) ≤ Y*(K n^2*radius n^3) := by
  have hk : 0 < K n := by linarith only [h.k]
  have hr : 0 < radius n := by linarith only [h.r]
  simp only [stems,card_product,Nat.cast_mul]
  have h1 := ks_card h.k
  have h2 := height_bound h
  calc
    _ ≤ 2*(5*K n*(5*K n)*(3000*radius n*(3000*radius n)*(3000*radius n))) := by gcongr
    _ = 1350000000000*(K n^2*radius n^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h.large]) (by positivity)

theorem many_stems (h : Region n Y) (hh : Result n a b c w τ Y) :
    ∃ T ⊆ stems n, K n^2*radius n^3 ≤ Y^2*T.card ∧ ∀ v ∈ T,
      v.1 ∈ slopes n ∧ ∃ I ⊆ heights n, radius n ≤ Y^2*I.card ∧
        ∀ i ∈ I, Good a b c w τ Y (point v i) := by
  obtain ⟨_,A,hA,hg⟩ := hh
  let B := A.image splitPoint
  have hy := h.pos
  have hk : 0 < K n := by linarith only [h.k]
  have hr : 0 < radius n := by linarith only [h.r]
  have hb : B ⊆ stems n ×ˢ heights n := by
    intro p hp
    obtain ⟨p,hpa,rfl⟩ := mem_image.mp hp
    have h' := hg p hpa
    have hd := mem_product.mp h'.move
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr (slope_ks h h'.slope),
      mem_product.mpr ⟨h'.base,hd.2⟩⟩,hd.1⟩
  have h1 : (K n^2*radius n^3)*radius n ≤ Y*B.card := by
    have hi : Function.Injective splitPoint := by
      intro p q he
      simpa only [splitPoint,Prod.mk.injEq,Prod.ext_iff,and_assoc,and_left_comm,and_comm] using he
    rw [show B.card=A.card by exact card_image_of_injective _ hi]
    linarith only [(div_le_iff₀ hy).mp hA]
  have h2 : 2*((heights n).card:ℝ) ≤ Y*radius n := by
    linarith only [height_bound h,
      mul_le_mul_of_nonneg_right (show 6000 ≤ Y by linarith only [h.large]) hr.le]
  obtain ⟨T,hT,hm,hi⟩ := select_rows hb (by positivity) hr hy hy (stems_bound h) h2 h1
  refine ⟨T,hT,by rwa [sq Y],?_⟩
  intro v hv
  let I := row B (heights n) v
  have hs : radius n ≤ Y^2*I.card := by rw [sq]; exact hi v hv
  have hg' (i : ℤ) (hh : i ∈ I) : Good a b c w τ Y (point v i) := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_row.mp hh).2
    have hq := congrArg (fun q : Stem × ℤ => point q.1 q.2) he
    exact hq ▸ hg p hp
  have hn : I.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at hs
    exact hr.not_ge hs
  obtain ⟨i,h'⟩ := hn
  exact ⟨(hg' i h').slope,I,fun _ hx => (mem_row.mp hx).1,hs,hg'⟩

theorem step_of_shifts (h : Region n Y) {z : Pair} {t : ℤ} (hz : z ∈ slopes n)
    (hx : z.1*t ∈ side (4*n)) (hy : -z.2*t ∈ side (4*n)) : t ∈ steps n := by
  have hb {k : ℤ} (hh : k*t ∈ side (4*n)) : (k:ℝ)^2 * (t:ℝ)^2 ≤ (4*(n:ℝ))^2 := by
    have hl : |((k*t:ℤ):ℝ)| ≤ 4*(n:ℝ) := by
      exact_mod_cast (show |k*t| ≤ ((4*n:ℕ):ℤ) from abs_le.mpr (mem_Icc.mp hh))
    rw [← mul_pow,← Int.cast_mul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hl _
  have he := hb hy
  rw [Int.cast_neg,neg_sq] at he
  have ha := (mem_filter.mp hz).2.2.2.1
  unfold lengthSq at ha
  have hk : 0 < K n := by linarith only [h.k]
  have hr : 0 < radius n := by linarith only [h.r]
  apply mem_side_floor
  apply le_of_mul_le_mul_left _ hk
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  have hn := congrArg (fun x : ℝ => x^2) (scale_product n h.hn)
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (t:ℝ)),hb hx,he,hn,sq_nonneg (n:ℝ)]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryFixed -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! One common fourth reference before horizontal differencing. -/

open Classical Coupling

variable {n : ℕ} {Y τ : ℝ} {a b c : Vec n} {w : ℤ → ℝ} {v : Stem}

theorem fixed_pairs (h : Region n Y) (hs : v.1 ∈ slopes n)
    (ha : Small a) (hb : Small b) (hc : Small c) (hw : Input n (fun i => (w i:ℂ)))
    {I : Finset ℤ} (hm : radius n ≤ Y^2*I.card)
    (hg : ∀ i ∈ I, Good a b c w τ Y (point v i))
    (hlist : ∀ s, ((peaks n w s τ).card:ℝ) ≤ Y) :
    ∃ J ⊆ I ×ˢ I, radius n^2 ≤ Y^16*J.card ∧
      ∀ p ∈ J, Joined a b c (fun x => (w x:ℂ)) Y (p.1-p.2,v.1) := by
  let B := tops n w (refShift v) τ
  have hn : I.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at hm
    linarith only [h.r,hm]
  have hB : B.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    obtain ⟨u,hu,_⟩ := ready (hg i hi)
    exact ⟨u,hu⟩
  obtain ⟨u,_,A,hA,h1,h2⟩ := fix_choice I B hB (Ready a b c w Y v)
    (fun i hi => ready (hg i hi))
  have hl : (B.card:ℝ) ≤ Y := hlist _
  have hy := h.pos
  have hr : 0 < radius n := by linarith only [h.r]
  have h3 : radius n ≤ Y^3*A.card := by
    have he := h1.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
    linarith only [hm,mul_le_mul_of_nonneg_left he (sq_nonneg Y)]
  unfold Ready at h2
  choose! p q r s hall using h2
  let F : Family ℤ := ⟨signal a,σ₁ v,p⟩
  let G : Family ℤ := ⟨signal b,σ₂ v,q⟩
  let H : Family ℤ := ⟨signal c,σ₃ v,r⟩
  let U : Family ℤ := ⟨fun i => (w i:ℂ),σ₄ v,s⟩
  have hf : F.Fits n Y A := ⟨input_signal ha,fun i hi => (hall i hi).1⟩
  have hG : G.Fits n Y A := ⟨input_signal hb,fun i hi => (hall i hi).2.1⟩
  have hH : H.Fits n Y A := ⟨input_signal hc,fun i hi => (hall i hi).2.2.1⟩
  have hU : U.Fits n Y A := ⟨hw,fun i hi => (hall i hi).2.2.2.1⟩
  obtain ⟨J,hJ,h4,h5⟩ := Family.paired h.hn h.big hf hG hH hU
  refine ⟨J,hJ.trans (product_subset_product hA hA),?_,?_⟩
  · linarith only [pow_le_pow_left₀ hr.le h3 2,mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ Y^6)]
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp (hJ hz)
  obtain ⟨hx,hy',hz',hw'⟩ := h5 z hz
  refine horizontal (u:=u) (p:=p) (q:=q) (r:=r) (s:=s) h hs ?_ hx hy' hz' hw'
  intro l hl
  apply hall
  rcases mem_insert.mp hl with rfl|he
  · exact hi
  · rw [mem_singleton.mp he]
    exact hj


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryJoined -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Q5. Pass from the full coherent family in (9) to many distinct triples in (10). -/

open Classical Coupling

variable {n : ℕ} {Y τ : ℝ} {a b c : Vec n} {w : ℤ → ℝ}

def project (p : Stem × Pair) : Triple := (p.2.1-p.2.2,p.1.1)

theorem projection_bound (h : Region n Y) {A : Finset (Stem × Pair)}
    (ha : A ⊆ stems n ×ˢ heights n ×ˢ heights n) (e : Triple) :
    ((A.filter fun p => project p = e).card:ℝ) ≤ Y*radius n^4 := by
  let B := A.filter fun p => project p = e
  let C := (heights n ×ˢ heights n) ×ˢ heights n ×ˢ heights n
  let f := fun p : Stem × Pair => (p.1.2.1,p.1.2.2,p.2.2)
  have hm : Set.MapsTo f B C := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (ha (mem_filter.mp hp).1)
    obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_product.mp h₁).2
    exact mem_product.mpr ⟨h₃,mem_product.mpr ⟨h₄,(mem_product.mp h₂).2⟩⟩
  have hi : Set.InjOn f (B:Set (Stem × Pair)) := by
    intro p hp q hq he
    have hx : project p = project q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    simp only [project,Prod.mk.injEq] at hx
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (Prod.ext hx.2 (Prod.ext he.1 he.2.1))
      (Prod.ext (by omega) he.2.2)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn f hm hi)).trans ?_
  simp only [C,card_product,Nat.cast_mul]
  have hr : 0 < radius n := by linarith only [h.r]
  have hh := height_bound h
  calc
    _ ≤ 3000*radius n*(3000*radius n)*(3000*radius n*(3000*radius n)) := by gcongr
    _ = 81000000000000*radius n^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h.large]) (by positivity)

theorem joined_triples (h : Region n Y) (hh : Result n a b c w τ Y)
    (ha : Small a) (hb : Small b) (hc : Small c) (hw : Input n (fun i => (w i:ℂ)))
    (hlist : ∀ s, ((peaks n w s τ).card:ℝ) ≤ Y) :
    ∃ S ⊆ triples n, K n^2*radius n ≤ Y^20*S.card ∧
      ∀ p ∈ S, Joined a b c (fun i => (w i:ℂ)) Y p := by
  obtain ⟨T,hT,hsize,hstem⟩ := many_stems h hh
  let P := fun v : Stem => fun u : Pair =>
    v.1 ∈ slopes n ∧ Joined a b c (fun x => (w x:ℂ)) Y (u.1-u.2,v.1)
  have hy := h.pos
  have hr : 0 < radius n := by linarith only [h.r]
  have hf (v : Stem) (hv : v ∈ T) : ∃ J ⊆ heights n ×ˢ heights n,
      radius n^2 ≤ Y^16*J.card ∧ ∀ p ∈ J, P v p := by
    obtain ⟨hz,I,hI,hm,hg⟩ := hstem _ hv
    obtain ⟨J,hJ,h₁,h₂⟩ := fixed_pairs h hz ha hb hc hw hm hg hlist
    exact ⟨J,hJ.trans (product_subset_product hI hI),h₁,fun p hp => ⟨hz,h₂ _ hp⟩⟩
  obtain ⟨A,hA,h₁,h₂⟩ := assemble T (heights n ×ˢ heights n) P (by positivity : 0 ≤ Y^16) hf
  have hm : Set.MapsTo project A (triples n) := by
    intro p hp
    obtain ⟨hz,hg⟩ := h₂ p hp
    obtain ⟨hk,hj,x,y,z,u,hx,hy',_⟩ := hg
    exact mem_product.mpr ⟨step_of_shifts h hz hx.1 hy'.1,
      mem_product.mpr ⟨ks_verts h hk,ks_verts h hj⟩⟩
  have hfib := projection_bound h (hA.trans (product_subset_product hT (Subset.refl _)))
  obtain ⟨S,hS,h₃,h₄⟩ := density_transfer hm (fun e _ => hfib e)
    (Joined a b c (fun i => (w i:ℂ)) Y) (fun _ hp => (h₂ _ hp).2)
  refine ⟨S,hS,?_,h₄⟩
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 19 ≤ (20:ℕ)))
    (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < radius n^4)
  linarith only [mul_le_mul_of_nonneg_left hsize (sq_nonneg (radius n)),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg Y),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Y^18),
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ radius n^4)]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryColumn -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Select common frequency differences at each step and difference, globally. -/

open Classical
variable {n : ℕ} {W : ℝ} {a c : Vec n} {T : Finset ℤ} {R : ℤ → RowData}

def columnValue (n : ℕ) (W : ℝ) (a c : Vec n) (i : Code) (t d : ℤ) :=
  turn (readPeak n (signal a) W i.1 (d*t)) +
    turn (readPeak n (signal c) W i.2.2.1 (d*t))

def Column (R : RowData) (U : ℤ → ℝ) (d k : ℤ) : Prop :=
  k ∈ R.I ∧ k+d ∈ R.I ∧ NearZ (R.A (k+d)-R.A k-U d) 0

theorem all_edges (h : Region n W) (ha : Small a) (hc : Small c)
    (hs : T ⊆ steps n) (ht : 2*radius n ≤ W*T.card) (hr : ∀ t ∈ T, (R t).Good a c W t) :
    ∃ S ⊆ triples n, K n^2*radius n ≤ W^20*S.card ∧
      ∀ p ∈ S, p.1 ∈ T ∧ (R p.1).Edge a c W p.1 p.2.1 p.2.2 := by
  have hw := h.pos
  obtain ⟨S,hS,h1,h2⟩ := assemble T (verts n ×ˢ verts n)
    (fun t e => (R t).Edge a c W t e.1 e.2) (by positivity : 0 ≤ W^12)
    (fun t hh => RowData.pairs h ha hc (hr t hh))
  refine ⟨S,hS.trans (product_subset_product hs (Subset.refl _)),?_,
    fun p hp => ⟨(mem_product.mp (hS hp)).1,h2 p hp⟩⟩
  have h3 : radius n ≤ W*T.card := by linarith only [ht,h.r]
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 13 ≤ (20:ℕ)))
    (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (K n)),mul_le_mul_of_nonneg_left h1 hw.le,h4]

theorem columns (h : Region n W) (ha : Small a) (hc : Small c)
    (hs : T ⊆ steps n) (ht : 2*radius n ≤ W*T.card) (hr : ∀ t ∈ T, (R t).Good a c W t) :
    ∃ S ⊆ T, 2*radius n ≤ W^263*S.card ∧ ∀ t ∈ S,
      ∃ D : Finset ℤ, ∃ U : ℤ → ℝ, K n/W^300 ≤ D.card ∧
        ∀ d ∈ D, ∃ J ⊆ (R t).I, K n/W^300 ≤ J.card ∧ ∀ k ∈ J,
          k+d ∈ (R t).I ∧ NearZ ((R t).A (k+d)-(R t).A k-U d) 0 := by
  obtain ⟨S,hS,hm,hP⟩ := all_edges h ha hc hs ht hr
  let P := fun (i : Code) (p : Triple) => p.1 ∈ T ∧
    Column (R p.1) (columnValue n W a c i p.1) p.2.1 p.2.2
  have hchoice (p : Triple) (hp : p ∈ S)
      (hu : Usable n W (signal a) (signal a) (signal c) (signal c) p) :
      ∃ j ∈ codes W, P j p := by
    obtain ⟨ht,he⟩ := hP p hp
    obtain ⟨i,hi,hi'⟩ := read_hit hu.first he.first
    obtain ⟨j,hj,hj'⟩ := read_hit hu.third he.third
    refine ⟨(i,i,j,j),mem_product.mpr ⟨hi,mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hj⟩⟩⟩,
      ht,he.left,he.right,?_⟩
    simp only [columnValue,hi',hj']
    exact he.relation h.hn (hr _ ht)
  obtain ⟨i,T',_,ht',hE⟩ := uniform h (input_signal ha) (input_signal ha)
    (input_signal hc) (input_signal hc) hS hm P hchoice
  have hw := h.pos
  have hk : 0 < K n := by linarith only [h.k]
  have h300 {A : ℝ} (ha : 0 ≤ A) (hh : K n ≤ W^263*A) : K n / W^300 ≤ A := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) ha)
  refine ⟨T',?_,ht',?_⟩
  · intro t hh
    obtain ⟨E,_,he,hg⟩ := hE t hh
    have hn : E.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero,mul_zero] at he
      exact (by positivity : 0 < K n^2).not_ge he
    obtain ⟨e,h'⟩ := hn
    exact (hg e h').1
  · intro t hh
    obtain ⟨E,hE',he,hg⟩ := hE t hh
    obtain ⟨D,_,hd,hcol⟩ := take_columns h hE' he
    refine ⟨D,columnValue n W a c i t,h300 (by positivity) hd,fun d h' => ?_⟩
    exact ⟨row E (verts n) d,fun k hu => (hg (d,k) (mem_row.mp hu).2).2.1,
      h300 (by positivity) (hcol d h'),fun k hu => (hg (d,k) (mem_row.mp hu).2).2.2⟩


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryAmbiguity -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! A finite ambiguity law. All shifts up to 2000 n are integer shifts. -/

variable {n : ℕ} {s : ℤ} {f : ℤ → ℂ} {z : ℂ}

theorem freq_corr (hf : Supported n f) (hz : ‖z‖ = 1) :
    ((‖freq n f z‖^2:ℝ):ℂ) =
      ∑ r ∈ side (2*n), z^(-r) * ∑ x ∈ side n, diff f r x := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,freq,map_sum,mul_sum]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_mul,← shifted_sum hx (fun y => f y * z^(-y) * conj (f x*z^(-x)))
    (by intro y hy; simp [hf y hy])]
  refine sum_congr rfl fun r _ => ?_
  rw [diff,map_mul,show -r = -(x+r) - -x by omega, Packet.shift_prod hz]
  ring

theorem diff_swap (f : ℤ → ℂ) (s r x : ℤ) : diff (diff f s) r x = diff (diff f r) s x := by
  simp only [diff,map_mul,starRingEnd_self_apply,add_right_comm x r s]
  ring

theorem ambiguity (hn : 0 < n) (hf : Supported n f) (hs : s ∈ side (2000*n))
    (hz : ‖z‖ = 1) :
    (period n:ℂ) * ((‖amb n f s z‖^2:ℝ):ℂ) =
      ∑ r ∈ side (2*n), ∑ u ∈ grid (period n),
        z^(-r)*u^s * ((‖amb n f r u‖^2:ℝ):ℂ) := by
  rw [amb,freq_corr (hf.diff s) hz,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [diff_swap f s r,mul_assoc (z^(-r)),amb]
  rw [← mul_sum,coeff_sq hn (hf.diff r) hs,mul_left_comm]

def atoms (n : ℕ) := side (2*n) ×ˢ grid (period n)

def weight (n : ℕ) (f : ℤ → ℂ) (a : ℤ × ℂ) : ℝ :=
  ‖amb n f a.1 a.2‖^2 / ((period n:ℝ)*n^2)

theorem weight_nonneg (n : ℕ) (f : ℤ → ℂ) (a : ℤ × ℂ) : 0 ≤ weight n f a := by
  unfold weight
  positivity

theorem incidence_eq (hn : 0 < n) (hf : Supported n f) (hs : s ∈ side (2000*n)) (ξ : ℝ) :
    ((‖amb n f s (phase ξ)‖^2:ℝ):ℂ) =
      (n:ℂ)^2 * ∑ a ∈ atoms n, (weight n f a:ℂ) * phase (s*turn a.2 - a.1*ξ) := by
  have m := period_pos hn
  have hpm : (period n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne'
  apply mul_left_cancel₀ hpm
  rw [ambiguity hn hf hs (phase_norm ξ),atoms,sum_product,mul_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  change _ = (period n:ℂ) * ((n:ℂ)^2 * (((‖amb n f r u‖^2/((period n:ℝ)*n^2):ℝ):ℂ)
      * phase (s*turn u - r*ξ)))
  have he : phase (s*turn u - r*ξ) = phase ξ ^ (-r) * u^s := by
    rw [sub_eq_add_neg,phase_add,← phase_pow,phase_turn (grid_unit m hu),phase_pow,
      Int.cast_neg,neg_mul,mul_comm]
  rw [he]
  push_cast
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem mass_bound (hn : 0 < n) (hf : Supported n f) (hb : size n f ≤ n) :
    ∑ a ∈ atoms n, weight n f a ≤ 1 := by
  have he := incidence_eq hn hf (s:=0) (mem_Icc.mpr (by omega)) 0
  have h0 : amb n f 0 (phase 0) = (size n f:ℂ) := by
    simp [amb,freq,size,diff,phase_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [h0] at he
  have hsize : 0 ≤ size n f := by unfold size; positivity
  have he' : size n f ^ 2 = (n:ℝ)^2 * ∑ a ∈ atoms n, weight n f a := by
    apply Complex.ofReal_injective
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsize,phase_zero] at he
    simpa using he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  rw [← he',mul_one]
  exact pow_le_pow_left₀ hsize hb _

theorem atom_bound (hn : 0 < n) (hf : Supported n f) (hb : size n f ≤ n)
    {L : ℝ} (hl : ∀ x, ‖f x‖ ≤ L) {r : ℤ} (hr : r ∈ side (2*n)) :
    (n:ℝ) * ∑ a ∈ (atoms n).filter (fun a => a.1 = r), weight n f a ≤ L^2 := by
  have m := period_pos hn
  have hs : size n (diff f r) ≤ L^2*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg L))
    rw [size,size,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [diff,norm_mul,Complex.norm_conj,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hl _) _) (sq_nonneg _)
  rw [sum_filter,atoms,sum_product,sum_eq_single_of_mem r hr]
  · simp only [ite_true,weight,amb]
    rw [← sum_div,parseval hn (hf.diff r)]
    field_simp
    linarith only [hs]
  · intro y _ hy
    simp [hy]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryGeometric -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! From progressions to incidence using all signed multipliers. -/

open Classical
variable {n L : ℕ} {s t : ℤ} {f : ℤ → ℂ} {E K' Z : ℝ}

def kernel (L : ℕ) (x : ℝ) := ∑ k ∈ side L, phase (k*x)

theorem kernel_cancel (L : ℕ) (x : ℝ) :
    ‖kernel L x‖ * (4*|x-round x|) ≤ 2 := by
  have he : kernel L x = (∑ i ∈ range (2*L+1), phase x ^ i) * phase (-L*x) := by
    rw [kernel,sum_mul]
    refine sum_bij' (fun k _ => (k+L).toNat) (fun i _ => (i:ℤ)-L)
      (fun k hk => mem_range.mpr ?_) (fun i hi => mem_Icc.mpr ?_) ?_ ?_ ?_
    · have := mem_Icc.mp hk
      omega
    · have := mem_range.mp hi
      omega
    · intro k hk
      have := mem_Icc.mp hk
      omega
    · intro i hi
      omega
    · intro k hk
      have := mem_Icc.mp hk
      rw [← zpow_natCast,phase_pow,← phase_add,show ((k+L).toNat:ℤ)=k+L by omega]
      push_cast
      congr 1
      ring
  rw [he,norm_mul,phase_norm,mul_one]
  exact linear_cancel x _

theorem kernel_bound (L : ℕ) (x : ℝ) (hk : 0 < K') (hz : 0 < Z) :
    Z*‖kernel L x‖ ≤ K' + if NearZ x (Z/K') then Z*(side L).card else 0 := by
  split
  · refine le_add_of_nonneg_of_le hk.le (mul_le_mul_of_nonneg_left ?_ hz.le)
    unfold kernel
    refine (norm_sum_le _ _).trans ?_
    simp [phase_norm]
  · rename_i h
    have hh : Z < |x-round x| * K' :=
      (div_lt_iff₀ hk).mp (lt_of_not_ge (fun hx => h ⟨round x,hx⟩))
    have he := mul_le_mul_of_nonneg_right hh.le (norm_nonneg (kernel L x))
    have hm := mul_le_mul_of_nonneg_right (kernel_cancel L x) hk.le
    linarith only [he,hm,hk]

def event (t : ℤ) (θ : ℝ) (a : ℤ × ℂ) := (t:ℝ)*turn a.2 - a.1*θ

theorem sum_progression (hn : 0 < n) (hf : Supported n f)
    (ht : ∀ k ∈ side L, k*t ∈ side (2000*n)) (θ β : ℝ) :
    ((∑ k ∈ side L, ‖amb n f (k*t) (phase (k*θ+β))‖^2:ℝ):ℂ) =
      (n:ℂ)^2 * ∑ a ∈ atoms n, (weight n f a:ℂ) * phase (-(a.1:ℝ)*β) *
        kernel L (event t θ a) := by
  rw [Complex.ofReal_sum,sum_congr rfl (fun k hk => incidence_eq hn hf (ht k hk) (k*θ+β)),
    ← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [kernel,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc,← phase_add]
  unfold event
  push_cast
  congr 2
  ring

theorem inc_upper (hn : 0 < n) (hf : Supported n f) (hb : size n f ≤ n)
    (ht : ∀ k ∈ side L, k*t ∈ side (2000*n)) (hk : 0 < K') (hz : 0 < Z)
    (θ β : ℝ) :
    Z * (∑ k ∈ side L, ‖amb n f (k*t) (phase (k*θ+β))‖^2) ≤
      (n:ℝ)^2 * (K' + Z*(side L).card *
        ∑ a ∈ (atoms n).filter (fun a => NearZ (event t θ a) (Z/K')), weight n f a) := by
  have he := congrArg (fun z : ℂ => ‖z‖) (sum_progression hn hf ht θ β)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,norm_pow,Complex.norm_natCast] at he
  rw [he,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz.le).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ atoms n, (K'*weight n f a + Z*(side L).card *
        (if NearZ (event t θ a) (Z/K') then weight n f a else 0)) := by
      refine sum_le_sum fun a _ => ?_
      have ha := weight_nonneg n f a
      rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
        mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (kernel_bound _ _ hk hz) ha).trans ?_
      split <;> exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter]
      exact add_le_add_left (mul_le_of_le_one_right hk.le (mass_bound hn hf hb)) _


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryIncidence -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Q7. Sum over the full error cover. Every discarded step spends truncation loss. -/

open Classical

variable {n : ℕ} {V Z : ℝ} {a : Vec n} {S : Finset ℤ} {θ : ℤ → ℝ} {t : ℤ}

def Incident (n : ℕ) (f : ℤ → ℂ) (Z : ℝ) (t : ℤ) (α : ℝ) :=
  1 ≤ Z * ∑ a ∈ (atoms n).filter (fun a => NearZ (event t α a) (Z/K n)), weight n f a

theorem non_incident_cost {f : ℤ → ℂ} (hn : 0 < n) (hk : 1 ≤ K n) (hz : 0 < Z)
    (hf : Supported n f) (hb : size n f ≤ n) (ht : |(t:ℝ)| ≤ 400*(2*radius n))
    {α : ℝ} (h : ¬ Incident n f Z t α) (C : Finset ℝ) :
    Z*(∑ k ∈ ks n, cost n f C (k*t) (k*α)) ≤ C.card*((n:ℝ)^2*(6*K n)) := by
  unfold cost
  rw [sum_comm,mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun ρ _ => ?_
  refine (inc_upper hn hf hb (L:=⌊2*K n⌋₊) (t:=t) (fun _ => ks_range hn hk ht)
    (by linarith : 0 < K n) hz α ρ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold Incident at h
  have hj := mul_le_mul_of_nonneg_left (le_of_not_ge h)
    (Nat.cast_nonneg (ks n).card : (0:ℝ) ≤ (ks n).card)
  unfold ks at hj
  have hx := ks_card hk
  unfold ks at hx
  linarith only [hj,hx]

theorem charges {f : ℤ → ℂ} (hn : 0 < n) (hv : 32 ≤ V) (hf : Supported n f)
    (hb : size n f ≤ n) (h : Progressions a V S θ) (ht : t ∈ S) :
    (n:ℝ)^2*K n ≤ V * (4*V^2*(∑ k ∈ ks n, cost n f (centers n V V (V^2)) (k*t) (k*θ t))
      + 4*V*n*(∑ k ∈ valid n t, loss n (signal a) f (k*t))) := by
  obtain ⟨I,hI,hm,hp⟩ := h.peaks t ht
  have hv' : 0 < V := by linarith
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg (n:ℝ))).trans ?_
  rw [mul_left_comm,mul_comm ((n:ℝ)^2),← nsmul_eq_mul,← sum_const]
  apply mul_le_mul_of_nonneg_left _ hv'.le
  have hj : I ⊆ valid n t := by
    intro k hk
    exact mem_filter.mpr ⟨hI hk,(hp k hk).1,(hp k hk).2.1⟩
  rw [mul_sum,mul_sum]
  refine le_trans (b:=∑ k ∈ I, (4*V^2*cost n f (centers n V V (V^2)) (k*t) (k*θ t)
      + 4*V*n*loss n (signal a) f (k*t))) (sum_le_sum fun k hk => ?_) ?_
  · obtain ⟨ξ,hξ,he⟩ := (hp k hk).2.2
    exact witness_cost hn hv hf hb hξ he
  · rw [sum_add_distrib]
    exact add_le_add
      (sum_le_sum_of_subset_of_nonneg hI fun _ _ _ =>
        mul_nonneg (by positivity) (cost_nonneg _ _ _ _ _))
      (sum_le_sum_of_subset_of_nonneg hj fun _ _ _ =>
        mul_nonneg (by positivity) (loss_nonneg _ _ _ _))

theorem charge_arith {U X L : ℝ} (hn : 0 < n) (hv : 20000 ≤ V) (hx : 0 ≤ X)
    (hz : V^100 ≤ Z) (hc : Z*X ≤ 20*V^5*((n:ℝ)^2*(6*U)))
    (hh : (n:ℝ)^2*U ≤ V*(4*V^2*X+4*V*n*L)) :
    (n:ℝ)*U ≤ 8*V^2*L := by
  have h1 : 1 ≤ V := by linarith
  have h2 : 960*V^8 ≤ Z := by
    calc
      _ ≤ V*V^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = V^9 := by ring
      _ ≤ _ := (pow_le_pow_right₀ h1 (by decide : 9 ≤ (100:ℕ))).trans hz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)*V^5)
  have h3 := mul_le_mul_of_nonneg_right h2 hx
  have h4 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ V^5)
  linarith only [h3,h4,hc]


theorem charge_total {n K' U T B L : ℝ} (hn : 0 < n) (hk : 0 < K') (hv : 20000 ≤ V)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hu : K'*U = 2*n)
    (hz : V^100 ≤ Z) (hs : U ≤ V*(T+B))
    (hc : n*K'*B ≤ 8*V^2*(2*V*L)) (hl : V^10*L ≤ 2*n^2) :
    U ≤ Z*T := by
  have h1 : 1 ≤ V := by linarith
  have h2 : 64*V ≤ V^7 := by
    calc
      _ ≤ V*V := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = V^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have h3 : 2*V ≤ Z := by
    have h' := (pow_le_pow_right₀ h1 (by decide : 7 ≤ (100:ℕ))).trans hz
    linarith
  refine le_trans (b:=2*V*T) ?_ (mul_le_mul_of_nonneg_right h3 ht)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < n*K')
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ n*K'*B by positivity),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ V^7),hl,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ n*K' by positivity),congrArg (n*·) hu, sq_nonneg n]

theorem enough_incidence (hn : 0 < n) (hk : 1 ≤ K n) (hv : 20000 ≤ V) (hc : Cap n V)
    (hz : V^100 ≤ Z) (ha : Small a) (h : Progressions a V S θ) :
    let f := signal (cut (V^10) a)
    ∃ T ⊆ S, 2*radius n ≤ Z*T.card ∧
      ∀ t ∈ T, Incident n f Z t (θ t) := by
  let f := signal (cut (V^10) a)
  let T := S.filter fun t => Incident n f Z t (θ t)
  let B := S \ T
  let C := centers n V V (V^2)
  have hv' : 1 ≤ V := by linarith
  have hz' : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hs : T ⊆ S := filter_subset _ _
  refine ⟨T,hs,?_,fun _ ht => (mem_filter.mp ht).2⟩
  have hsum : (S.card:ℝ) = (T.card:ℝ) + B.card := by
    rw [add_comm]
    exact_mod_cast (card_sdiff_add_card_eq_card hs).symm
  have hc' : (C.card:ℝ) ≤ 20*V^5 := by
    refine (center_count n hv' hv' (one_le_pow₀ (n:=2) hv')).trans_eq ?_
    ring
  have hf : Supported n f := signal_supp _
  have hb : size n f ≤ n := signal_size (cut_small _ ha)
  have hB (t : ℤ) (ht : t ∈ B) : (n:ℝ)*K n ≤
      8*V^2*(∑ k ∈ valid n t, loss n (signal a) f (k*t)) := by
    obtain ⟨ht,ht'⟩ := mem_sdiff.mp ht
    have hbad : ¬ Incident n f Z t (θ t) := fun h' => ht' (mem_filter.mpr ⟨ht,h'⟩)
    have hu := non_incident_cost hn hk hz' hf hb (h.bound _ ht) hbad C
    exact charge_arith hn hv (sum_nonneg fun _ _ => cost_nonneg _ _ _ _ _) hz
      (hu.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
      (charges hn (by linarith) hf hb h ht)
  refine charge_total (n:=(n:ℝ)) (by positivity) (by linarith : 0 < K n)
    hv (Nat.cast_nonneg B.card) (Nat.cast_nonneg T.card)
    (by linarith only [scale_product n hn]) hz (by rw [← hsum]; exact h.many) ?_
    (loss_total ha (by positivity))
  have hh := sum_le_sum hB
  rw [sum_const,nsmul_eq_mul,mul_comm (B.card:ℝ),← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (products_le (by linarith) hc B (loss n (signal a) f) (loss_nonneg _ _ _)) (by positivity))


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryFit -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Use the original peaks after incidence selection. -/

open scoped RealInnerProductSpace

variable {n : ℕ} {a : Vec n} {V Y α ξ θ : ℝ} {Q : ℕ} {t k : ℤ}

theorem fit_error (hn : 0 < n) (hk : 1 ≤ K n) (hv : 1 ≤ V) (hvy : V ≤ Y)
    (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Y)
    (hθ : NearZ ((Q:ℝ)*θ-α*t) (Y/(K n*n))) (hk' : k ∈ ks n)
    (hξ : Approx n V V (ξ-k*θ)) :
    Approx n (Y^2) (3*Y^2) (ξ-α/Q*((k*t:ℤ):ℝ)) := by
  obtain ⟨d,hd,hd',u,hu⟩ := hξ
  obtain ⟨v,hv'⟩ := hθ
  have hy : 0 < Y := by linarith
  have hK : 0 < K n := by linarith
  have h1 : |(k:ℝ)| ≤ 2*K n := by
    have hh := mem_Icc.mp hk'
    exact (show |(k:ℝ)| ≤ (⌊2*K n⌋₊:ℝ) by
      exact_mod_cast (show |k| ≤ (⌊2*K n⌋₊:ℤ) from abs_le.mpr hh)).trans
        (Nat.floor_le (by positivity))
  refine ⟨d*Q,by positivity,?_,(Q:ℤ)*u+d*k*v,?_⟩
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul (hd'.trans hvy) hQ (by positivity) hy.le
  have he : ((d*Q:ℕ):ℝ)*(ξ-α/Q*((k*t:ℤ):ℝ))-((Q:ℤ)*u+d*k*v:ℤ) =
      Q*((d:ℝ)*(ξ-k*θ)-u)+(d:ℝ)*k*((Q:ℝ)*θ-α*t-v) := by
    push_cast
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul ((d:ℝ)*(k:ℝ)),abs_mul (d:ℝ),abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q),
    abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have h2 := mul_le_mul hQ (hu.trans (div_le_div_of_nonneg_right hvy (Nat.cast_nonneg _)))
    (abs_nonneg _) hy.le
  have h3 := mul_le_mul (mul_le_mul (hd'.trans hvy) h1 (abs_nonneg _) hy.le) hv'
    (abs_nonneg _) (by positivity)
  refine (add_le_add h2 h3).trans_eq ?_
  field_simp
  ring

theorem fit_cost (hn : 0 < n) (hk : 1 ≤ K n) (hv : 32 ≤ V) (hvy : V ≤ Y)
    (ha : Small a) (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Y)
    (hθ : NearZ ((Q:ℝ)*θ-α*t) (Y/(K n*n))) (hk' : k ∈ ks n)
    (hw : Witness a V (k*t) (k*θ)) :
    (n:ℝ)^2 ≤ 4*V^2*cost n (signal a) (centers n (Y^2) (3*Y^2) (V^2))
      (k*t) (α/Q*((k*t:ℤ):ℝ)) := by
  obtain ⟨ξ,hξ,he⟩ := hw.2.2
  have hh := witness_cost hn hv (signal_supp a) (signal_size ha) hξ
    (fit_error hn hk (by linarith) hvy hq hQ hθ hk' he)
  simpa only [loss,sub_self,norm_zero,sum_const_zero,mul_zero,add_zero] using hh

theorem cost_sum (hn : 0 < n) (ha : Small a) {B : ℝ}
    (h : ∀ p q c, ⟪a,wave n p q c⟫ ≤ B) (C : Finset ℝ) (ω : ℝ) :
    ∑ s ∈ side (2*n), cost n (signal a) C s (ω*s) ≤ C.card*(B^2*n) := by
  unfold cost
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ρ _ => linear_energy_le hn ha h ω ρ

theorem fit_many (hn : 0 < n) (hk : 1 ≤ K n) (hv : 32 ≤ V) (hvy : V ≤ Y)
    (ha : Small a) (hc : Cap n V) (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Y)
    {S : Finset ℤ} {θ : ℤ → ℝ} (h : Progressions a V S θ)
    {I : Finset ℤ} (hi : I ⊆ S)
    (hθ : ∀ t ∈ I, NearZ ((Q:ℝ)*θ t-α*t) (Y/(K n*n)))
    {B : ℝ} (hb : ∀ p q c, ⟪a,wave n p q c⟫ ≤ B) :
    (n:ℝ)^2*K n*I.card ≤ 4*V^3*(2*V*(60*Y^8*(B^2*n))) := by
  let C := centers n (Y^2) (3*Y^2) (V^2)
  let F := fun s : ℤ => cost n (signal a) C s (α/Q*s)
  have hp : 1 ≤ V := by linarith
  have hy : 1 ≤ Y := hp.trans hvy
  have hC : (C.card:ℝ) ≤ 60*Y^8 := by
    refine (center_count n (one_le_pow₀ (n:=2) hy)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (n:=2) hy))
      (one_le_pow₀ (n:=2) hp)).trans ?_
    calc
      _ ≤ 20*(Y^2)^2*(3*Y^2)*Y^2 := by gcongr
      _ = _ := by ring
  have ht (t : ℤ) (ht : t ∈ I) :
      (n:ℝ)^2*K n ≤ 4*V^3*∑ k ∈ valid n t, F (k*t) := by
    obtain ⟨J,hJ,hK,hp⟩ := h.peaks t (hi ht)
    have hsub : J ⊆ valid n t := fun k h' => mem_filter.mpr
      ⟨hJ h',(hp k h').1,(hp k h').2.1⟩
    have hh : ∑ _k ∈ J, (n:ℝ)^2 ≤ ∑ k ∈ J, 4*V^2*F (k*t) :=
      sum_le_sum fun k h' => fit_cost hn hk hv hvy ha hq hQ (hθ t ht) (hJ h') (hp k h')
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
    have hg := hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cost_nonneg _ _ _ _ _)) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ V),
      mul_le_mul_of_nonneg_left hK (sq_nonneg (n:ℝ))]
  have hI := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,mul_comm (I.card:ℝ),← mul_sum] at hI
  refine hI.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (products_le (by positivity) hc I F (fun _ => cost_nonneg _ _ _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((cost_sum hn ha hb C (α/Q)).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))) (by positivity)



theorem fit_contra {N M H K' : ℝ} (hn : 0 < N) (hm : 0 ≤ M) (hk : 0 < K')
    (hv : 32 ≤ V) (hvy : V ≤ Y) (h : K'*H = 2*N) (hh : H ≤ Y*M)
    (hb : N^2*K'*M ≤ 4*V^3*(2*V*(60*Y^8*((N/Y^10)^2*N)))) : False := by
  have hv' : 0 < V := by linarith
  have hy : 1 ≤ Y := by linarith
  have he : 2*N^3 ≤ 480*Y^13*(N/Y^10)^2*N := by
    calc
      _ = N^2*K'*H := by rw [mul_assoc,h]; ring
      _ ≤ N^2*K'*(Y*M) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Y*(N^2*K'*M) := by ring
      _ ≤ Y*(4*V^3*(2*V*(60*Y^8*((N/Y^10)^2*N)))) := by gcongr
      _ ≤ Y*(4*Y^3*(2*Y*(60*Y^8*((N/Y^10)^2*N)))) := by gcongr
      _ = _ := by ring
  have h7 : 240 < Y^7 := by
    have h2 : 240 < Y^2 := by nlinarith
    exact h2.trans_le (pow_le_pow_right₀ hy (by decide))
  field_simp at he
  linarith

theorem bias_of_fit (hn : 0 < n) (hk : 1 ≤ K n) (hv : 32 ≤ V) (hvy : V ≤ Y)
    (ha : Small a) (hc : Cap n V) (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Y)
    {S : Finset ℤ} {θ : ℤ → ℝ} (h : Progressions a V S θ)
    {I : Finset ℤ} (hi : I ⊆ S) (hh : 2*radius n ≤ Y*I.card)
    (hθ : ∀ t ∈ I, NearZ ((Q:ℝ)*θ t-α*t) (Y/(K n*n))) :
    ∃ p q c : ℝ, (n:ℝ)/Y^10 ≤ ⟪a,wave n p q c⟫ := by
  by_contra! hb
  have hf := fit_many hn hk hv hvy ha hc hq hQ h hi hθ (fun p q c => (hb p q c).le)
  exact fit_contra (by positivity) (Nat.cast_nonneg I.card) (by linarith : 0 < K n)
    hv hvy (by rw [mul_left_comm,scale_product n hn]) hh hf


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryEnd -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Progression witnesses imply global bias for the original real vector. -/

open Classical
open scoped RealInnerProductSpace

theorem expense {n : ℕ} (hn : 0 < n) {c e : ℝ} (he : c*20000*10 ≤ e) :
    (n:ℝ)*(n:ℝ)^(-e) ≤ (n:ℝ)/(((n:ℝ)^c)^20000)^10 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb := Real.rpow_le_rpow_of_exponent_le hp he
  rw [show c*20000*10 = c*((20000:ℕ):ℝ)*((10:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (Nat.cast_nonneg n),Real.rpow_mul_natCast (Nat.cast_nonneg n)] at hb
  rw [Real.rpow_neg (Nat.cast_nonneg n),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hb

theorem bias_of_progressions {u e : ℝ} (hu : 0 < u) (hmax : u*100 ≤ 1/10^20)
    (he : u*100*20000*10 ≤ e) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : Vec n) (S : Finset ℤ) (θ : ℤ → ℝ),
      Small a → Progressions a ((n:ℝ)^u) S θ →
        ∃ p q c : ℝ, (n:ℝ)*(n:ℝ)^(-e) ≤ ⟪a,wave n p q c⟫ := by
  filter_upwards [Packet.regular_counts hu,
    Lattice.recover_eventually.{0} (by positivity : 0 < u*100) hmax] with n h hl
  intro a S θ ha hP
  let V := (n:ℝ)^u
  let Z := (n:ℝ)^(u*100)
  have hv : 20000 ≤ V := h.large
  have hn := h.npos
  have hk : 1 ≤ K n := by linarith only [h.k]
  have hv1 : 1 ≤ V := by linarith
  have hz : V^100 ≤ Z := by
    unfold V Z
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  let f := signal (cut (V^10) a)
  have hf : Supported n f := signal_supp _
  have hb : size n f ≤ n := signal_size (cut_small _ ha)
  have hL : ∀ x, ‖f x‖ ≤ V^10 := signal_bound (by positivity) (cut_bounded (by positivity) a)
  obtain ⟨T,hT,hm,ht⟩ := enough_incidence hn hk hv h.cap hz ha hP
  have hmarg (z : ℤ) (hz' : z ∈ side (2*n)) :
      (n:ℝ) * ∑ a ∈ (atoms n).filter (fun a => a.1 = z), weight n f a ≤ Z := by
    refine (atom_bound hn hf hb hL hz').trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hv1 (by decide : 10*2 ≤ (100:ℕ))).trans hz
  obtain ⟨Q,hq,hQ,α,I,hI,hsize,hfit⟩ := hl (atoms n) (weight n f) Prod.fst
    (fun a => turn a.2) T θ (fun _ _ => weight_nonneg _ _ _) (mass_bound hn hf hb)
    (fun _ hx => (mem_product.mp hx).1) hmarg hm (fun _ hx => hP.bound _ (hT hx)) ht
  have hVZ : V ≤ Z := (le_self_pow₀ hv1 (by decide : (100:ℕ) ≠ 0)).trans hz
  have hVY : V ≤ Z^20000 := hVZ.trans (le_self_pow₀ (hv1.trans hVZ) (by decide))
  obtain ⟨p,q,c,hc⟩ := bias_of_fit hn hk (by linarith : 32 ≤ V) hVY ha h.cap hq hQ hP
    (hI.trans hT) hsize hfit
  exact ⟨p,q,c,(expense hn he).trans hc⟩


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryRows -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Q6–Q8 for the two surviving input slots. -/

open Classical
open scoped RealInnerProductSpace
variable {n : ℕ} {W V : ℝ} {a c : Vec n} {t : ℤ} {R : RowData}

theorem progression_from_row (h : Region n W) (hg : R.Good a c W t)
    (hw : W ≤ V) {J : Finset ℤ} (hj : J ⊆ R.I) (hm : K n/V ≤ J.card)
    {θ : ℝ} (he : ∀ k ∈ J, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ V ∧
      NearZ (d*(turn (R.x k)-k*θ)) (V/n)) :
    ∃ I ⊆ ks n, K n ≤ V*I.card ∧ ∀ k ∈ I, Witness a V (k*t) (k*θ) := by
  have hn := h.hn
  have hw' := h.pos
  have hv := hw'.trans_le hw
  refine ⟨J,(fun k hk => (hg.peaks _ (hj hk)).1),?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hv).mp hm
  intro k hk
  obtain ⟨_,hk',⟨_,hz,hp⟩,_⟩ := hg.peaks _ (hj hk)
  rw [signal_amb] at hp
  have hs : k*t ∈ side (2*n) := by
    by_contra hh
    have h0 := amb_supp (signal_supp a) (R.x k) (k*t) hh
    simp only [h0,norm_zero] at hp
    exact (by positivity : 0 < (n:ℝ)/W).not_ge hp
  refine ⟨hk',hs,turn (R.x k),?_,he k hk⟩
  rw [phase_turn (grid_unit (by omega) hz),mul_comm]
  exact ((div_le_iff₀ hw').mp hp).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

theorem rows_eventually {u : ℝ} (hu : 0 < u) (hmax : u ≤ 1/10^29) :
    ∀ᶠ n : ℕ in atTop,
      let W := (n:ℝ)^u
      ∀ (a c : Vec n) (T : Finset ℤ), Small a → Small c → T ⊆ steps n →
      2*radius n ≤ W*T.card →
      (∀ t ∈ T, ∃ R : RowData, R.Good a c W t) →
      ∃ S : Finset ℤ, ∃ θ : ℤ → ℝ, Progressions a (W^100000) S θ := by
  filter_upwards [region_eventually hu (by linarith),Graph.graph_sum hu hmax] with n h gs
  intro W a c T ha hc ht hm hrow
  let V := W^100000
  choose! R hR using hrow
  obtain ⟨S,hS,hsize,hcol⟩ := columns h ha hc ht hm hR
  have hw : W ≤ V := le_self_pow₀ h.one (by decide)
  have hmain (t : ℤ) (h' : t ∈ S) :
      ∃ θ : ℝ, ∃ I ⊆ ks n, K n ≤ V*I.card ∧ ∀ k ∈ I, Witness a V (k*t) (k*θ) := by
    have hg := hR t (hS h')
    obtain ⟨m,h₁,h₂,θ,T',hf⟩ := hg.fit
    obtain ⟨D,U,hD,hU⟩ := hcol t h'
    have hi (k : ℤ) (hk : k ∈ (R t).I) : k ∈ ks n ∧
        NearZ (m*(R t).B k-k*θ) (W/n) ∧ NearZ (k*(R t).A k-T') (W*K n/n) ∧
        2*turn ((R t).x k)=(R t).A k+(R t).B k := by
      exact ⟨(hg.peaks _ hk).1,(hf _ hk).1,(hf _ hk).2,by unfold RowData.A RowData.B; ring⟩
    obtain ⟨J,hJ,hg',θ',he⟩ := gs (R t).I (R t).A (R t).B
      (fun k => turn ((R t).x k)) m θ T' h₁ h₂ hi D U hD hU
    exact ⟨θ',progression_from_row h hg hw hJ hg' he⟩
  choose! θ hθ using hmain
  refine ⟨S,θ,hsize.trans ?_,fun _ hx => steps_bound h (ht (hS hx)),hθ⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) (Nat.cast_nonneg _)

theorem bias_of_rows {u e : ℝ} (hu : 0 < u) (hmax : u ≤ 1/10^29)
    (he : u*100000*100*20000*10 ≤ e) :
    ∀ᶠ n : ℕ in atTop,
      let W := (n:ℝ)^u
      ∀ (a c : Vec n) (T : Finset ℤ), Small a → Small c → T ⊆ steps n →
      2*radius n ≤ W*T.card →
      (∀ t ∈ T, ∃ R : RowData, R.Good a c W t) →
      ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-e) ≤ ⟪a,wave n p q r⟫ := by
  filter_upwards [rows_eventually hu hmax,bias_of_progressions
    (by positivity : 0 < u*100000) (by linarith only [hmax]) he] with n hr hb
  intro W a c T ha hc ht hm h
  obtain ⟨S,θ,hP⟩ := hr a c T ha hc ht hm h
  apply hb a S θ ha
  rw [show u*100000 = u*((100000:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact hP


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryFromGraph -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Reduction from the aligned triples of (10) to a quadratic bias. -/

open Classical
open scoped RealInnerProductSpace
variable {n : ℕ} {L : ℝ} {a c : Vec n} {t : ℤ}

theorem graph_row (h : Graph.Regime n L)
    {x y z u : ℤ → ℂ} {E : Finset Pair} (he : K n^2/L ≤ E.card)
    (hg : ∀ e ∈ E, GraphEdge a c L t x y z u e) :
    ∃ R : RowData, R.Good a c (L^1000) t := by
  let A (k : ℤ) := turn (x k) + turn (z k)
  let B (k : ℤ) := turn (x k) - turn (z k)
  let C (j : ℤ) := -turn (u j) - turn (y j)
  let D (j : ℤ) := turn (y j) + -turn (u j)
  have h' (e : Pair) (hh : e ∈ E) : e.1 ∈ ks n ∧ e.2 ∈ ks n ∧ K n/L ≤ |(e.1:ℝ)| ∧
      NearZ (e.1*A e.1+e.2*C e.2) (L*K n/n) ∧
      NearZ (e.2*B e.1+e.1*D e.2) (L*K n/n) := by
    obtain ⟨h₁,h₂,h₃,_,_,_,hp⟩ := hg e hh
    exact ⟨h₁,h₂,h₃,hp⟩
  obtain ⟨I,hI,hm,hfit⟩ := Graph.difference (A:=A) (B:=B) (C:=C) (D:=D) h he h'
  refine ⟨⟨I,x,z⟩,hm,?_,hfit⟩
  intro k hk
  obtain ⟨e,hh,rfl⟩ := mem_image.mp (hI hk)
  obtain ⟨hk',_,_,hn,hx,hz,_⟩ := hg e hh
  exact ⟨hk',hn,hx,hz⟩

theorem bias_of_joined {v e : ℝ} (hv : 0 < v) (hmax : v ≤ 1/10^35)
    (he : v*1000*1000*100000*100*20000*10 ≤ e) :
    ∀ᶠ n : ℕ in atTop, let Y := (n:ℝ)^v
    ∀ (a b c : Vec n) (w : ℤ → ℂ) (S : Finset Triple),
        Small a → Small b → Small c → Input n w →
        S ⊆ triples n → K n^2*radius n ≤ Y^20*S.card →
        (∀ p ∈ S, Joined a b c w Y p) →
          ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-e) ≤ ⟪a,wave n p q r⟫ := by
  filter_upwards [region_eventually hv (by linarith only [hmax]),
    Graph.regime_eventually (by positivity : 0 < v*1000) (by linarith only [hmax]),
    bias_of_rows (by positivity : 0 < v*1000*1000) (by linarith only [hmax]) he] with n h hg hr
  intro Y a b c w S ha hb hc hw hs hm hj
  let L := (n:ℝ)^(v*1000)
  have hL : Y^1000 ≤ L := by
    unfold Y L
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  obtain ⟨T,hT,hsize,hG⟩ := graphs h hL ha hb hc hw hs hm hj
  have hW : (n:ℝ)^(v*1000*1000) = L^1000 := by
    unfold L
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply hr a c T ha hc hT
  · rw [hW]
    exact hsize.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hg.one (by decide)) (Nat.cast_nonneg _))
  · rw [hW]
    intro t ht
    obtain ⟨x,y,z,u,E,hE,hf⟩ := hG t ht
    exact graph_row hg hE hf


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryFromCoupling -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! The progression and incidence argument, starting at Q4. -/

open Coupling

theorem peak_bound {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    (((n:ℝ)^(-(10^11*b)))^2)⁻¹ ≤ unitQ n b := by
  have h0 : 0 ≤ (n:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h0,← Real.rpow_neg h0]
  apply Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  push_cast
  linarith

theorem from_coupling (H : Coupling.Goal) : RecoveryGoal := by
  intro b hb hmax
  let v := (10:ℝ)^20*b
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1/10^35 := by unfold v; linarith only [hmax]
  have he : v*1000*1000*100000*100*20000*10 ≤ 10^48*b := by
    unfold v
    linarith only [hb]
  filter_upwards [H b hb hmax,region_eventually hv (by linarith only [hv']),
    bias_of_joined hv hv' he] with n hQ h hg
  intro a f c ha hf hc D w t _ hw hs hp hcube hmix
  have he := hQ a f c w ha hf hc hw hs hcube hmix
  have hw' := input_real h.hn hw hs
  obtain ⟨S,hS,hm,hj⟩ := joined_triples h he ha (bounded_small hf) (bounded_small hc) hw'
    (fun s => (hp s).trans (peak_bound hb h.hn))
  exact hg a f c (fun i => (w i:ℂ)) S ha (bounded_small hf) (bounded_small hc) hw' hS hm hj


end IndependentPowerAudit.Recovery

end

end

/-! ## Recovery -/

section

namespace IndependentPowerAudit.Recovery

/-- Global quadratic bias of the original real input, with the original free constant phase. -/
theorem recovery_goal : RecoveryGoal :=
  from_coupling Coupling.coupling_goal


end IndependentPowerAudit.Recovery

end
