import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearTower

open Finset

namespace BilateralAnchor.Linear

def spanFactor (C R : ℕ) := 4*C^2*R

noncomputable def spanLength (C R H D X : ℕ) : ℝ := (spanFactor C R:ℝ)*H*D/X

variable {ι : Type*}

structure Location (C H X : ℕ) (s : Finset ι) (I : ι → Finset ℕ) : Prop where
  size : s.card * H ≤ C*X
  low : ∀ j ∈ s, ∀ x ∈ I j, X ≤ C*x
  width : ∀ j ∈ s, ∀ x ∈ I j, ∀ z ∈ I j, x ≤ z + C*H

variable {C H X R D : ℕ} {s : Finset ι} {I : ι → Finset ℕ}

theorem Location.approx (h : Location C H X s I) (hc : 1 ≤ C) (hh : 1 ≤ H)
    (hx : 0 < X) {j : ι} (hj : j ∈ s) {x d y : ℕ} (hxi : x ∈ I j)
    (hp : 0 < d) (hd : d ≤ R*D) (hy : y/d ∈ I j) :
    |(y:ℝ)/x-d| ≤ spanLength C R H D X / 2 := by
  have hl := h.low j hj x hxi
  have hx' : 0 < x := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hl; omega)
  have h₀ : d*x ≤ y+2*d*C*H := by
    have h₁ := Nat.mul_le_mul_left d (h.width j hj x hxi _ hy)
    nlinarith only [h₁,Nat.mul_div_le y d, Nat.zero_le (d*C*H)]
  have h₁ : y ≤ d*x+2*d*C*H := by
    have h₂ := Nat.mul_le_mul_left d (h.width j hj _ hy x hxi)
    have h₃ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (y/d))
    have h₄ := Nat.le_mul_of_pos_right d (Nat.mul_pos hc hh)
    nlinarith only [h₂,h₃,h₄]
  have h₂ : |(y:ℝ) - d*x| ≤ 2*d*C*H := by
    rw [abs_le]
    have h₀' : (d:ℝ)*x ≤ y+2*d*C*H := by exact_mod_cast h₀
    have h₁' : (y:ℝ) ≤ d*x+2*d*C*H := by exact_mod_cast h₁
    constructor <;> linarith only [h₀',h₁']
  rw [show (y:ℝ)/x-d = (y-d*x)/x by field_simp, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right h₂ (by positivity)).trans ?_
  unfold spanLength spanFactor
  push_cast
  field_simp
  have ht : d*X ≤ R*D*(C*x) := Nat.mul_le_mul hd hl
  have ht' : (d:ℝ)*X ≤ R*D*(C*x) := by exact_mod_cast ht
  linarith only [ht']

theorem Location.distance (h : Location C H X s I) (hc : 1 ≤ C) (hh : 1 ≤ H)
    (hx : 0 < X) {j : ι} (hj : j ∈ s) {d e y : ℕ}
    (hd : 0 < d ∧ d ≤ R*D) (he : 0 < e ∧ e ≤ R*D)
    (hyd : y/d ∈ I j) (hye : y/e ∈ I j) :
    (d:ℝ)-e ≤ spanLength C R H D X := by
  have h₁ := h.approx hc hh hx hj hyd hd.1 hd.2 hyd
  have h₂ := h.approx hc hh hx hj hyd he.1 he.2 hye
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

def targets (T : Finset ℕ) (y : ℕ) (S : Finset ℕ) :=
  T.filter fun d => y/d ∈ S

def touched (s : Finset ι) (I : ι → Finset ℕ) (T : Finset ℕ) (y : ℕ) :=
  s.filter fun j => (targets T y (I j)).Nonempty

theorem coverage (s : Finset ι) (I : ι → Finset ℕ) (T : Finset ℕ) (y : ℕ)
    (h : ∀ d ∈ T, ∃ j ∈ s, y/d ∈ I j) :
    T.card ≤ ∑ j ∈ touched s I T y, (targets T y (I j)).card := by
  have ht : T ⊆ (touched s I T y).biUnion (fun j => targets T y (I j)) := by
    intro d hd
    obtain ⟨j,hj,hy⟩ := h d hd
    have hm : d ∈ targets T y (I j) := mem_filter.mpr ⟨hd,hy⟩
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,d,hm⟩,hm⟩
  exact (card_le_card ht).trans card_biUnion_le

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

variable {ι : Type*}

structure Visits (D R P y : ℕ) (T : Finset ℕ) (s : Finset ι)
    (I : ι → Finset ℕ) : Prop where
  many : D ≤ P*T.card
  sizes : ∀ d ∈ T, 0 < d ∧ d ≤ R*D
  cover : ∀ d ∈ T, ∃ j ∈ s, y/d ∈ I j

def spread (C R P : ℕ) := P * spanFactor C R * C

variable {C H X D R P y : ℕ} {T : Finset ℕ} {s : Finset ι} {I : ι → Finset ℕ}

theorem spread_pos (hc : 1 ≤ C) (hr : 1 ≤ R) (hp : 1 ≤ P) :
    0 < spread C R P := by unfold spread spanFactor; positivity

theorem span_ge (_hc : 1 ≤ C) (_hr : 1 ≤ R) (_hp : 1 ≤ P) (hx : 0 < X)
    (hs : 3*C*P*X ≤ H*D) : 3*(spread C R P:ℝ) ≤ spanLength C R H D X := by
  rw [spanLength,le_div_iff₀ (by positivity)]
  unfold spread
  exact_mod_cast (show 3*(P*spanFactor C R*C)*X ≤ spanFactor C R*H*D by
    nlinarith only [Nat.mul_le_mul_left (spanFactor C R) hs])

theorem Visits.width (v : Visits D R P y T s I) (h : Location C H X s I)
    (hc : 1 ≤ C) (hh : 1 ≤ H) (hx : 0 < X) {j : ι} (hj : j ∈ s)
    (d : ℕ) (hd : d ∈ targets T y (I j)) (e : ℕ) (he : e ∈ targets T y (I j)) :
    (d:ℝ)-e ≤ spanLength C R H D X := by
  obtain ⟨hd',hyd⟩ := mem_filter.mp hd
  obtain ⟨he',hye⟩ := mem_filter.mp he
  exact h.distance hc hh hx hj (v.sizes d hd') (v.sizes e he') hyd hye

theorem Visits.large (v : Visits D R P y T s I) (h : Location C H X s I)
    (hc : 1 ≤ C) (hh : 1 ≤ H) (hx : 0 < X) (hd : 0 < D)
    (hr : 1 ≤ R) (hp : 1 ≤ P) (hs : 3*C*P*X ≤ H*D) :
    X ≤ 2*P*spanFactor C R*H*(touched s I T y).card := by
  let J := touched s I T y
  have hz := spread_pos hc hr hp
  have hl : 1 ≤ spanLength C R H D X := by
    have ha : (1:ℝ) ≤ spread C R P := by exact_mod_cast hz
    linarith only [ha,span_ge hc hr hp hx hs]
  have hu (j : ι) (hj : j ∈ J) :
      ((targets T y (I j)).card:ℝ) ≤ 2*spanLength C R H D X :=
    (card_width_nat _ _ (zero_le_one.trans hl) (v.width h hc hh hx (mem_filter.mp hj).1)).trans
      (by linarith only [hl])
  have ht : (T.card:ℝ) ≤ J.card*(2*spanLength C R H D X) := by
    have hv := sum_le_sum hu
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at hv
    exact (show (T.card:ℝ) ≤ ((∑ j ∈ J, (targets T y (I j)).card : ℕ):ℝ)
      by exact_mod_cast coverage s I T y v.cover).trans hv
  have he : (D:ℝ) ≤ P*T.card := by exact_mod_cast v.many
  have ha := he.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg P))
  unfold spanLength at ha
  field_simp at ha
  change X ≤ 2*P*spanFactor C R*H*J.card
  exact_mod_cast (show (X:ℝ) ≤ 2*P*spanFactor C R*H*J.card by linarith only [ha])

theorem Visits.thick (v : Visits D R P y T s I) (h : Location C H X s I)
    (hd : 0 < D) (hx : 0 < X) :
    ∃ j ∈ s, spanLength C R H D X ≤ (spread C R P:ℝ) * (targets T y (I j)).card := by
  let J := touched s I T y
  have h₁ : D ≤ P * ∑ j ∈ J, (targets T y (I j)).card :=
    v.many.trans (Nat.mul_le_mul_left _ (coverage s I T y v.cover))
  have hj : J.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, mul_zero] at h₁
    omega
  have h₂ : J.card * H ≤ C*X :=
    (Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))).trans h.size
  have h₃ : J.card*(H*D) ≤ P*C*X * ∑ j ∈ J, (targets T y (I j)).card := by
    nlinarith only [Nat.mul_le_mul h₂ h₁]
  obtain ⟨j,hj',he⟩ := average_mul J hj _ _ _ h₃
  refine ⟨j,(mem_filter.mp hj').1,?_⟩
  rw [spanLength,div_le_iff₀ (by positivity)]
  unfold spread
  exact_mod_cast (show spanFactor C R*H*D ≤ P*spanFactor C R*C * (targets T y (I j)).card * X by
    nlinarith only [Nat.mul_le_mul_left (spanFactor C R) he])

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

variable {ι : Type*}

def Resonance (A Q H X : ℕ) (E : ℝ) (s : Finset ι)
    (I : ι → Finset ℕ) (α : ι → ℝ) : Prop :=
  ∃ J : Finset ι, J ⊆ s ∧ X ≤ 2*A*H*J.card ∧
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*A*Q ∧
    ∃ τ : ℝ, H*|τ| ≤ 24*(A:ℝ)^2*E*X^2 ∧
      ∀ j ∈ J, ∀ x ∈ I j, Near (q*α j-τ/x) (26*(A:ℝ)^2*E)

private theorem transfer_one (A q Q d y x : ℕ) (L E γ c α : ℝ) (z : ℤ)
    (ha : 1 ≤ A) (hq : q ≤ 2*A) (he : 0 ≤ E)
    (hL : L*|γ| ≤ 24*(A:ℝ)^2*E)
    (hd : |(y:ℝ)/x-d| ≤ L/2) (hγ : γ = q*c-z)
    (h : Near (Q*α-d*c) E) :
    Near (((q*Q:ℕ):ℝ)*α-y*γ/x) (26*(A:ℝ)^2*E) := by
  have hl : |(d-(y:ℝ)/x)*γ| ≤ 24*(A:ℝ)^2*E := by
    rw [abs_mul,abs_sub_comm]
    have h' := (abs_nonneg _).trans hd
    exact (mul_le_mul_of_nonneg_right (hd.trans (by linarith only [h'])) (abs_nonneg γ)).trans hL
  have hq' : (q:ℝ) ≤ 2*(A:ℝ)^2 := by
    exact_mod_cast (hq.trans (Nat.mul_le_mul_left _ (le_self_pow₀ ha (by decide : 2 ≠ 0))))
  have hf := ((h.scale q).add_int ((d:ℤ)*z)).add (Near.of_abs hl)
  refine (show Near (((q*Q:ℕ):ℝ)*α-y*γ/x) (q*E+24*(A:ℝ)^2*E) from ?_).mono ?_
  · convert hf using 1
    push_cast
    rw [hγ]
    ring
  · linarith only [mul_le_mul_of_nonneg_right hq' he]

theorem readout (C H X D R P Q y : ℕ) (T : Finset ℕ) (s : Finset ι)
    (I : ι → Finset ℕ) (α : ι → ℝ) (E c : ℝ) (h : Location C H X s I)
    (v : Visits D R P y T s I) (hc : 1 ≤ C) (hh : 1 ≤ H) (hx : 0 < X)
    (hd : 0 < D) (hr : 1 ≤ R) (hp : 1 ≤ P) (hq : 0 < Q) (hy : y ≤ R*D*X)
    (hs : 3*C*P*X ≤ H*D) (he : 0 ≤ E) (hsm : 100*(spread C R P:ℝ)^2 * E ≤ 1)
    (hf : ∀ d ∈ T, ∀ j ∈ s, y/d ∈ I j → Near (Q*α j-d*c) E) :
    Resonance (spread C R P) Q H X E s I α := by
  let A := spread C R P
  let L := spanLength C R H D X
  have ha : 1 ≤ A := spread_pos hc hr hp
  have hl : 3*(A:ℝ) ≤ L := span_ge hc hr hp hx hs
  have hl' : 0 ≤ L := (by positivity : 0 ≤ 3*(A:ℝ)).trans hl
  obtain ⟨j,hj,hj'⟩ := v.thick h hd hx
  have ht : 3 ≤ (targets T y (I j)).card := by
    apply le_of_mul_le_mul_left _ (show 0 < A from ha)
    rw [mul_comm]
    exact_mod_cast hl.trans hj'
  have hn (d : ℕ) (hd : d ∈ targets T y (I j)) : Near (d*c-Q*α j) E := by
    obtain ⟨hd',hy'⟩ := mem_filter.mp hd
    simpa only [neg_sub] using (hf d hd' j hj hy').neg
  obtain ⟨q,hq₀,hq',z,hz⟩ := vinogradov _ A L c (Q*α j) E ha ht hl' hj'
    (v.width h hc hh hx hj) he hsm hn
  let γ := q*c-z
  refine ⟨touched s I T y,filter_subset ..,(v.large h hc hh hx hd hr hp hs).trans ?_,
    q*Q,Nat.mul_pos hq₀ hq,Nat.mul_le_mul_right _ hq',y*γ,?_,?_⟩
  · unfold spread
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by nlinarith only [Nat.le_mul_of_pos_right (P * spanFactor C R) hc]))
  · have hy' : y ≤ spanFactor C R*D*X := by
      have hb : R ≤ spanFactor C R := by
        unfold spanFactor
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact hy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
    rw [abs_mul,Nat.abs_cast]
    calc
      _ ≤ H*((spanFactor C R:ℝ)*D*X*|γ|) := by
        have hy₀ : (y:ℝ) ≤ (spanFactor C R:ℝ)*D*X := by exact_mod_cast hy'
        gcongr
      _ = L * |γ| * X^2 := by unfold L spanLength; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by positivity)
  · intro i hi x hxi
    obtain ⟨hi',d,hd'⟩ := mem_filter.mp hi
    obtain ⟨hd₀,hyd⟩ := mem_filter.mp hd'
    exact transfer_one A q Q d y x L E γ c (α i) z ha hq' he hz
      (h.approx hc hh hx hi' hxi (v.sizes d hd₀).1 (v.sizes d hd₀).2 hyd) rfl
      (hf d hd₀ i hi' hyd)

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

variable {ι : Type*}

def pathLoss (B k : ℕ) := (2*B^(k+1))^k

def inverseLoss (C B k : ℕ) := spread C (2^k) (pathLoss B k)

noncomputable def inverseError (B k : ℕ) (E : ℝ) := (2*B:ℝ)^k*E

private theorem window_labels (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (hw : Windows s I) : ∃ g : ℕ → ℝ, ∀ j ∈ s, ∀ x ∈ I j, g x = α j := by
  have hn (x : ℕ) (hx : x ∈ s.biUnion I) :
      ∃ c : ℝ, ∀ j ∈ s, x ∈ I j → c = α j := by
    obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp hx
    exact ⟨α k,fun j hj h => congrArg α (hw.unique _ hk _ hj x hx' h)⟩
  choose! g hg using hn
  exact ⟨g, fun j hj x hx => hg x (mem_biUnion.mpr ⟨j,hj,hx⟩) j hj hx⟩

/-- Finite inverse theorem for a short factor convolution with linear
phases. Neither the long factor nor the selected frequencies have a
regularity or equidistribution hypothesis. -/
theorem inverse (C M X Y H J B k : ℕ) (E : ℝ) (s : Finset ι)
    (I : ι → Finset ℕ) (α : ι → ℝ) (a b : ℕ → ℂ)
    (hc : 0 < C) (hm : 0 < M) (hx : 0 < X) (hh : 0 < H) (hk : 0 < k)
    (he : radius C M H ≤ 1) (hy : Y*M ≤ C*X)
    (hw : Windows s I) (hI : ∀ j ∈ s, I j ⊆ range X) (hl : Location C H X s I)
    (ha : ∀ m ∈ band M, ‖a m‖ ≤ C) (hb : ∀ l ∈ range Y, ‖b l‖ ≤ C)
    (hp : (X:ℝ) ≤ C * ∑ j ∈ s, ‖shortPeak M Y I α a b j‖)
    (hr : Iterations M (initial C) J B k (radius C M H) E)
    (hdeep : 3*C*pathLoss B k*X ≤ H*M^k)
    (hsmall : 100*(inverseLoss C B k:ℝ)^2 * inverseError B k E ≤ 1) :
    Resonance (inverseLoss C B k) (B^k) H X (inverseError B k E) s I α := by
  let U := s.biUnion I
  have hu : U ⊆ range X := by
    intro x h
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h
    exact hI j hj hx'
  obtain ⟨g,hg⟩ := window_labels s I α hw
  have hi := peak_incidence C M X Y H s I α a b g U hc hm hx hh he hl.size hy hw hu
    (fun j hj x h => ⟨mem_biUnion.mpr ⟨j,hj,h⟩,hg j hj x h⟩) ha hb hp
  obtain ⟨f,S,hs,hS,hp'⟩ := tower X M (initial C) J B k (radius C M H) E g U
    hm hx hk hu hi hr
  obtain ⟨y,hy'⟩ := hs
  obtain ⟨Q,P,η,hq,hQ,hP,hη,ht⟩ := hp'
  obtain ⟨T,hT⟩ := ht y hy'
  have hv : Visits (M^k) (2^k) (pathLoss B k) y T s I := by
    refine ⟨hT.many.trans (Nat.mul_le_mul_right _ hP),?_,?_⟩
    · intro d hd
      rw [← mul_pow]
      exact ⟨(pow_pos hm k).trans_le (hT.bounds d hd).1,(hT.bounds d hd).2.1⟩
    · exact fun d hd => mem_biUnion.mp (hT.back d hd).1
  have hy₀ : y ≤ 2^k * M^k * X := by
    rw [← mul_pow]
    exact (mem_range.mp (hS hy')).le
  have hf (d : ℕ) (hd : d ∈ T) (j : ι) (hj : j ∈ s) (h : y/d ∈ I j) :
      Near (Q*α j-d*f y) (inverseError B k E) := by
    rw [← hg j hj (y/d) h]
    exact (hT.back d hd).2.mono hη
  have hb' := hr.pos
  have he' := hr.err
  have hv' := readout C H X (M^k) (2^k) (pathLoss B k) Q y T s I α
    (inverseError B k E) (f y) hl hv hc hh hx (pow_pos hm _)
    (by exact pow_pos (by decide : 0 < 2) k)
    (show 0 < pathLoss B k by unfold pathLoss; positivity) hq hy₀ hdeep
    (by unfold inverseError; positivity) hsmall hf
  obtain ⟨S',hs',hd',q,hq₀,hq₁,hτ⟩ := hv'
  exact ⟨S',hs',hd',q,hq₀,hq₁.trans (Nat.mul_le_mul_left _ hQ),hτ⟩

end BilateralAnchor.Linear
