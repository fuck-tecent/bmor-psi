import Conjectures.TriangleLogSaving.SF9.Sums

/- Nonzero rational frequency gaps. Group pairs by the common divisor
   and the size of the first denominator. In each such group the
   quotients are distinct, with an effective spacing. -/

noncomputable section
open Finset
namespace SquareWindow

lemma pack {α : Type} {S : Finset α} {c R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (f : α → ℝ) (hf : ∀ i ∈ S, |f i - c| ≤ R)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |f i - f j|) :
    (S.card:ℝ) ≤ 2*R/δ + 1 := by
  let a (i : α) := (f i - c + R)/δ
  have ha (i : α) (hi : i ∈ S) : 0 ≤ a i ∧ a i ≤ 2*R/δ := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hf i hi)
    exact ⟨div_nonneg (by linarith) hδ.le, div_le_div_of_nonneg_right (by linarith) hδ.le⟩
  have hin : Set.InjOn (fun i => ⌊a i⌋₊) ↑S := by
    intro i hi j hj he
    by_contra h
    have h₁ := Nat.floor_le (ha i hi).1
    have h₂ := Nat.floor_le (ha j hj).1
    have h₃ := Nat.lt_floor_add_one (a i)
    have h₄ := Nat.lt_floor_add_one (a j)
    change ⌊a i⌋₊ = ⌊a j⌋₊ at he
    rw [he] at h₁ h₃
    have hlt : |a i-a j| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [show a i-a j = (f i-f j)/δ by unfold a; ring,abs_div,abs_of_pos hδ,
      div_lt_iff₀ hδ,one_mul] at hlt
    exact not_lt_of_ge (hg i hi j hj h) hlt
  have hcard : S.card ≤ (range (⌊2*R/δ⌋₊+1)).card :=
    card_le_card_of_injOn _ (fun i hi => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono (ha i hi).2))) hin
  rw [card_range] at hcard
  have hcast : (S.card:ℝ) ≤ (⌊2*R/δ⌋₊:ℝ)+1 := by exact_mod_cast hcard
  exact hcast.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)

lemma real_dist (n m : ℕ) : (Nat.dist n m : ℝ) = |(n:ℝ)-m| := by
  rcases le_total n m with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

def disc (k l : ℕ) (p : ℕ × ℕ) := Nat.dist (k*p.2^2) (l*p.1^2)

def frac (p : ℕ × ℕ) : ℝ := (p.2:ℝ)/p.1

lemma factor_dist (k l g r s : ℕ) :
    disc k l (g*r,g*s) = g^2 * disc k l (r,s) := by
  unfold disc
  dsimp
  rw [show k*(g*s)^2 = g^2*(k*s^2) by ring,
    show l*(g*r)^2 = g^2*(l*r^2) by ring,Nat.dist_mul_left]

lemma cross_ne {r s a b : ℕ} (hr : 1 ≤ r) (hc : r.Coprime s) (hc' : a.Coprime b)
    (he : s*a = b*r) : r = a ∧ s = b := by
  have h1 : r ∣ a := hc.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)
  have h2 : a ∣ r := hc'.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hr he⟩

lemma frac_gap {d e x y g : ℕ} {L : ℝ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd' : (d:ℝ) ≤ 2*L) (hx' : (x:ℝ) ≤ 2*L)
    (hg : d.gcd e = g) (hg' : x.gcd y = g)
    (hne : (d,e) ≠ (x,y)) :
    (g:ℝ)^2/(4*L^2) ≤ |frac (d,e) - frac (x,y)| := by
  have hcross : g^2 ≤ Nat.dist (e*x) (y*d) := by
    obtain ⟨G,r,s,hG,_,hr,_,hc,hdr,hes⟩ := factor_gcd hd he
    obtain ⟨G',a,b,hG',_,_,_,hc',hxa,hyb⟩ := factor_gcd hx hy
    rw [hg] at hG
    rw [hg'] at hG'
    subst G G'
    have hne' : s*a ≠ b*r := by
      intro heq
      obtain ⟨rfl,rfl⟩ := cross_ne hr hc hc' heq
      exact hne (by rw [hdr,hes,hxa,hyb])
    rw [hdr,hes,hxa,hyb,show g*s*(g*a) = g^2*(s*a) by ring,
      show g*b*(g*r) = g^2*(b*r) by ring,Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne hne')
  have h0 : 0 < (d:ℝ) := by positivity
  have h1 : 0 < (x:ℝ) := by positivity
  unfold frac
  dsimp only
  rw [div_sub_div _ _ h0.ne' h1.ne',abs_div,abs_of_pos (mul_pos h0 h1)]
  have hh : (g:ℝ)^2 ≤ (Nat.dist (e*x) (y*d) : ℝ) := by exact_mod_cast hcross
  rw [real_dist] at hh
  push_cast at hh
  rw [mul_comm (d:ℝ) (y:ℝ)]
  refine div_le_div₀ (abs_nonneg _) hh (mul_pos h0 h1) ?_
  calc
    _ ≤ 2*L*(2*L) := by exact mul_le_mul hd' hx' h1.le (h0.le.trans hd')
    _ = _ := by ring


lemma frac_near {k l d e : ℕ} {L K : ℝ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hL : 0 < L) (hd : L ≤ (d:ℝ))
    (hK : (disc k l (d,e):ℝ) ≤ K) :
    |frac (d,e) - Real.sqrt l / Real.sqrt k| ≤ K / L^2 := by
  have hd0 := hL.trans_le hd
  have hk₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl₀ : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ha := Real.one_le_sqrt.mpr hk₀
  have hb := Real.one_le_sqrt.mpr hl₀
  have ha₀ : 0 < Real.sqrt k := by linarith
  have h₁ : 1 ≤ Real.sqrt k * ((e:ℝ)/d * Real.sqrt k + Real.sqrt l) := by
    apply one_le_mul_of_one_le_of_one_le ha
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) h₁)
  rw [← abs_of_pos (show 0 < Real.sqrt k * ((e:ℝ)/d * Real.sqrt k + Real.sqrt l) by positivity),
    ← abs_mul]
  have heq : (frac (d,e) - Real.sqrt l / Real.sqrt k) *
      (Real.sqrt k * ((e:ℝ)/d * Real.sqrt k + Real.sqrt l)) =
      ((k:ℝ)*(e:ℝ)^2 - (l:ℝ)*(d:ℝ)^2)/(d:ℝ)^2 := by
    unfold frac
    dsimp only
    rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ ha₀.ne', show ∀ a b : ℝ, (a-b)*(a+b)=a^2-b^2 by intros; ring,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg l)]
    field_simp
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  unfold disc at hK
  rw [real_dist] at hK
  push_cast at hK
  rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hd0)]
  exact div_le_div₀ hK0 hK (by positivity) (by gcongr)

lemma pack_group {k l g : ℕ} {L K : ℝ} (S : Finset (ℕ × ℕ))
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hg : 1 ≤ g) (hL : 0 < L) (hK : 0 < K)
    (hf : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ L ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ 2*L ∧
      0 < disc k l p ∧ (disc k l p:ℝ) ≤ K ∧ p.1.gcd p.2 = g) :
    (S.card:ℝ) ≤ 9*K/(g:ℝ)^2 := by
  rcases S.eq_empty_or_nonempty with h | ⟨⟨d,e⟩,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hd,he,_,_,hne,hle,hgcd⟩ := hf _ h
  obtain ⟨G,r,s,hG,_,_,_,_,hdr,hes⟩ := factor_gcd (d:=d) (e:=e) hd he
  have hGK : (g:ℝ)^2 ≤ K := by
    have hle' : g^2 ≤ disc k l (d,e) := by
      change d.gcd e = g at hgcd
      rw [hgcd] at hG
      subst G
      change 0 < disc k l (d,e) at hne
      rw [hdr,hes,factor_dist] at hne ⊢
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hne)
    exact le_trans (by exact_mod_cast hle') hle
  have hr (p : ℕ × ℕ) (hp : p ∈ S) : |frac p - Real.sqrt l / Real.sqrt k| ≤ K/L^2 := by
    obtain ⟨_,_,h₁,_,_,h₂,_⟩ := hf p hp
    exact frac_near hk hl hL h₁ h₂
  have hs (p : ℕ × ℕ) (hp : p ∈ S) (q : ℕ × ℕ) (hq : q ∈ S) (hpq : p ≠ q) :
      (g:ℝ)^2/(4*L^2) ≤ |frac p - frac q| := by
    obtain ⟨h₁,h₂,_,h₃,_,_,h₄⟩ := hf p hp
    obtain ⟨h₅,h₆,_,h₇,_,_,h₈⟩ := hf q hq
    exact frac_gap h₁ h₂ h₅ h₆ h₃ h₇ h₄ h₈ hpq
  apply (pack (by positivity) (by positivity) frac hr hs).trans
  field_simp
  linarith


lemma pack_all {k l D : ℕ} {L K : ℝ} (S : Finset (ℕ × ℕ))
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hL : 0 < L) (hK : 0 < K)
    (hf : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ L ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ 2*L ∧
      0 < disc k l p ∧ (disc k l p:ℝ) ≤ K ∧ p.1 ≤ D) :
    (S.card:ℝ) ≤ 18*K := by
  let G (p : ℕ × ℕ) := p.1.gcd p.2
  have hg (p : ℕ × ℕ) (hp : p ∈ S) : G p ∈ Icc 1 D := by
    obtain ⟨h₁,_,_,_,_,_,h₂⟩ := hf p hp
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ h₁,(Nat.gcd_le_left _ h₁).trans h₂⟩
  calc
    _ = ∑ g ∈ Icc 1 D, ∑ _p ∈ S with G _p = g, (1:ℝ) := by
      rw [sum_fiberwise_of_maps_to hg (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ g ∈ Icc 1 D, 9*K*(1/(g:ℝ)^2) := by
      apply sum_le_sum
      intro g hg'
      rw [sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc, mul_one]
      apply pack_group _ hk hl (mem_Icc.mp hg').1 hL hK
      intro p hp
      obtain ⟨hp,hgp⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hf p hp
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hgp⟩
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (recip_sq_one D) hK.le]

lemma log_count {N : ℕ} (hn : 1 ≤ N) :
    ((Nat.log 2 N + 1:ℕ):ℝ) ≤ 1 + 2 * Real.log N := by
  have h := Nat.pow_log_le_self 2 (ne_of_gt hn)
  have h' := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 N)
    (by exact_mod_cast h : (2:ℝ)^Nat.log 2 N ≤ (N:ℝ))
  rw [Real.log_pow] at h'
  push_cast
  nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]

lemma dyadic {α : Type} {S : Finset α} {N : ℕ} {C : ℝ}
    (hn : 1 ≤ N) (hc : 0 ≤ C) (f : α → ℝ) (v : α → ℕ)
    (hv : ∀ i ∈ S, 1 ≤ v i ∧ v i ≤ N)
    (hb : ∀ L : ℝ, 0 < L → ∀ T : Finset α, T ⊆ S →
      (∀ i ∈ T, L ≤ (v i:ℝ) ∧ (v i:ℝ) ≤ 2*L) → ∑ i ∈ T, f i ≤ C) :
    ∑ i ∈ S, f i ≤ (1 + 2 * Real.log N) * C := by
  let J := range (Nat.log 2 N + 1)
  have hm (i : α) (hi : i ∈ S) : Nat.log 2 (v i) ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hv i hi).2))
  rw [← sum_fiberwise_of_maps_to hm f]
  apply le_trans (b := ∑ _j ∈ J, C)
  · apply sum_le_sum
    intro j _
    apply hb ((2:ℝ)^j) (by positivity) _ (filter_subset _ _)
    intro i hi
    obtain ⟨hsi,rfl⟩ := mem_filter.mp hi
    constructor
    · exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt (hv i hsi).1)
    · have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v i)
      rw [pow_succ'] at h'
      exact_mod_cast h'.le
  · rw [sum_const,nsmul_eq_mul]
    unfold J
    rw [card_range]
    exact mul_le_mul_of_nonneg_right (log_count hn) hc

lemma reciprocal_gaps {k l D N : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hD : 1 ≤ D) (hN : 1 ≤ N) (hkn : k ≤ N) (hln : l ≤ N) :
    ∑ p ∈ box D D, 1 / (disc k l p:ℝ) ≤
      (1 + 2*Real.log D) * ((1 + 2*Real.log (N*D^2:ℝ)) * 36) := by
  let S := {p ∈ box D D | 0 < disc k l p}
  have heq : ∑ p ∈ box D D, 1/(disc k l p:ℝ) = ∑ p ∈ S, 1/(disc k l p:ℝ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hz : disc k l p = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
    rw [hz,Nat.cast_zero,div_zero]
  rw [heq,show (N:ℝ)*D^2 = ((N*D^2:ℕ):ℝ) by push_cast; rfl]
  have hlog := Real.log_natCast_nonneg (N*D^2)
  apply dyadic hD (by positivity) _ Prod.fst
    (fun p hp => (box_iff.mp (mem_filter.mp hp).1).1)
  intro L hL T hT ht
  apply dyadic (show 1 ≤ N*D^2 by exact Nat.succ_le_of_lt (by positivity)) (by norm_num) _ (disc k l)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp (hT hp)
    obtain ⟨⟨_,hd⟩,_,he⟩ := box_iff.mp hp
    have h₁ : k*p.2^2 ≤ N*D^2 := by gcongr
    have h₂ : l*p.1^2 ≤ N*D^2 := by gcongr
    refine ⟨hp',?_⟩
    unfold disc
    rcases le_total (k*p.2^2) (l*p.1^2) with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega
  intro K hK U hU hu
  have hc : (U.card:ℝ) ≤ 18*(2*K) := by
    apply pack_all (D:=D) U hk hl hL (by positivity)
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hT (hU hp))
    obtain ⟨⟨h₃,h₄⟩,h₅,_⟩ := box_iff.mp h₁
    exact ⟨h₃,h₅,(ht p (hU hp)).1,(ht p (hU hp)).2,h₂,(hu p hp).2,h₄⟩
  calc
    _ ≤ ∑ _p ∈ U, 1/K := sum_le_sum fun p hp =>
      div_le_div_of_nonneg_left zero_le_one hK (hu p hp).1
    _ ≤ 36 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hK]
      linarith

end SquareWindow
end
