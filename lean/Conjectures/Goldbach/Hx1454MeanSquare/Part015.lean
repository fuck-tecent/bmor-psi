import Conjectures.Goldbach.Hx1454MeanSquare.Part012
import Conjectures.Goldbach.Hx1454MeanSquare.Part014
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.OrbitReturns -/
section
namespace HXMS19.Collision

open AddCircle Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem orbit_returns (M : ℕ) (θ φ : AddCircle (1:ℝ)) {R : ℝ} (hr : 0 ≤ R) :
    ∑ m ∈ range M, (((range M).filter (fun n =>
      ‖m • θ - n • θ‖ ≤ R ∧ ‖m • (-φ) - n • (-φ)‖ ≤ R)).card:ℝ) ≤
      (M:ℝ) * (1 + 2 * (((range M).filter (fun z =>
        0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R)).card:ℝ)) := by
  let S := (range M).filter (fun z => 0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R)
  let N (m : ℕ) := (range M).filter (fun n =>
    ‖m • θ - n • θ‖ ≤ R ∧ ‖m • (-φ) - n • (-φ)‖ ≤ R)
  have gap {i j : ℕ} (hij : j < i) (hi : i < M) (hθ : ‖i • θ - j • θ‖ ≤ R)
      (hφ : ‖i • (-φ) - j • (-φ)‖ ≤ R) : i - j ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_pos_of_lt hij, ?_, ?_⟩
    · rw [sub_nsmul θ hij.le, ← sub_eq_add_neg]
      exact hθ
    · have h : ‖(i - j) • (-φ)‖ ≤ R := by
        rw [sub_nsmul (-φ) hij.le, ← sub_eq_add_neg]
        exact hφ
      simpa only [smul_neg, norm_neg] using h
  have bound (m : ℕ) (hm : m ∈ range M) : (N m).card ≤ 1 + 2 * S.card := by
    have hdiag : m ∈ N m := mem_filter.mpr ⟨hm, by simp [hr]⟩
    let T := (N m).erase m
    have hlo : (T.filter (fun n => n < m)).card ≤ S.card := by
      apply card_le_card_of_injOn (fun n => m - n)
      · intro n hn
        obtain ⟨hnT, hnm⟩ := mem_filter.mp hn
        obtain ⟨_, hθ, hφ⟩ := mem_filter.mp (mem_erase.mp hnT).2
        exact gap hnm (mem_range.mp hm) hθ hφ
      · intro a ha b hb hab
        have ham := (mem_filter.mp ha).2
        have hbm := (mem_filter.mp hb).2
        dsimp only at hab
        omega
    have hhi : (T.filter (fun n => ¬ n < m)).card ≤ S.card := by
      apply card_le_card_of_injOn (fun n => n - m)
      · intro n hn
        obtain ⟨hnT, hnm⟩ := mem_filter.mp hn
        obtain ⟨hne, hnN⟩ := mem_erase.mp hnT
        obtain ⟨hnM, hθ, hφ⟩ := mem_filter.mp hnN
        rw [← dist_eq_norm, dist_comm, dist_eq_norm] at hθ hφ
        exact gap (by omega) (mem_range.mp hnM) hθ hφ
      · intro a ha b hb hab
        have ham := (mem_filter.mp ha).2
        have hbm := (mem_filter.mp hb).2
        dsimp only at hab
        omega
    have hparts := card_filter_add_card_filter_not (s := T) (fun n => n < m)
    have hcard : T.card + 1 = (N m).card := card_erase_add_one hdiag
    omega
  calc
    ∑ m ∈ range M, ((N m).card : ℝ) ≤ ∑ _m ∈ range M, (1 + 2 * (S.card : ℝ)) := by
      refine sum_le_sum fun m hm => ?_
      exact_mod_cast bound m hm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end HXMS19.Collision
end

/- Goldbach19.TranslatePairs -/
section
namespace HXMS19.Collision

open Finset

private theorem separate {a b l k u : ℕ} (ha : a ≤ u) (hb : 0 < b) (hl : l < k) :
    a + l*u < b + k*u := by
  have h := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h
  omega

theorem translated_sum (S : Finset (ℕ × ℕ)) (L : ℕ) {H C : ℝ}
    (hh : 0 ≤ H) (hs : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ H ∧ (p.2:ℝ) ≤ H)
    (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hc : ∀ p ∈ S, ∀ q ∈ S, ∀ l < L, C ≤ f (p.1 + l*q.1) (p.2 + l*q.2)) :
    (S.card:ℝ) * L * C ≤
      ∑ a ∈ Icc 0 ⌊H*L⌋₊, ∑ b ∈ Icc 0 ⌊H*L⌋₊, f a b := by
  by_cases hne : S.Nonempty
  · obtain ⟨q,hq,hmax⟩ := exists_max_image S Prod.fst hne
    let I := Icc 0 ⌊H*L⌋₊
    let A := S ×ˢ range L
    let T (a : (ℕ × ℕ) × ℕ) := (a.1.1 + a.2*q.1, a.1.2 + a.2*q.2)
    have hi : Set.InjOn T A := by
      rintro ⟨p,l⟩ hpl ⟨r,k⟩ hrk he
      obtain ⟨hp,_⟩ := mem_product.mp hpl
      obtain ⟨hr,_⟩ := mem_product.mp hrk
      simp only [T, Prod.mk.injEq] at he
      have hel : l = k := by
        rcases lt_trichotomy l k with h|h|h
        · exact False.elim ((separate (hmax p hp) (hs r hr).1 h).ne he.1)
        · exact h
        · exact False.elim ((separate (hmax r hr) (hs p hp).1 h).ne he.1.symm)
      subst k
      exact Prod.ext (Prod.ext (Nat.add_right_cancel he.1) (Nat.add_right_cancel he.2)) rfl
    have hI (a b l : ℕ) (ha : (a:ℝ) ≤ H) (hb : (b:ℝ) ≤ H) (hl : l < L) :
        a+l*b ∈ I := by
      refine mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩
      push_cast
      have h : (l:ℝ)+1 ≤ L := by exact_mod_cast hl
      nlinarith only [ha, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) l),
        mul_le_mul_of_nonneg_left h hh]
    have hsub : A.image T ⊆ I ×ˢ I := by
      intro v hv
      obtain ⟨⟨p,l⟩,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨h,hl⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨hI _ _ _ (hs p h).2.1 (hs q hq).2.1 (mem_range.mp hl),
        hI _ _ _ (hs p h).2.2 (hs q hq).2.2 (mem_range.mp hl)⟩
    let F (r : ℕ × ℕ) := f r.1 r.2
    calc
      _ = ∑ _v ∈ A, C := by rw [sum_const,nsmul_eq_mul]; simp [A,card_product]
      _ ≤ ∑ v ∈ A, F (T v) := by
        apply sum_le_sum
        rintro ⟨p,l⟩ h
        obtain ⟨hp,hl⟩ := mem_product.mp h
        exact hc p hp q hq l (mem_range.mp hl)
      _ = ∑ v ∈ A.image T, F v := (sum_image hi).symm
      _ ≤ ∑ v ∈ I ×ˢ I, F v :=
        sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hf _ _)
      _ = _ := by rw [sum_product]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hf _ _

end HXMS19.Collision
end

/- Goldbach19.OrbitPairs -/
section
namespace HXMS19.Collision

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def relations (S : Finset ℕ) (θ φ : AddCircle (1:ℝ)) (Z : ℝ) :=
  (S ×ˢ S).filter fun p => ‖p.1 • θ - p.2 • φ‖ ≤ 1/(8*Z)

noncomputable def returns (θ φ : AddCircle (1:ℝ)) (U R : ℝ) :=
  (range (⌊U⌋₊ + 1)).filter fun z => 0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R

theorem mem_returns {θ φ : AddCircle (1:ℝ)} {U R : ℝ} {z : ℕ} (hu : 0 ≤ U) :
    z ∈ returns θ φ U R ↔ 0 < z ∧ (z:ℝ) ≤ U ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R := by
  rw [returns,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hu]
  tauto

private theorem rearrange {K L M Z D W : ℝ}
    (hk : 0 ≤ K) (hm : 0 < M) (hz : Z ≤ 2*M*L)
    (h : K*L*(M/2)^2 ≤ (32*D)^2*(M*W)) :
    K*Z ≤ 8192*D^2*W := by
  apply le_of_mul_le_mul_right _ hm
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hk) hm.le]

theorem pair_count (S : Finset ℕ) (θ φ : AddCircle (1:ℝ)) {H Z : ℝ} {L : ℕ}
    (hh : 1 ≤ H) (hz : 0 < Z) (hl : 0 < L)
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H) :
    ((relations S θ φ Z).card:ℝ) * Z ≤ 8192 * (H*L)^2 *
      (1 + 2 * ((returns θ φ (Z/(2*L)) (1/(8*(H*L)))).card:ℝ)) := by
  let M := ⌊Z/(2*L)⌋₊ + 1
  let I := Icc 0 ⌊H*L⌋₊
  let K := relations S θ φ Z
  let F (a b : ℕ) := ‖∑ m ∈ range M, fourier (a:ℤ) (m • θ) *
    fourier (b:ℤ) (m • (-φ))‖^2
  have hp := zero_lt_one.trans_le hh
  have hd : 1 ≤ H*L := one_le_mul_of_one_le_of_one_le hh
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hl.ne'))
  have hb (a : ℕ) (ha : a ∈ I) : (a:ℝ) ≤ H*L :=
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le (by positivity))
  have hm (m : ℕ) (h : m ∈ range M) : (m:ℝ)*L ≤ Z/2 := by
    have h' := (Nat.le_floor_iff (by positivity : 0 ≤ Z/(2*L:ℝ))).mp
      (Nat.lt_succ_iff.mp (mem_range.mp h))
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 2*L)).mp h']
  have hM : Z ≤ 2*(M:ℝ)*L := by
    have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*L)).mp (Nat.lt_floor_add_one (Z/(2*L:ℝ)))
    unfold M
    push_cast
    linarith
  have hK (p : ℕ × ℕ) (h : p ∈ K) : 0 < p.1 ∧ (p.1:ℝ) ≤ H ∧ (p.2:ℝ) ≤ H := by
    obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨(hs _ ha).1,(hs _ ha).2,(hs _ hb').2⟩
  have ht : (K.card:ℝ)*L*((M:ℝ)/2)^2 ≤ ∑ a ∈ I, ∑ b ∈ I, F a b := by
    apply translated_sum K L hp.le hK F (fun _ _ => sq_nonneg _)
    intro p p' q q' l hl'
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact orbit_chord hz hl' hm (mem_filter.mp p').2 (mem_filter.mp q').2
  apply rearrange (Nat.cast_nonneg _) (by unfold M; positivity) hM
  apply ht.trans
  exact (joint_sieve (range M) (fun m => m • θ) (fun m => m • (-φ))
    I I hd hb hb).trans (mul_le_mul_of_nonneg_left (orbit_returns M θ φ
      (by positivity : 0 ≤ 1/(8*(H*L)))) (sq_nonneg _))

end HXMS19.Collision
end

/- Goldbach19.ReturnSum -/
section
namespace HXMS19.Collision

open AddCircle Finset ArcChoice Multiplier

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem count_filter {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card:ℝ) = ∑ a ∈ S, if p a then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem relation_sum {ι : Type} (J : Finset ι) (S : Finset ℕ) (θ : ι → AddCircle (1:ℝ))
    (Z : ℝ) :
    (∑ p ∈ J ×ˢ S, (((J ×ˢ S).filter (fun q =>
        ‖p.2 • θ p.1 - q.2 • θ q.1‖ ≤ 1/(8*Z))).card : ℝ)) =
      ∑ i ∈ J, ∑ j ∈ J, ((relations S (θ i) (θ j) Z).card:ℝ) := by
  simp only [relations,count_filter,sum_product]
  exact sum_congr rfl fun i _ => sum_comm

variable {X : ℕ} {V P δ : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def partnerBound (X : ℕ) (δ V U R : ℝ) : ℝ :=
  (U+4*(X:ℝ)*R) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ))))

noncomputable def returnBound (X : ℕ) (δ V U R : ℝ) : ℝ :=
  (10*U*R + 4*partnerBound X δ V U R) * partnerBound X δ V U R

theorem return_swap (X : ℕ) (J : Finset ℕ) (t x : AddCircle (1:ℝ))
    {U R : ℝ} (hu : 0 < U) :
    (∑ j ∈ J, ((returns x (t + sample X j) U R).card:ℝ)) =
      ∑ z ∈ hits x U R, ((foldedSet X z t J R).card:ℝ) := by
  have h (j : ℕ) : returns x (t + sample X j) U R =
      (hits x U R).filter (fun z => ‖z • (t + sample X j)‖ ≤ R) := by
    ext z
    rw [mem_returns hu.le, mem_filter, mem_hits hu]
    tauto
  simp only [h,foldedSet,count_filter]
  exact sum_comm

theorem partner_bound (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    {U R : ℝ} (hr : 0 < R) (hl : U ≤ 4*(X:ℝ))
    {z : ℕ} (hz : 0 < z) (hz' : (z:ℝ) ≤ U) :
    ((foldedSet X z t J R).card:ℝ) ≤ partnerBound X δ V U R := by
  have hz'' : z ≤ 4*X := by exact_mod_cast hz'.trans hl
  have h := hc.2.2.2.2 z R hz hz'' hr.le
  dsimp only at h
  unfold partnerBound
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [mul_comm (U + _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hz' _) (by positivity)

theorem return_row (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    {i : ℕ} (hi : i ∈ J) {U R : ℝ} (hu : 0 < U) (hr : 0 < R) (hl : U ≤ 4*(X:ℝ)) :
    (∑ j ∈ J, ((returns (t + sample X i) (t + sample X j) U R).card:ℝ)) ≤
      returnBound X δ V U R := by
  have he := critical_multipliers hx hv hc hi hu hr hl
  rw [show 4*(U + 4*(X:ℝ)*R) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))) =
      4*partnerBound X δ V U R by unfold partnerBound; rw [mul_div_assoc]] at he
  rw [return_swap _ _ _ _ hu]
  let S := hits (t + sample X i) U R
  calc
    _ ≤ ∑ _z ∈ S, partnerBound X δ V U R := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hz,hz',_⟩ := (mem_hits hu z).mp hz
      exact partner_bound hx hv hc hr hl hz hz'
    _ = (S.card:ℝ) * partnerBound X δ V U R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by unfold partnerBound; positivity)

end HXMS19.Collision
end

/- Goldbach19.BilinearCount -/
section
namespace HXMS19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def diagonal (D Z : ℝ) : ℝ := if 16384 * D^2 ≤ Z then 0 else 1

private theorem remove_diagonal {K : ℕ} {D Z r : ℝ} (hr : 0 ≤ r)
    (h : (K:ℝ)*Z ≤ 8192 * D^2 * (1+2*r)) :
    (K:ℝ)*Z ≤ 16384 * D^2 * (diagonal D Z + 2*r) := by
  unfold diagonal
  split
  next hz =>
    by_cases hK : K = 0
    · rw [hK,Nat.cast_zero,zero_mul]
      positivity
    have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hK)
    have h' := hz.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 16384 * D^2).trans hz) hk)
    linarith only [h',h]
  next => linarith only [h, show 0 ≤ D^2*(1+2*r) by positivity]

variable {X L : ℕ} {V P δ H Z : ℝ} {J S : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def rowCost (X : ℕ) (δ V H Z : ℝ) (L : ℕ) : ℝ :=
  returnBound X δ V (Z/(2*L)) (1/(8*(H*L)))

theorem all_relations (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H) :
    (∑ i ∈ J, ∑ j ∈ J, ((relations S (t + sample X i) (t + sample X j) Z).card:ℝ)) * Z ≤
      (J.card:ℝ) * (16384 * (H*L)^2 *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L)) := by
  have hp := zero_lt_one.trans_le hh
  have hz' := zero_lt_one.trans_le hz
  let θ (i : ℕ) := t + sample X i
  let W (i j : ℕ) := ((returns (θ i) (θ j) (Z/(2*L)) (1/(8*(H*L)))).card:ℝ)
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ J, 16384 * (H*L)^2 * (diagonal (H*L) Z + 2*W i j) := by
      refine sum_le_sum fun j _ => ?_
      exact remove_diagonal (Nat.cast_nonneg _) (pair_count S (θ i) (θ j) hh hz' hl hs)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum]
      have hr : ∑ j ∈ J, W i j ≤ rowCost X δ V H Z L :=
        return_row hx hv hc hi (by positivity) (by positivity) hu
      gcongr

noncomputable def pairing (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (ρ : ℕ → ℂ)
    (S E : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ i ∈ J, ρ i * ∑ s ∈ S, ∑ m ∈ E,
    a s * b m * fourier ((s*m:ℕ):ℤ) (t + sample X i)

noncomputable def cost (B D : ℝ) (E : Finset ℕ) (b : ℕ → ℂ) :=
  524288 * (∑ m ∈ E, ‖b m‖^2) * B^2 * D^2

theorem pairing_bound {ρ : ℕ → ℂ} {E : Finset ℕ} {a b : ℕ → ℂ} {B : ℝ}
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖pairing X t J ρ S E a b‖^2 ≤
      cost B (H*L) E b * J.card *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  have he := bilinear J (fun i => t + sample X i) ρ S E a b hz hρ ha hm
  rw [relation_sum J S (fun i => t + sample X i) Z] at he
  have hf := mul_le_mul_of_nonneg_left (all_relations hx hv hc hh hz hl hu hs)
    (by positivity : 0 ≤ 32 * (∑ m ∈ E, ‖b m‖^2) * B^2)
  apply he.trans
  unfold cost
  linarith only [hf]

private theorem absorb {N v D Z W C : ℝ} (hn : 0 < N)
    (h : (N*v)^2 ≤ C*N*(N*diagonal D Z + 2*W))
    (hd : 16384*D^2 ≤ Z ∨ 2*C ≤ v^2) :
    N*v^2 ≤ 4*C*W := by
  apply le_of_mul_le_mul_left _ hn
  unfold diagonal at h
  split at h
  · linarith only [h, sq_nonneg (N*v)]
  next h' =>
    have h'' := hd.resolve_left h'
    linarith only [h,mul_le_mul_of_nonneg_left h'' (sq_nonneg N)]

theorem bilinear_count {ρ : ℕ → ℂ} {E : Finset ℕ} {a b : ℕ → ℂ} {B v : ℝ}
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hv' : 0 < v)
    (hpair : (J.card:ℝ)*v ≤ ‖pairing X t J ρ S E a b‖)
    (hd : 16384*(H*L)^2 ≤ Z ∨ 2*cost B (H*L) E b ≤ v^2) :
    (J.card:ℝ)*v^2 ≤ 4*cost B (H*L) E b * rowCost X δ V H Z L := by
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  exact absorb hn ((pow_le_pow_left₀ (by positivity) hpair 2).trans
    (pairing_bound hx hv hc hh hz hl hu hs hρ ha hm)) hd

end HXMS19.Collision
end
