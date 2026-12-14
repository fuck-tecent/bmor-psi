import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolLayers
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolFinalPrime

/-!
SPDX-License-Identifier: Apache-2.0
Subtracting the part excluded by the third marked factor.
This subtraction takes place inside the finite majorant after applying
the prime number theorem. It needs no lower bound for any last-prime count.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Pool
open Finset ChenP3

def clippedZ (N : ℕ) (x y : ℝ) :=
  avg N y (1-x-3*y) (fun z => if z < a then full5T N x y z else 0)

def clippedY (N : ℕ) (x : ℝ) :=
  avg N x ((1-x)/4) (clippedZ N x)

def clipped (N : ℕ) :=
  avg N b (1/5) (clippedY N)

private theorem avg_le {N : ℕ} (hN : 1 < (N:ℝ)) (l u : ℝ) {f g : ℝ → ℝ}
    (h : ∀ x, f x ≤ g x) : avg N l u f ≤ avg N l u g := by
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h _)
    (wp_nonneg hN (mem_primeBlock.mp hp).1.pos)

private theorem avg_add_le {N : ℕ} (hN : 1 < (N:ℝ)) {l l' u u' : ℝ}
    (hl : l ≤ l') (hu : u' ≤ u) {f g h : ℝ → ℝ}
    (hm : ∀ x, f x ≤ g x) (hc : ∀ x, l' ≤ x → x < u' → f x + h x ≤ g x) :
    avg N l u f + avg N l' u' h ≤ avg N l u g := by
  have hs : primeBlock N l' u' ⊆ primeBlock N l u := by
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := (mem_block hN).mp hp
    exact (mem_block hN).mpr ⟨hp,hl.trans h₁,h₂.trans_le hu⟩
  rw [add_comm,← le_sub_iff_add_le]
  unfold avg
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,h₁,h₂⟩ := (mem_block hN).mp hp
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc _ h₁ h₂]) (wp_nonneg hN hp.pos)
  · intro p hp _
    rw [← mul_sub]
    exact mul_nonneg (wp_nonneg hN (mem_primeBlock.mp hp).1.pos) (sub_nonneg.mpr (hm _))

private theorem T_le {N : ℕ} (hN : 1 < (N:ℝ)) (x y z : ℝ) :
    cut5T N x y z ≤ full5T N x y z := by
  refine avg_le hN _ _ (fun t => ?_)
  unfold poly5
  have hh : 0 ≤ (x-1/5)^2 + (y-1/5)^2 + (z-1/5)^2 +
      (t-1/5)^2 + (1-x-y-z-t-1/5)^2 := by positivity
  linarith only [hh]

private theorem clipT_le {N : ℕ} (hN : 1 < (N:ℝ)) (x y z : ℝ) :
    (if z < a then full5T N x y z else 0) ≤ full5T N x y z := by
  split
  · exact le_rfl
  · refine le_trans ?_ (T_le hN x y z)
    exact sum_nonneg fun p hp => mul_nonneg (wp_nonneg hN (mem_primeBlock.mp hp).1.pos)
      (by norm_num)

private theorem clipZ_le {N : ℕ} (hN : 1 < (N:ℝ)) (x y : ℝ) :
    clippedZ N x y ≤ full5Z N x y := avg_le hN _ _ (clipT_le hN x y)

private theorem clipY_le {N : ℕ} (hN : 1 < (N:ℝ)) (x : ℝ) :
    clippedY N x ≤ full5Y N x := avg_le hN _ _ (clipZ_le hN x)

private theorem clipZ_add {N : ℕ} (hN : 1 < (N:ℝ)) {x y : ℝ} (hy : y ≤ a) :
    clippedZ N x y + cut5Z N x y ≤ full5Z N x y := by
  refine avg_add_le hN hy le_rfl (clipT_le hN x y) ?_
  intro z hz _
  simp only [ite_eq_right (not_lt.mpr hz),zero_add]
  exact T_le hN x y z

private theorem clipY_add {N : ℕ} (hN : 1 < (N:ℝ)) {x : ℝ} (hx : b ≤ x) :
    clippedY N x + cut5Y N x ≤ full5Y N x := by
  have ha : 1 < b + 4*a := by norm_num [a,b]
  have hu : (1-a-x)/3 ≤ (1-x)/4 := by linarith
  refine avg_add_le hN le_rfl hu (clipZ_le hN x) ?_
  exact fun y _ hy => clipZ_add hN (by linarith)

theorem clipped_le {N : ℕ} (hN : 1 < (N:ℝ)) :
    clipped N ≤ full5 N - cut5 N := by
  rw [le_sub_iff_add_le]
  have hu : (1-a)/4 ≤ 1/5 := by norm_num [a]
  refine avg_add_le hN le_rfl hu (clipY_le hN) ?_
  exact fun _ hx _ => clipY_add hN hx

end WuChen.Pool
end

/-!
SPDX-License-Identifier: Apache-2.0
Uniform upper bounds for the families of five and six primes.
The remaining primes are ordered, so no factorial is removed here.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Pool
open Finset Filter ChenP3
open scoped Classical

private theorem empty_fiber {α : Type} {N : ℕ} {s : Finset α} (h : ∀ t ∈ s, False) :
    scale N * (s.card:ℝ) ≤ 0 := by
  have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr h
  simp [hs]

set_option maxHeartbeats 800000 in
private theorem blocks5 {N : ℕ} (hN : 1 < (N:ℝ)) {s : Family 2} (hs : s ∈ pool 2 N) :
    s.1 ∈ primeBlock N b (1/5) ∧
    s.2.1 ∈ primeBlock N (xp N (s.1)) ((1-xp N (s.1))/4) ∧
    s.2.2.1 ∈ primeBlock N (xp N (s.2.1)) (1-xp N (s.1)-3*xp N (s.2.1)) ∧
    s.2.2.2 0 ∈ primeBlock N (xp N (s.2.1)) (1-xp N (s.1)-2*xp N (s.2.1)-xp N (s.2.2.1)) := by
  rcases s with ⟨x,y,z,w⟩
  obtain ⟨_,px,py,pz,hx,hxy,hyz,_,hw,hprod⟩ := mem_filter.mp hs
  obtain ⟨pt,hyt⟩ := hw 0
  obtain ⟨pu,hyu⟩ := hw 1
  have hlog := (le_xp hN px.pos).mpr hx
  have h1 := xp_mono hN px.pos hxy
  have h2 := xp_mono hN py.pos hyz
  have h3 := xp_mono hN py.pos hyt
  have h4 := xp_mono hN py.pos hyu
  have hx₀ : 0 < x := px.pos
  have hy₀ : 0 < y := py.pos
  have hz₀ : 0 < z := pz.pos
  have ht₀ : 0 < (w 0) := pt.pos
  have hu₀ : 0 < (w 1) := pu.pos
  have hm : x*y*z*(w 0)*(w 1) < N := by
    simpa only [Fin.prod_univ_two,mul_assoc] using hprod
  have hs := xp_mono hN (by positivity) hm
  rw [xp_self hN] at hs
  rw [xp_mul N (x := x*y*z*(w 0)) (y := (w 1)) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x*y*z) (y := (w 0)) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x*y) (y := z) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x) (y := y) (by positivity) (by positivity)] at hs
  refine ⟨
    (mem_block hN).mpr ⟨px,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨py,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨pz,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨pt,by linarith,by linarith⟩⟩

private theorem weight5 {N : ℕ} {A : ℝ} (hA : 1 < A) {x y z t : ℕ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pt : 0 < t)
    (hx : b ≤ xp N x) (hy : b ≤ xp N y) (hz : b ≤ xp N z) (ht : b ≤ xp N t)
    (he : b ≤ 1-xp N x-xp N y-xp N z-xp N t) :
    A / (↑(x*y*z*t)*(1-xp N x-xp N y-xp N z-xp N t)) ≤
      A*wp N x*wp N y*wp N z*wp N t*
        poly5 (xp N x) (xp N y) (xp N z) (xp N t) := by
  have hA₀ := zero_lt_one.trans hA
  have hx₀ := b_pos.trans_le hx
  have hy₀ := b_pos.trans_le hy
  have hz₀ := b_pos.trans_le hz
  have ht₀ := b_pos.trans_le ht
  have he₀ := b_pos.trans_le he
  calc
    _ = A*wp N x*wp N y*wp N z*wp N t*
        (1/(xp N x*xp N y*xp N z*xp N t*(1-xp N x-xp N y-xp N z-xp N t))) := by
      unfold wp
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (five_bounds hx hy hz ht he).2 (by unfold wp; positivity)

set_option maxHeartbeats 800000 in
private theorem count5 {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((pool 2 N).card:ℝ) ≤ A * clipped N := by
  rw [clipped]
  refine avg_fiber hN (fun s : Family 2 => s.1) ?_ ?_
  · intro s hs
    exact (blocks5 hN hs).1
  intro x px hx hx'
  have hx₀ := px.pos
  rw [clippedY]
  refine avg_fiber hN (fun s : Family 2 => s.2.1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨hs,rfl⟩ := hs
    exact (blocks5 hN hs).2.1
  intro y py hy hy'
  have hy₀ := py.pos
  rw [clippedZ]
  refine avg_fiber hN (fun s : Family 2 => s.2.2.1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨hs,rfl⟩,rfl⟩ := hs
    exact (blocks5 hN hs).2.2.1
  intro z pz hz hz'
  have hz₀ := pz.pos
  by_cases hza : xp N z < a
  case neg =>
    simp only [ite_eq_right hza,mul_zero]
    apply empty_fiber
    intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨hs,_⟩,_⟩,rfl⟩ := hs
    obtain ⟨_,_,_,ps,_,_,_,ha,_⟩ := mem_filter.mp hs
    exact hza ((xp_lt hN ps.pos).mpr ha)
  simp only [ite_eq_left hza]
  rw [full5T]
  refine avg_fiber hN (fun s : Family 2 => s.2.2.2 0) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩ := hs
    exact (blocks5 hN hs).2.2.2
  intro t pt ht ht'
  have ht₀ := pt.pos
  have he : b ≤ 1-xp N x-xp N y-xp N z-xp N t := by linarith
  have hm : xp N (x*y*z*t) + (1-xp N x-xp N y-xp N z-xp N t) ≤ 1 := by
    rw [xp_mul N (x := x*y*z) (y := t) (by positivity) (by positivity)]
    rw [xp_mul N (x := x*y) (y := z) (by positivity) (by positivity)]
    rw [xp_mul N (x := x) (y := y) (by positivity) (by positivity)]
    linarith
  refine (hp.count hN _ (fun s : Family 2 => s.2.2.2 1) (by positivity) he hm ?_ ?_).trans ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hs
    obtain ⟨_,_,_,_,_,_,_,_,hw,hm⟩ := mem_filter.mp hs
    exact ⟨(hw 1).1,by simpa only [Fin.prod_univ_two,mul_assoc] using hm⟩
  · intro s hs q hq heq
    simp only [Finset.mem_coe,mem_filter] at hs hq
    rcases s with ⟨x₁,y₁,z₁,w₁⟩
    rcases q with ⟨x₂,y₂,z₂,w₂⟩
    simp only [Prod.mk.injEq]
    refine ⟨hs.1.1.1.2.trans hq.1.1.1.2.symm,
      hs.1.1.2.trans hq.1.1.2.symm,
      hs.1.2.trans hq.1.2.symm,?_⟩
    funext i
    fin_cases i
    · exact hs.2.trans hq.2.symm
    · exact heq
  · exact weight5 hA hx₀ hy₀ hz₀ ht₀ hx (by linarith) (by linarith) (by linarith) he

theorem pool_two : ∀ᶠ N : ℕ in atTop,
    ((pool 2 N).card:ℝ) ≤ 2*(9477/1000000) * ((N:ℝ)/Real.log N) := by
  refine to_card (full5_tendsto.sub cut5_tendsto) five_volume_bound ?_
  intro N hN A hA hp
  exact (count5 hN hA hp).trans (mul_le_mul_of_nonneg_left (clipped_le hN)
    (zero_lt_one.trans hA).le)

set_option maxHeartbeats 800000 in
private theorem blocks6 {N : ℕ} (hN : 1 < (N:ℝ)) {s : Family 3} (hs : s ∈ pool 3 N) :
    s.1 ∈ primeBlock N b (1/6) ∧
    s.2.1 ∈ primeBlock N (xp N (s.1)) ((1-xp N (s.1))/5) ∧
    s.2.2.1 ∈ primeBlock N (xp N (s.2.1)) (1-xp N (s.1)-4*xp N (s.2.1)) ∧
    s.2.2.2 0 ∈ primeBlock N (xp N (s.2.1)) (1-xp N (s.1)-3*xp N (s.2.1)-xp N (s.2.2.1)) ∧
    s.2.2.2 1 ∈ primeBlock N (xp N (s.2.1)) (1-xp N (s.1)-2*xp N (s.2.1)-xp N (s.2.2.1)-xp N (s.2.2.2 0)) := by
  rcases s with ⟨x,y,z,w⟩
  obtain ⟨_,px,py,pz,hx,hxy,hyz,_,hw,hprod⟩ := mem_filter.mp hs
  obtain ⟨pt,hyt⟩ := hw 0
  obtain ⟨pu,hyu⟩ := hw 1
  obtain ⟨pv,hyv⟩ := hw 2
  have hlog := (le_xp hN px.pos).mpr hx
  have h1 := xp_mono hN px.pos hxy
  have h2 := xp_mono hN py.pos hyz
  have h3 := xp_mono hN py.pos hyt
  have h4 := xp_mono hN py.pos hyu
  have h5 := xp_mono hN py.pos hyv
  have hx₀ : 0 < x := px.pos
  have hy₀ : 0 < y := py.pos
  have hz₀ : 0 < z := pz.pos
  have ht₀ : 0 < (w 0) := pt.pos
  have hu₀ : 0 < (w 1) := pu.pos
  have hv₀ : 0 < (w 2) := pv.pos
  have hm : x*y*z*(w 0)*(w 1)*(w 2) < N := by
    simpa only [Fin.prod_univ_three,mul_assoc] using hprod
  have hs := xp_mono hN (by positivity) hm
  rw [xp_self hN] at hs
  rw [xp_mul N (x := x*y*z*(w 0)*(w 1)) (y := (w 2)) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x*y*z*(w 0)) (y := (w 1)) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x*y*z) (y := (w 0)) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x*y) (y := z) (by positivity) (by positivity)] at hs
  rw [xp_mul N (x := x) (y := y) (by positivity) (by positivity)] at hs
  refine ⟨
    (mem_block hN).mpr ⟨px,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨py,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨pz,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨pt,by linarith,by linarith⟩,
    (mem_block hN).mpr ⟨pu,by linarith,by linarith⟩⟩

private theorem weight6 {N : ℕ} {A : ℝ} (hA : 1 < A) {x y z t u : ℕ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pt : 0 < t) (pu : 0 < u)
    (hx : b ≤ xp N x) (hy : b ≤ xp N y) (hz : b ≤ xp N z) (ht : b ≤ xp N t) (hu : b ≤ xp N u)
    (he : b ≤ 1-xp N x-xp N y-xp N z-xp N t-xp N u) :
    A / (↑(x*y*z*t*u)*(1-xp N x-xp N y-xp N z-xp N t-xp N u)) ≤
      A*wp N x*wp N y*wp N z*wp N t*wp N u*
        poly6 := by
  have hA₀ := zero_lt_one.trans hA
  have hx₀ := b_pos.trans_le hx
  have hy₀ := b_pos.trans_le hy
  have hz₀ := b_pos.trans_le hz
  have ht₀ := b_pos.trans_le ht
  have hu₀ := b_pos.trans_le hu
  have he₀ := b_pos.trans_le he
  calc
    _ = A*wp N x*wp N y*wp N z*wp N t*wp N u*
        (1/(xp N x*xp N y*xp N z*xp N t*xp N u*(1-xp N x-xp N y-xp N z-xp N t-xp N u))) := by
      unfold wp
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (six_bound hx hy hz ht hu he) (by unfold wp; positivity)

set_option maxHeartbeats 800000 in
private theorem count6 {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((pool 3 N).card:ℝ) ≤ A * full6 N := by
  rw [full6]
  refine avg_fiber hN (fun s : Family 3 => s.1) ?_ ?_
  · intro s hs
    exact (blocks6 hN hs).1
  intro x px hx hx'
  have hx₀ := px.pos
  rw [full6Y]
  refine avg_fiber hN (fun s : Family 3 => s.2.1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨hs,rfl⟩ := hs
    exact (blocks6 hN hs).2.1
  intro y py hy hy'
  have hy₀ := py.pos
  rw [full6Z]
  refine avg_fiber hN (fun s : Family 3 => s.2.2.1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨hs,rfl⟩,rfl⟩ := hs
    exact (blocks6 hN hs).2.2.1
  intro z pz hz hz'
  have hz₀ := pz.pos
  rw [full6T]
  refine avg_fiber hN (fun s : Family 3 => s.2.2.2 0) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩ := hs
    exact (blocks6 hN hs).2.2.2.1
  intro t pt ht ht'
  have ht₀ := pt.pos
  rw [full6U]
  refine avg_fiber hN (fun s : Family 3 => s.2.2.2 1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hs
    exact (blocks6 hN hs).2.2.2.2
  intro u pu hu hu'
  have hu₀ := pu.pos
  have he : b ≤ 1-xp N x-xp N y-xp N z-xp N t-xp N u := by linarith
  have hm : xp N (x*y*z*t*u) + (1-xp N x-xp N y-xp N z-xp N t-xp N u) ≤ 1 := by
    rw [xp_mul N (x := x*y*z*t) (y := u) (by positivity) (by positivity)]
    rw [xp_mul N (x := x*y*z) (y := t) (by positivity) (by positivity)]
    rw [xp_mul N (x := x*y) (y := z) (by positivity) (by positivity)]
    rw [xp_mul N (x := x) (y := y) (by positivity) (by positivity)]
    linarith
  refine (hp.count hN _ (fun s : Family 3 => s.2.2.2 2) (by positivity) he hm ?_ ?_).trans ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hs
    obtain ⟨_,_,_,_,_,_,_,_,hw,hm⟩ := mem_filter.mp hs
    exact ⟨(hw 2).1,by simpa only [Fin.prod_univ_three,mul_assoc] using hm⟩
  · intro s hs q hq heq
    simp only [Finset.mem_coe,mem_filter] at hs hq
    rcases s with ⟨x₁,y₁,z₁,w₁⟩
    rcases q with ⟨x₂,y₂,z₂,w₂⟩
    simp only [Prod.mk.injEq]
    refine ⟨hs.1.1.1.1.2.trans hq.1.1.1.1.2.symm,
      hs.1.1.1.2.trans hq.1.1.1.2.symm,
      hs.1.1.2.trans hq.1.1.2.symm,?_⟩
    funext i
    fin_cases i
    · exact hs.1.2.trans hq.1.2.symm
    · exact hs.2.trans hq.2.symm
    · exact heq
  · exact weight6 hA hx₀ hy₀ hz₀ ht₀ hu₀ hx (by linarith) (by linarith) (by linarith) (by linarith) he

theorem pool_three : ∀ᶠ N : ℕ in atTop,
    ((pool 3 N).card:ℝ) ≤ 6*(13/1000000) * ((N:ℝ)/Real.log N) := by
  exact to_card full6_tendsto six_volume_bound (fun _ hN _ hA hp => count6 hN hA hp)

end WuChen.Pool
end
