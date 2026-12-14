import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearSmall
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.TwistExtraction

open Filter Finset
open scoped Classical
namespace BilateralAnchor.Linear
open Cost

def Spaced (N : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, x ∈ Icc (N/4) (3*N/4)) ∧
  ∀ x ∈ s, ∀ y ∈ s, Nat.ModEq (1050*H N) x y

variable {N : ℕ} {s : Finset ℕ}

theorem pick_spaced (hh : 0 < H N) (T : Finset ℕ) (hT : T ⊆ Icc (N/4) (3*N/4)) :
    ∃ s ⊆ T, Spaced N s ∧ T.card ≤ s.card * (1050*H N) := by
  let D := 1050*H N
  have hd : 0 < D := by unfold D; positivity
  let f (x : ℕ) := x % D
  let S (r : ℕ) := T.filter (fun x => f x = r)
  obtain ⟨r,_,hr⟩ := exists_max_image (range D) (fun r => (S r).card)
    (nonempty_range_iff.mpr hd.ne')
  have hs : S r ⊆ T := filter_subset .. 
  refine ⟨S r,hs,⟨fun _ h => hT (hs h),?_⟩,?_⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · have hi : Set.MapsTo f (T : Set ℕ) (range D) :=
      fun x _ => mem_range.mpr (Nat.mod_lt _ hd)
    rw [card_eq_sum_card_fiberwise hi]
    exact (sum_le_sum hr).trans_eq (by rw [sum_const,card_range,smul_eq_mul,mul_comm])

theorem Spaced.separate (h : Spaced N s) {x y i j : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (hi : i < 1050*H N) (hj : j < 1050*H N) (he : x+i = y+j) :
    x = y ∧ i = j := by
  have hp : Nat.ModEq (1050*H N) (x+i) (y+j) := he ▸ Nat.ModEq.rfl
  have h' := ((h.2 x hx y hy).add_left_cancel hp).eq_of_lt_of_lt hi hj
  omega

theorem Spaced.windows (h : Spaced N s) (l u : ℕ → ℕ)
    (hI : ∀ x ∈ s, x ≤ l x ∧ u x ≤ x+1050*H N) :
    Windows s (fun x => Ioc (l x) (u x)) where
  solid := by
    intro x _ a ha b hb c hac hcb
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1.trans_le hac,hcb.trans (mem_Ioc.mp hb).2⟩
  unique := by
    intro x hx y hy n hn hn'
    have h₁ := hI x hx
    have h₂ := hI y hy
    have h₃ := mem_Ioc.mp hn
    have h₄ := mem_Ioc.mp hn'
    exact (h.separate (i:=n-x-1) (j:=n-y-1) hx hy (by omega) (by omega) (by omega)).1

theorem Spaced.upper (h : Spaced N s) (hh : 26400 * H N ≤ N) :
    s.card * H N ≤ N+1 := by
  let f := fun p : ℕ × ℕ => p.1 + p.2
  have hi : Set.InjOn f (↑(s ×ˢ range (H N))) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    simp only [mem_coe,mem_product,mem_range] at hx hy
    have ht := h.separate (i:=i) (j:=j) hx.1 hy.1 (by omega) (by omega) he
    exact Prod.ext ht.1 ht.2
  have hs : (s ×ˢ range (H N)).image f ⊆ range (N+1) := by
    intro _ hz
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hz
    simp only [mem_product,mem_range] at hx
    have := mem_Icc.mp (h.1 x hx.1)
    simp only [mem_range,f]
    omega
  simpa only [card_image_of_injOn hi,card_product,card_range] using card_le_card hs

theorem Spaced.backward (h : Spaced N s) (hh : 26400 * H N ≤ N) (T : Finset ℕ) :
    s.card * H N > T.card →
    ∃ x ∈ s, ∃ y ∈ Icc (N/5) (4*N/5), y ∉ T ∧ y ≤ x ∧ x ≤ y + H N := by
  let f := fun p : ℕ × ℕ => p.1 - p.2
  have hi : Set.InjOn f (↑(s ×ˢ range (H N))) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    simp only [mem_coe,mem_product,mem_range] at hx hy
    have ha := mem_Icc.mp (h.1 x hx.1)
    have hb := mem_Icc.mp (h.1 y hy.1)
    change x-i = y-j at he
    have ht := h.separate (i:=j) (j:=i) hx.1 hy.1 (by omega) (by omega) (by omega)
    exact Prod.ext ht.1 ht.2.symm
  intro hcard
  by_contra! he
  have hs : (s ×ˢ range (H N)).image f ⊆ T := by
    intro _ hz
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hz
    simp only [mem_product,mem_range] at hx
    have := mem_Icc.mp (h.1 x hx.1)
    change x-i ∈ T
    by_contra hbad
    have := he x hx.1 (x-i) (mem_Icc.mpr (by omega)) hbad (by omega)
    omega
  exact hcard.not_ge (by
    simpa only [card_image_of_injOn hi,card_product,card_range] using card_le_card hs)

end BilateralAnchor.Linear

open Filter Finset
open scoped Classical
namespace BilateralAnchor.Linear
open Cost

variable {N U : ℕ} {s : Finset ℕ}

theorem stop_large (I : Finset ℕ) (α : ℝ) (hn : 1 ≤ N) (hu : 1 ≤ U)
    (hl : 2 ≤ Real.log N) (hi : ∀ n ∈ I, 0 < n)
    (hs : ‖smallArc N U I α‖ ≤ (H N:ℝ) / Real.log N ^ 3)
    (hp : (H N:ℝ)/Real.log N ≤ ‖intervalSum I α (specSigned N)‖) :
    (H N:ℝ)/Real.log N ^ 3 ≤ ‖intervalSum I α (signedStop N U)‖ := by
  have h := hp.trans (signed_interval_le N U I α hn hu hi)
  have hL : 0 < Real.log N := by linarith
  apply le_of_mul_le_mul_left _ hL
  have h₁ : 2*(Real.log N * ((H N:ℝ)/Real.log N^3)) ≤ (H N:ℝ)/Real.log N := by
    field_simp
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  linarith only [h₁,h,mul_le_mul_of_nonneg_left hs hL.le]

theorem family_of_spaced (h : Spaced N s) (l u : ℕ → ℕ) (α : ℕ → ℝ)
    (hn : 1 ≤ N) (hh : 26400 * H N ≤ N) (hl : 2100 ≤ Real.log N)
    (hc : (N:ℝ) / Real.log N ^ 2 ≤ (s.card:ℝ) * (1050 * H N))
    (hI : ∀ x ∈ s, x ≤ l x ∧ u x ≤ x+1050*H N)
    (hp : ∀ x ∈ s, (H N:ℝ)/Real.log N ^ 3 ≤
      ‖intervalSum (Ioc (l x) (u x)) (α x) (signedStop N U)‖) :
    StopFamily N U 6 s (fun x => Ioc (l x) (u x)) α := by
  have hL : 0 < Real.log N := by linarith
  have h₁ : 2100 ≤ Real.log N ^ 6 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have h₂ : 1 ≤ Real.log N ^ 6 := by linarith
  have hi (x : ℕ) (hx : x ∈ s) (n : ℕ) (hₙ : n ∈ Ioc (l x) (u x)) :
      0 < n ∧ n ≤ N ∧ N+1 ≤ 4*n ∧ n ≤ x+1050*H N ∧ x < n := by
    have := mem_Icc.mp (h.1 _ hx)
    have := hI x hx
    have := mem_Ioc.mp hₙ
    omega
  refine ⟨h.windows l u hI,?_,?_,?_,?_,?_⟩
  · exact fun x hx n hₙ => mem_range.mpr (Nat.lt_succ_of_le (hi x hx n hₙ).2.1)
  · refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) h₂)
    change (s.card:ℝ) * H N ≤ ((N+1:ℕ):ℝ)
    exact_mod_cast h.upper hh
  · intro x hx n hₙ
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ Real.log N ^ 6)
      (Nat.cast_nonneg _))
    exact_mod_cast (hi x hx n hₙ).2.2.1
  · intro x hx n hₙ m hm
    have h₃ := hi x hx n hₙ
    have h₄ := hi x hx m hm
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith : 1050 ≤ Real.log N ^ 6)
        (Nat.cast_nonneg (H N))))
    exact_mod_cast (show n ≤ m+1050*H N by omega)
  · have hb := sum_le_sum hp
    rw [sum_const,nsmul_eq_mul] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    have h₃ := (div_le_iff₀ (by positivity)).mp hc
    calc
      _ ≤ 2*(N:ℝ) := by exact_mod_cast (show N+1 ≤ 2*N by omega)
      _ ≤ 2*((s.card:ℝ) * (1050 * H N) * Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_left h₃ (by norm_num)
      _ = 2100 * (s.card * (H N:ℝ) * Real.log N ^ 2) := by ring
      _ ≤ Real.log N * (s.card * (H N:ℝ) * Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by field_simp

end BilateralAnchor.Linear

open Filter Finset
open scoped Classical
namespace BilateralAnchor.Linear
open Cost

theorem common_impossible (B : ℕ) :
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (s : Finset ℕ) (l u : ℕ → ℕ) (α : ℕ → ℝ),
      Spaced N s →
      (∀ x ∈ s, x ≤ l x ∧ l x < u x ∧ u x ≤ x+1050*H N ∧
        Farey.far N (H N) D (α x : Farey.Arc) ∧
        (H N:ℝ)/Real.log N ≤ ‖intervalSum (Ioc (l x) (u x)) (α x) (specSigned N)‖) →
      ¬ Common N B s (fun x => Ioc (l x) (u x)) α := by
  let A := 2*B+4
  refine ⟨A+3+B+2,?_⟩
  filter_upwards [time_global B,time_small B (A+3),twist_peak B,signed_decays A B,
    Mellin.mesh_size 1,height_tendsto.eventually_gt_atTop 0] with N hg hs hp hd hm hh
  intro s l u α hS hk h
  obtain ⟨q,τ,t,hq,hQ,hτ,ht,htc,he⟩ := h
  have hL : 1 < Real.log N := lt_of_lt_of_le (by norm_num) hm.2.1
  have hL' : 0 < Real.log N := zero_lt_one.trans hL
  have h₀ : 0 < (H N:ℝ) := Nat.cast_pos.mpr hh
  have hh' : 26400 * H N ≤ N := by exact_mod_cast hm.2.2.1
  have ht' : Spaced N t := ⟨fun x hx => hS.1 _ (ht hx),
    fun x hx y hy => hS.2 _ (ht hx) _ (ht hy)⟩
  have hcard : (N:ℝ)/Real.log N ^ A < (t.card:ℝ) * H N := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ < ((N+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self N
      _ ≤ (Real.log N)^B * H N * t.card := htc
      _ = (t.card:ℝ) * H N * Real.log N ^ B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL.le (by unfold A; omega))
        (by positivity)
  have hlarge : (N:ℝ)/H N * Real.log N^(A+3) ≤ |time τ q| := by
    obtain ⟨x,hx,y,hy,_,hyx,_⟩ := ht'.backward hh' ∅ (by
      rw [card_empty]
      exact_mod_cast (show (0:ℝ) < (t.card:ℝ) * H N from
        lt_of_le_of_lt (by positivity) hcard))
    obtain ⟨h₁,h₂,_,hf,_⟩ := hk x (ht hx)
    exact le_of_not_gt fun ha => hs y (l x) (u x) q (α x) τ hy
      (hyx.trans h₁) h₂ hq hQ (he x hx) ha.le hf
  obtain ⟨T,hT,hgood⟩ := hd (time τ q) (hg q τ hq hτ) hlarge
  obtain ⟨x,hx,y,hy,hy',hyx,hxy⟩ := ht'.backward hh' T
    (by exact_mod_cast (hT.trans_lt hcard))
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hk x (ht hx)
  have hu : u x ≤ y + 1100*H N := by omega
  obtain ⟨v,hv,χ,hχ⟩ := hp y (l x) (u x) q (α x) τ hy (hyx.trans h₁) h₂.le hu hq hQ hτ
    (he x hx) h₄
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hlv,hvu⟩ := mem_Ioc.mp hv
  have hbound := hgood y hy hy' (l x) v (hyx.trans h₁) hlv.le (hvu.trans hu) q hQ χ
  exact (div_lt_div_of_pos_left h₀ (by positivity)
    (pow_lt_pow_right₀ hL (show 2*B+3 < A by unfold A; omega))).not_ge (hχ.trans hbound)

end BilateralAnchor.Linear

open Filter Finset
open scoped Classical
namespace BilateralAnchor.Linear
open Cost

theorem weaker_far {N D E : ℕ} (hl : 1 ≤ Real.log N) (h : D ≤ E)
    {α : Farey.Arc} (hf : Farey.far N (H N) E α) :
    Farey.far N (H N) D α := by
  have he := pow_le_pow_right₀ hl h
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right he (by positivity))
    (hf q (mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_mono he)⟩))

def SmallEstimate : Prop :=
  ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (S.card:ℝ) ≤ (N:ℝ)/Real.log N^2 ∧
    ∀ x ∈ Icc (N/4) (3*N/4), x ∉ S →
    ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1050*H N →
    ∀ α : ℝ, Farey.far N (H N) B (α : Farey.Arc) →
      ‖smallArc N (threshold N) (Ioc l u) α‖ ≤ (H N:ℝ)/Real.log N^3

theorem signed_minor_of_small (h : SmallEstimate) : signedMinor := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨B,hB⟩ := stop_inverse.{0} 6
  obtain ⟨D,hD⟩ := common_impossible B
  refine ⟨max R D,?_⟩
  filter_upwards [hR,hB,hD,thresholds,eventually_ge_atTop 60,
    Mellin.mesh_size 1,height_tendsto.eventually_gt_atTop 0,
    log_grows.eventually_ge_atTop 2100] with N hr hi hd hu hn hm hh hl
  change 2100 ≤ Real.log N at hl
  have hL : 1 ≤ Real.log N := by linarith
  have hp : 0 < Real.log N := by linarith
  have hH : 26400 * H N ≤ N := by exact_mod_cast hm.2.2.1
  obtain ⟨S,hS,hs⟩ := hr
  let bad := fun x => ∃ (l u : ℕ) (α : ℝ), x ≤ l ∧ l < u ∧ u ≤ x+1050*H N ∧
    Farey.far N (H N) (max R D) (α:Farey.Arc) ∧
    (H N:ℝ)/Real.log N < ‖intervalSum (Ioc l u) α (specSigned N)‖
  let T := (Icc (N/4) (3*N/4)).filter fun x => x ∉ S ∧ bad x
  have hT : (T.card:ℝ) ≤ (N:ℝ)/Real.log N^2 := by
    by_contra! hmany
    obtain ⟨s,hst,hsp,hcard⟩ := pick_spaced hh T (filter_subset ..)
    have he (x : ℕ) (hx : x ∈ s) : bad x := (mem_filter.mp (hst hx)).2.2
    unfold bad at he
    choose! l u α he using he
    have hf : StopFamily N (threshold N) 6 s (fun x => Ioc (l x) (u x)) α := by
      refine family_of_spaced hsp l u α (by omega) hH hl
        (hmany.le.trans (by exact_mod_cast hcard)) ?_ ?_
      · exact fun x hx => ⟨(he x hx).1,(he x hx).2.2.1⟩
      intro x hx
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he x hx
      have hx' := mem_filter.mp (hst hx)
      exact stop_large _ _ (by omega) hu.pos (by linarith)
        (fun n hₙ => (Nat.zero_le _).trans_lt (mem_Ioc.mp hₙ).1)
        (hs x hx'.1 hx'.2.1 _ _ h₁ h₂.le h₃ _
          (weaker_far hL (le_max_left ..) h₄)) h₅.le
    refine hd s l u α hsp ?_ (hi _ hu s _ α hf)
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he x hx
    exact ⟨h₁,h₂,h₃,weaker_far hL (le_max_right ..) h₄,h₅.le⟩
  refine ⟨S ∪ T,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le S T)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hS hT).trans ?_
    rw [← two_mul,pow_two,← div_div,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (Real.log N)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro x hx hx' l u h₁ h₂ h₃ α h₄
  rcases h₂.eq_or_lt with rfl | h₂
  · simp only [intervalSum,Ioc_self,sum_empty,norm_zero]
    positivity
  exact le_of_not_gt fun h₅ => hx' (mem_union_right _ (mem_filter.mpr
    ⟨hx,fun h => hx' (mem_union_left _ h),l,u,α,h₁,h₂,h₃,h₄,h₅⟩))

end BilateralAnchor.Linear

open Finset Filter

namespace BilateralAnchor.Linear

theorem grid_near (h : ℕ) (hh : 0 < h) (α : ℝ) :
    ∃ β : ℝ, (β:Farey.Arc) ∈ Farey.grid h ∧ |α-β| ≤ 1/h := by
  let z : ℤ := round (h*α)
  have hp : 0 < (h:ℝ) := by positivity
  refine ⟨z/h,?_,?_⟩
  · rw [Farey.mem_grid hh,← AddCircle.coe_nsmul,nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne',show (z : ℝ) = z • (1:ℝ) by simp,
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  · rw [← mul_div_cancel_right₀ α hp.ne',← sub_div,abs_div,Nat.abs_cast,mul_comm α]
    exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) hp.le

theorem far_near {N h B : ℕ} {α β : ℝ} (hx : 2 ≤ Real.log N)
    (ha : Farey.far N h (B+1) (α:Farey.Arc)) (he : |α-β| ≤ 1/h) :
    Farey.far N h B (β:Farey.Arc) := by
  intro q hq
  have hq' : (q:ℝ) ≤ (Real.log N)^B :=
    (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le
      (pow_nonneg (Real.log_natCast_nonneg _) _))
  have hq'' : (q:ℝ) ≤ (Real.log N)^(B+1) :=
    hq'.trans (pow_le_pow_right₀ (one_le_two.trans hx) (Nat.le_succ _))
  have hd : ‖q • (α:Farey.Arc) - q • (β:Farey.Arc)‖ ≤ (Real.log N)^B / h := by
    rw [← smul_sub,← AddCircle.coe_sub,← AddCircle.coe_nsmul,nsmul_eq_mul]
    refine (Farey.norm_coe_le _).trans ?_
    rw [abs_mul,Nat.abs_cast]
    exact (mul_le_mul hq' he (abs_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _)).trans_eq
      (by ring)
  have hw : (Real.log N)^B/h + (Real.log N)^B/h ≤ (Real.log N)^(B+1)/h := by
    rw [← add_div,pow_succ]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hx (pow_nonneg (Real.log_natCast_nonneg N) B)]
  have hb := ha q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,Nat.le_floor hq''⟩)
  have ht := norm_add_le (q • (α:Farey.Arc) - q • (β:Farey.Arc)) (q • (β:Farey.Arc))
  rw [sub_add_cancel] at ht
  linarith only [hw,hb,hd,ht]

theorem far_transfer (h l u : ℕ) (α β : ℝ) (f : ℕ → ℂ) (M : ℝ)
    (hh : 0 < h) (hu : u-l ≤ 1100*h) (hM : 0 ≤ M) (he : |α-β| ≤ 1/h)
    (hb : ∀ v ∈ Ioc l u, ‖∑ n ∈ Ioc l v, f n * Farey.phase n (β:Farey.Arc)‖ ≤ M) :
    ‖∑ n ∈ Ioc l u, f n * Farey.phase n (α:Farey.Arc)‖ ≤ 8801*M := by
  let g n := f n * Farey.phase n (β:Farey.Arc)
  let w (n : ℕ) := wave (n*(α-β))
  have hp : 0 < (h:ℝ) := by positivity
  have h₁ : (∑ n ∈ Ioc l u, f n * Farey.phase n (α:Farey.Arc)) =
      ∑ n ∈ Ioc l u, g n * w n := by
    refine sum_congr rfl fun n _ => ?_
    unfold g w
    rw [farey_wave,farey_wave,mul_assoc,← wave_add,show n*β+n*(α-β) = n*α by ring]
  have h₂ : ∀ v ∈ Ioc l u, ‖∑ n ∈ Ioc l v with n % 1 = v % 1, g n‖ ≤ M := by
    intro v hv
    simpa [g,Nat.mod_one] using hb v hv
  have h₃ (v : ℕ) (_ : v ∈ Ioc l u) : ‖w v - w (v+1)‖ ≤ 8*(1/(h:ℝ)) := by
    rw [norm_sub_rev]
    refine wave_variation _ _ _ (Near.of_abs ?_)
    push_cast
    rwa [show (v+1:ℝ)*(α-β)-v*(α-β) = α-β by ring]
  rw [h₁]
  refine (progressions l u 1 g w _ M Nat.one_pos (by positivity) hM h₂
    (fun n => (norm_wave _).le) h₃).trans ?_
  have hu' : ((u-l:ℕ):ℝ) ≤ 1100*h := by exact_mod_cast hu
  apply mul_le_mul_of_nonneg_right _ hM
  rw [Nat.cast_one]
  refine le_trans (add_le_add (le_refl (1:ℝ))
    (mul_le_mul_of_nonneg_right hu' (by positivity))) ?_
  field_simp
  linarith

theorem real_minor (A R : ℕ)
    (hg : ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (a : ℕ → ℂ),
      (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) → (∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) →
      ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/(Real.log N)^R ∧
      ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
      ∀ α ∈ Farey.grid (H N), Farey.far N (H N) B α →
      ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x + 1100*H N →
      ‖∑ n ∈ Ioc l u, Farey.divisorSum D a n * Farey.phase n α‖ ≤
        (H N:ℝ)/(Real.log N)^(A+1)) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (a : ℕ → ℂ),
      (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) → (∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) →
      ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/(Real.log N)^R ∧
      ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
      ∀ α : ℝ, Farey.far N (H N) B (α:Farey.Arc) →
      ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x + 1100*H N →
      ‖∑ n ∈ Ioc l u, Farey.divisorSum D a n * Farey.phase n (α:Farey.Arc)‖ ≤
        (H N:ℝ)/(Real.log N)^A := by
  obtain ⟨B,hg⟩ := hg
  refine ⟨B+1,?_⟩
  filter_upwards [hg,log_grows.eventually_ge_atTop 8801,eventually_height] with N hg hx hh
  intro D a hD ha
  obtain ⟨S,hs,h⟩ := hg D a hD ha
  refine ⟨S,hs,?_⟩
  intro x h₀ h₁ α hα l u hl hlu hu
  change 8801 ≤ Real.log N at hx
  have hx' : 2 ≤ Real.log N := by linarith
  have hp : 0 < Real.log N := by linarith
  obtain ⟨β,hβ,he⟩ := grid_near (H N) hh.2.2 α
  have hb := h x h₀ h₁ _ hβ (far_near hx' hα he)
  refine (far_transfer (H N) l u α β (Farey.divisorSum D a) ((H N:ℝ)/(Real.log N)^(A+1))
    hh.2.2 (by omega) (by positivity) he ?_).trans ?_
  · intro v hv
    exact hb l v hl (mem_Ioc.mp hv).1.le ((mem_Ioc.mp hv).2.trans hu)
  · have hh' : 0 < (H N:ℝ) := Nat.cast_pos.mpr hh.2.2
    rw [pow_succ]
    field_simp
    exact hx

end BilateralAnchor.Linear

open Filter Finset
open scoped Classical
namespace BilateralAnchor.Linear
open Cost

/-- A single saving exponent and a single exceptional set suffice. -/
def GridInput : Prop :=
  ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (a : ℕ → ℂ),
    (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) → (∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) →
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/(Real.log N)^2 ∧
    ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
    ∀ α ∈ Farey.grid (H N), Farey.far N (H N) B α →
    ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x + 1100*H N →
    ‖∑ n ∈ Ioc l u, Farey.divisorSum D a n * Farey.phase n α‖ ≤
      (H N:ℝ)/(Real.log N)^4

theorem small_of_grid (h : GridInput) : SmallEstimate := by
  obtain ⟨B,hB⟩ := real_minor 3 2 h
  refine ⟨B,?_⟩
  filter_upwards [hB] with N hg
  obtain ⟨S,hS,hs⟩ := hg _ (typeICoeff N (threshold N))
    (typeI_size N _ le_rfl) (fun d _ => typeICoeff_norm ..)
  refine ⟨S,hS,?_⟩
  intro x hx hx' l u hxl hlu hux α hf
  have := mem_Icc.mp hx
  exact hs x (mem_Icc.mpr (by omega)) hx' α hf l u hxl hlu (by omega)

theorem minor_of_grid (h : GridInput) : signedMinor :=
  signed_minor_of_small (small_of_grid h)

end BilateralAnchor.Linear
