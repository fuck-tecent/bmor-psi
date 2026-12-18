import Conjectures.BenGreen.OrchardDensity.Proof07C

noncomputable section
section
section SourceMaxCosts
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {a₁ : α → ℝ} {c : ℝ} {ok : Τ → Prop}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem overhead_nn {x : Τ} (h : ∀ i ∈ W x.2.1, 0 ≤ a₁ i) :
    0 ≤ overhead P loc W V ok a₁ x := by
  rw [overhead,sub_nonneg,captured]
  split
  · rename_i hu
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hu.2
      (fun i hi _ => mul_nonneg (kernel_nonneg _) (mul_nonneg (cutoff_nonneg _) (h i hi))))
      (sq_nonneg _)
  · exact covered_nonneg (f := fun _ => a₁) h x.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cost_upper {x : Τ} {g : α → ℝ}
    (hg : ∀ i ∈ W x.2.1, 0 ≤ g i ∧ g i ≤ a₁ i) (he : 0 ≤ ε)
    (hh : ok x → V x ⊆ W x.2.1 → localSum P loc V (fun _ => g) x ≤ ε) :
    covered P loc W (fun _ => g) x ≤ overhead P loc W V ok a₁ x + ε := by
  have hn := overhead_nn (P := P) (loc := loc) (V := V) (ok := ok) (a₁ := a₁ - g)
    (x := x) (fun i hi => sub_nonneg.mpr (hg i hi).2)
  have hc : captured P loc W V ok g x ≤ ε := by
    unfold captured
    split
    · rename_i hu
      apply le_trans _ (hh hu.1 hu.2)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (hg _ (hu.2 hi)).1 (cutoff_le _)) (kernel_nonneg _)
    · exact he
  have hd : overhead P loc W V ok (a₁-g) x =
      overhead P loc W V ok a₁ x - overhead P loc W V ok g x := by
    simp only [overhead,captured,covered,localSum,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]
    split <;> ring
  rw [hd,show overhead P loc W V ok g x = covered P loc W (fun _ => g) x -
    captured P loc W V ok g x from rfl] at hn
  linarith only [hn,hc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem captured_close (hm : Mass P J loc W V a₁ c)
    (ho : ∀ᶠ x in typical J, ok x) (he : 0 < ε) :
    ∀ᶠ x in typical J, target P (fun _ => c) x ≤ captured P loc W V ok a₁ x + ε := by
  obtain ⟨d,hd,hd'⟩ := eps_bound (half_pos he) (c * (∫ z, kernel z) + ε/2)
  filter_upwards [ho,hm.included,(typical_global J).eventually hm.positive,typical_cutoff P J hd,
    Metric.tendsto_nhds.mp hm.small (ε/2) (half_pos he)] with x hx hv hf hu h
  rw [Real.dist_eq] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rw [captured,if_pos (And.intro hx hv)]
  have hc := cover_lower (W := fun _ => V x) (V := V) (loc := loc) (f := fun _ => a₁)
    (fun i hi => hf i (hv hi)) (Subset.refl _) hu
  let k := front P x.2.1 x.2.2
  have hk : 0 ≤ k := cutoff_nonneg _
  have hk' : k ≤ 1 := cutoff_le _
  have hs : localSum P loc V (fun _ => a₁) x ≤ c * (∫ z, kernel z) + ε/2 := by
    linarith only [h₂]
  have hh : k*(ε/2) ≤ ε/2 := mul_le_of_le_one_left (half_pos he).le hk'
  change (k-d)*_ ≤ localSum P loc V (fun n i => front P n (loc i)*a₁ i) x at hc
  change k * _ ≤ _
  linarith only [hc,hh,mul_le_mul_of_nonneg_left h₁.le hk,
    (mul_le_mul_of_nonneg_right hs hd.le).trans hd']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem overhead_small (hm : Mass P J loc W V a₁ c) (hj : aperture P.A 4 ≤ J)
    (ho : ∀ᶠ x in typical J, ok x) (he : 0 < ε) :
    ∀ᶠ b in nested, volumeMean J (overhead P loc W V ok a₁) b ≤ ε := by
  have hh := volume_upper (mul_nonneg (abs_nonneg c) kernel_pos.le)
    (target_bound (P := P) (m := fun _ => c) (abs_nonneg c) (fun _ => le_abs_self _))
    (w := captured P loc W V ok a₁)
    (hm.positive.mono fun _ h _ _ => captured_nn h) (fun _ => captured_close hm ho)
    (ε/2) (half_pos he)
  have hc := (((mass_limit P).comp nested_local).mul (hm.large.comp nested_global)).sub
    ((mean_const P hj c).const_mul (κ P))
  rw [sub_self] at hc
  filter_upwards [hh,nested_global.eventually hm.positive,
    nested_local.eventually (eventually_gt_atTop 0),
    hc.eventually (gt_mem_nhds (half_pos he))] with b ht hb hn ha
  change _ - _ < ε/2 at ha
  simp only [Function.comp_apply] at ha
  rw [target_mean] at ht
  have hd : volumeMean J (overhead P loc W V ok a₁) b =
      volumeMean J (covered P loc W (fun _ => a₁)) b -
      volumeMean J (captured P loc W V ok a₁) b := by
    simp only [overhead,volumeMean,amount,sum_sub_distrib,sub_div]
  rw [hd]
  have hw := cover_le (P := P) (J := J) (loc := loc) (f := fun _ => a₁) hn hb
  linarith only [ht,ha,hw]
end Sweep
end OrchardTriple.FiniteRank
end
end SourceMaxCosts
section SourceVitali
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_boxes (E T : Finset Index) (K : ℕ) {g : Index → ℝ}
    (hg : ∀ p, 0 ≤ g p) (he : 0 ≤ ε)
    (h : ∀ p ∈ T, ∃ r : ℕ, 0 < r ∧ box p (K*r) ⊆ E ∧
      ε*(r:ℝ)^2 ≤ ∑ z ∈ box p (K*r), g z) :
    (T.card:ℝ)*ε ≤ cap (K+K) * ∑ z ∈ E, g z := by
  induction E using Finset.strongInductionOn generalizing T with
  | _ E ih =>
    have hc := (cap_pos (K+K)).le
    rcases T.eq_empty_or_nonempty with ht | ht
    · simpa only [ht,card_empty,Nat.cast_zero,zero_mul] using
        (mul_nonneg hc (sum_nonneg fun z (_ : z ∈ E) => hg z))
    choose! r hpos hsub hsum using h
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image r ht
    let V := box p (K*r p)
    let W := box p ((K+K)*r p)
    have hV : V ⊆ E := hsub p hp
    have hlt : E \ V ⊂ E := by
      refine ⟨sdiff_subset, ?_⟩
      intro hh
      have hv : p ∈ V := center_mem_box _ _
      exact (mem_sdiff.mp (hh (hV hv))).2 hv
    have hs (q) (hq : q ∈ T \ W) :
        ∃ n : ℕ, 0 < n ∧ box q (K*n) ⊆ E \ V ∧
          ε*(n:ℝ)^2 ≤ ∑ z ∈ box q (K*n), g z := by
      obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
      refine ⟨r q,hpos q hq,?_,hsum q hq⟩
      intro x hx
      refine mem_sdiff.mpr ⟨hsub q hq hx, ?_⟩
      intro hv
      apply hq'
      apply box_mono _ (mem_box_add (mem_box_comm.mp hx) hv)
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hmax q hq)) le_rfl
    have hw : (W.card:ℝ)*ε ≤ cap (K+K) * ∑ z ∈ V, g z := by
      apply (mul_le_mul_of_nonneg_right (box_card_le _ (hpos p hp) p) he).trans
      rw [mul_assoc,mul_comm _ ε]
      exact mul_le_mul_of_nonneg_left (hsum p hp) hc
    have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card_sdiff_add_card (s := T) (t := W))
    rw [Nat.cast_add] at hh
    apply (mul_le_mul_of_nonneg_right hh he).trans
    rw [add_mul]
    apply (add_le_add (ih _ hlt _ hs) hw).trans
    rw [← mul_add,sum_sdiff hV]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Light (J K : ℕ) (g : Τ → ℝ) (ε : ℝ) (x : Τ) :=
  ∀ r : ℕ, 0 < r → box x.2.2 (K*r) ⊆ box 0 (J*x.2.1) →
    ∑ z ∈ box x.2.2 (K*r), g (x.1,x.2.1,z) ≤ ε*(r:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_from_light {W : Τ → Prop} (J K N : ℕ) (he : 0 < ε)
    (h : ∀ a : ℝ, 0 < a → ∃ g : Τ → ℝ, (∀ x, 0 ≤ g x) ∧
      (∀ᶠ b in nested, volumeMean N g b ≤ a) ∧
      ∀ᶠ b in nested, ∀ q ∈ box 0 (J*b.2), Light N K g ε (b.1,b.2,q) → W (b.1,b.2,q)) :
    ∀ᶠ x in typical J, W x := by
  refine eventually_typical.mpr fun e he' => ?_
  suffices hh : ∀ᶠ b in nested,
      (((box 0 (J*b.2)).filter (fun q => ¬ W (b.1,b.2,q))).card : ℝ) < e * (b.2:ℝ)^2 from
    eventually_curry_iff.mp hh
  have hc := cap_pos (K+K)
  let a := (e*ε/2)/cap (K+K)
  obtain ⟨g,hg,hm,hw⟩ := h a (by unfold a; positivity)
  filter_upwards [hm,hw,nested_global.eventually ((eventually_gt_atTop 0).filter_mono U_le)]
    with b hb hu hn
  let T := (box 0 (J*b.2)).filter (fun q => ¬ W (b.1,b.2,q))
  change (T.card:ℝ) < e * (b.2:ℝ)^2
  have hh := maximal_boxes (box 0 (N*b.2)) T K (fun z => hg (b.1,b.2,z)) he.le
    (by
      intro q hq
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      have hf := mt (hu q hq) hq'
      unfold Light at hf
      push Not at hf
      obtain ⟨r,hr,hv,hs⟩ := hf
      exact ⟨r,hr,hv,hs.le⟩)
  unfold volumeMean amount at hb
  rw [div_le_iff₀ (by positivity : 0 < (b.2:ℝ)^2)] at hb
  have hn' := mul_le_mul_of_nonneg_left hb hc.le
  rw [← mul_assoc,show cap (K+K)*a = e*ε/2 from mul_div_cancel₀ _ hc.ne'] at hn'
  apply lt_of_mul_lt_mul_right _ he.le
  apply lt_of_le_of_lt (hh.trans hn')
  have hp : 0 < e*ε*(b.2:ℝ)^2 := by positivity
  linarith only [hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem light_of_limit {g : Τ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hl : ∀ a : ℝ, 0 < a → ∀ᶠ b in nested, volumeMean N g b ≤ a)
    (J K : ℕ) (he : 0 < ε) : ∀ᶠ x in typical J, Light N K g ε x :=
  typical_from_light J K N he (fun a ha => ⟨g,hg,hl a ha,.of_forall fun _ _ _ h => h⟩)
end Sweep
end OrchardTriple.FiniteRank
end
end SourceVitali
section SourceRareBoxes
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {q : Index} {R m : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_sum_bound {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hm : 0 < m) (hr : m ≤ R) :
    ∑ p ∈ box q R, rectShift g m p ≤ ∑ z ∈ box q (2*R), g z := by
  let c := ∑ z ∈ box q (2*R), g z
  have hc (i j : ℕ) (hi : i ∈ range m) (hj : j ∈ range m) :
      ∑ p ∈ box q R, g (((i:ℤ),(j:ℤ))+p) ≤ c := by
    let d := ((i:ℤ),(j:ℤ))
    rw [← sum_image (f := g) (show Set.InjOn (d+·) ↑(box q R) from
      fun _ _ _ _ h => add_left_cancel h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hg _)
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [mem_box] at hp ⊢
    rw [mem_range] at hi hj
    simp only [d,Prod.fst_add,Prod.snd_add]
    omega
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  simp only [rectShift,rectangle,signed,if_true,expect_eq_sum_div_card,card_range]
  rw [← sum_div,sum_comm,div_le_iff₀ hp]
  change _ ≤ c * m
  have he : c*m = ∑ _ ∈ range m, c := by simp [mul_comm]
  rw [he]
  apply sum_le_sum
  intro j hj
  rw [← sum_div,sum_comm,div_le_iff₀ hp]
  rw [he]
  exact sum_le_sum fun i hi => hc i j hi hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_lower {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z) (hb : 0 < b)
    (hm : 0 < m) (hr : m ≤ R)
    (hl : ∑ p ∈ box q R, |rectShift g m p - b| ≤ b/2*(R:ℝ)^2) :
    b/2*(R:ℝ)^2 ≤ ∑ z ∈ box q (2*R), g z := by
  have hc : (R:ℝ)^2 ≤ ((box q R).card:ℝ) := by
    rw [card_box]
    push_cast
    gcongr
    linarith
  have hh := sum_le_sum (s := box q R) (fun p _ => neg_le_abs (rectShift g m p - b))
  rw [sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_trans _ (shift_sum_bound hg hm hr)
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hc hb.le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem root_rare (s : Survey P G U (rootView ν)) (J K N : ℕ)
    (he : 0 < ε) :
    ∀ᶠ x in typical J, Light N K (fun y => gate (B.bad G (ν y.2.1) y.2.2)) ε x := by
  refine light_of_limit (fun _ => gate_nonneg _) (fun a ha => ?_) J K he
  exact nested_global.eventually (((s.small N).eventually (gt_mem_nhds ha)).mono fun _ h => h.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shifted_density {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hb : 0 < b) (hh : Homogeneous g b) (J : ℕ) :
    ∀ᶠ x in typical J, ∀ R : ℕ, x.1 ≤ R → R ≤ x.2.1 →
      b/2*(R:ℝ)^2 ≤ ∑ z ∈ box x.2.2 (2*R), g z := by
  refine typical_from_light J 1 (J+1) (half_pos hb) (fun a ha => ?_)
  obtain ⟨e,he,hc⟩ := eps_bound ha (8*((↑(J+1:ℕ) : ℝ)+1)^2)
  obtain ⟨m,hm,d,hd,hd'⟩ := hh.2 e he
  refine ⟨fun x => |rectShift g m x.2.2 - b|,fun _ => abs_nonneg _,?_,?_⟩
  · filter_upwards [nested_global.eventually
      ((rect_upper (fun _ => abs_nonneg _) hd' hd.le he (J+1)).filter_mono U_le),
      nested_global.eventually ((eventually_gt_atTop 0).filter_mono U_le)] with u h₁ hu
    unfold volumeMean amount
    rw [div_le_iff₀ (by positivity : 0 < (u.2:ℝ)^2)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  filter_upwards [nested_local.eventually (eventually_ge_atTop m)] with u hu
  intro q hq h R hR hR'
  have hr : m ≤ R := hu.trans hR
  apply shift_lower hg hb hm hr
  have hs : box q (1*R) ⊆ box 0 ((J+1)*u.2) := by
    intro z hz
    refine box_mono ?_ (mem_box_add hz hq)
    rw [add_mul]
    omega
  simpa only [one_mul] using h R (hm.trans_le hr) hs
end Sweep
end OrchardTriple.FiniteRank
end
end SourceRareBoxes
section SourceSliders
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {q z : Index} {R n : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def green (ν : ℕ → ℕ) (G : Schedule D.tests) (v : B.Decoration d)
    (f : Row d) (n : ℕ) (z : Index) :=
  markedTag D v f z ∧ ¬ B.bad G (ν n) z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pool (g : Index → Prop) (q : Index) (R : ℕ) :=
  (box q (2*R)).filter g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_pool {g : Index → Prop} :
    z ∈ pool g q R ↔ z ∈ box q (2*R) ∧ g z := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pool_mono {g : Index → Prop} {R' : ℕ} (h : R ≤ R') :
    pool g q R ⊆ pool g q R' := fun _ hz =>
  mem_pool.mpr ⟨box_mono (Nat.mul_le_mul_left _ h) (mem_pool.mp hz).1,(mem_pool.mp hz).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pool_lower {g h : Index → Prop} {C : ℝ}
    (ht : b * (R:ℝ)^2 ≤ ∑ z ∈ box q (2*R), gate (g z))
    (hf : ∑ z ∈ box q (2*R), gate (h z) ≤ C * (R:ℝ)^2) :
    (b-C)*(R:ℝ)^2 ≤ ((pool (fun z => g z ∧ ¬h z) q R).card:ℝ) := by
  rw [pool,← gate_sum,sub_mul]
  apply (sub_le_sub ht hf).trans
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  by_cases hh : h z
  · rw [gate_of hh]
    exact (sub_nonpos.mpr (gate_le _)).trans (gate_nonneg _)
  simp [hh,gate_of_not]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Plentiful (g : Index → Prop) (b : ℝ) (x : Τ) :=
  ∀ R : ℕ, x.1 ≤ R → R ≤ x.2.1 → b*(R:ℝ)^2 ≤ ((pool g x.2.2 R).card:ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem plentiful_typical (h : MinimalBlock G v f H) (s : Survey P G U (rootView ν))
    (J : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in typical J, Plentiful (green ν G v f x.2.1) b x := by
  obtain ⟨c,hc,hh⟩ := h.tag_density P
  refine ⟨c/2 - c/4,by linarith,?_⟩
  filter_upwards [shifted_density (fun _ => gate_nonneg _) hc hh J,typical_center J,
    (typical_local J).eventually (eventually_gt_atTop 0),
    root_rare s J 2 (J+2) (by positivity : 0 < c/4)] with x hx hq ht hu
  intro R hl hr
  apply pool_lower (hx R hl hr)
  apply hu R (ht.trans_le hl)
  intro z hz
  apply box_mono _ (mem_box_add hz hq)
  rw [add_mul]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem green_live {z : Index} (h : green ν G v f n z)
    (P : B.Physical D) (i : Fin 3) :
    B.live D (B.atRole (B.lookup z) i) :=
  P.good.chosen_live (markedTag_active h.1).2 i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tooth (B : Rooted S) (i : Fin 3) (z : Index) := B.atRole (B.lookup z) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tooth_tag (h : Block D v f H) (hz : markedTag D v f z) (i : Fin 3) :
    f (v (tooth B i z)) = 1 :=
  (h.2.1 _ (markedTag_active hz).2 i 0).trans hz.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tooth_active {w : View} (P : B.Physical D) (hz : markedTag D v f z)
    (hb : ¬B.bad G w.j z) (hq : z ∈ box w.q (K*w.R)) (i : Fin 3) :
    tooth B i z ∈ w.active G B K := by
  obtain ⟨he,hp⟩ := markedTag_active hz
  exact mem_active.mpr ⟨P.good.chosen_live hp _,⟨B.lookup z,i⟩,rfl,
    mem_nodes.mpr (by rw [he]; exact hq),by rw [he]; exact hb⟩
end Sweep
end OrchardTriple.FiniteRank
end
end SourceSliders
section SourceAllScales
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AllScales (P : B.Physical D) :=
  ∀ J K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, ∀ R ≥ x.1, P.Accurate x.2.2 R K ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem AllScales.localAccuracy (h : AllScales P) : LocalAccuracy P :=
  fun K J e he => (h J K e he).mono fun _ hx => hx _ le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem allScales_of_rich (h : B.Rich G) :
    ∃ P : B.Physical D, P.Geometry ∧ AllScales P := by
  obtain ⟨A⟩ := h.anchor
  obtain ⟨Y⟩ := B.drawing A
  obtain ⟨C⟩ := Y.chart A
  refine ⟨Y.physical C,Y.geometry C,fun J K ε he => ?_⟩
  apply A.localCenters (fun q T => ∀ R ≥ T, (Y.physical C).Accurate q R K ε) _ J
  intro q R hr
  by_contra ht
  have hh : ∀ᶠ n in U, ∃ t ≥ R n, ¬ (Y.physical C).Accurate (q n) t K ε := by
    filter_upwards [Ultrafilter.eventually_not.mpr ht] with n hn
    push Not at hn
    exact hn
  let T (n : ℕ) := Classical.epsilon (fun t => R n ≤ t ∧
    ¬ (Y.physical C).Accurate (q n) t K ε)
  have hh' : ∀ᶠ n in U, R n ≤ T n ∧ ¬ (Y.physical C).Accurate (q n) (T n) K ε :=
    hh.mono fun _ hn => Classical.epsilon_spec hn
  obtain ⟨_,hn,ha⟩ := (hh'.and (Y.prepared_accurate C
    (hr.larger (hh'.mono fun _ hn => hn.1)) K he)).exists
  exact hn.2 ha
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem offset_le {p : B.Node} {w : View} (hr : 0 < w.R)
    (hp : p.val ∈ box w.q (2*w.R)) (h : P.Accurate w.q w.R 2 1) (i : Fin 3) :
    |w.off P (B.atRole p i)| ≤ (1+L)*reach P.A 2 := by
  have ht := norm_sub_norm_le (w.site P p) (w.pos P p)
  have hu : ‖w.pos P p‖ ≤ ‖P.A.toContinuousLinearMap‖ * (↑(2:ℕ) : ℝ) := rank_bound hr hp
  have hk : ‖w.site P p‖ ≤ reach P.A 2 := by
    have hh : ‖w.site P p - w.pos P p‖ ≤ 1 :=
      (norm_le_l1 _).trans (h.site p (.inl hp))
    unfold reach
    linarith only [ht,hh,hu]
  have he := w.site_incident P (B.incident_at p i)
  rw [← sub_eq_iff_eq_add'.mpr he,add_mul,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ((snd_le _).trans hk)
    (mul_le_mul (B.slope_bound _) ((fst_le _).trans hk) (abs_nonneg _) (S.patch 0).L_pos.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transverse_bound {m h m' h' : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hm : |m| ≤ L) (hs : a ≤ |m - m'|) (hh : |h| ≤ C) (hh' : |h'| ≤ C) :
    l1 (Transverse.hit m h m' h') ≤ (1+L)*((C+C)/a)+C := by
  let x := (h'-h)/(m-m')
  have hx : |x| ≤ (C+C)/a := by
    rw [show x = _ from rfl,abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hh' hh))
      (abs_nonneg _)).trans (div_le_div_of_nonneg_left
        (add_nonneg ((abs_nonneg _).trans hh) ((abs_nonneg _).trans hh)) ha hs)
  change |x| + |m*x+h| ≤ _
  rw [add_mul,one_mul,add_assoc]
  refine add_le_add hx ((abs_add_le ..).trans (add_le_add ?_ hh))
  rw [abs_mul]
  exact mul_le_mul hm hx (abs_nonneg _) hL.le
end Sweep
end OrchardTriple.FiniteRank
end
end SourceAllScales
end
section
section SourceClusters
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q : Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Nearby (P : B.Physical D) (K : ℕ) (q : Index) (R : ℕ) :=
  ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
    (∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident l.val p) →
    (∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident j.val p) →
    P.assign l.val j.val ∈ box q (K*R)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearby_typical (hp : AllScales P) (J : ℕ) :
    ∃ K : ℕ, ∀ᶠ x in typical J, ∀ R ≥ x.1, Nearby P K x.2.2 R := by
  let c := (1+L)*reach P.A 2
  let d := (1+L)*((c+c)/a)+c
  refine ⟨aperture P.A (d+1),?_⟩
  filter_upwards [hp J 2 1 one_pos,hp J ⌈d⌉₊ 1 one_pos,
    (typical_local J).eventually (eventually_gt_atTop 0)] with x hx hy ht
  intro R hr l j hlj hl hj
  let w : View := ⟨x.2.2,R,0⟩
  have hR := ht.trans_le hr
  have hoff (l : Live B D) (hl : ∃ p : B.Node, p.val ∈ box x.2.2 (2*R) ∧ B.incident l.val p) :
      |w.height P l| ≤ c := by
    obtain ⟨p,hp',i,hi⟩ := hl
    unfold View.height
    rw [← hi]
    exact offset_le (w := w) hR hp' (hx R hr) i
  have hb : l1 (pairPoint w P l j) ≤ d :=
    transverse_bound (S.patch 0).pos (S.patch 0).L_pos (B.slope_bound _)
      (live_separation hlj) (hoff _ hl) (hoff _ hj)
  rw [pairPoint_eq _ _ hlj] at hb
  have he := (norm_le_l1 _).trans ((hy R hr).pair _ _ hlj (.inr (hb.trans (Nat.le_ceil _))))
  have hn := sub_le_iff_le_add.mp ((norm_sub_norm_le
    (P.scaledRank x.2.2 R (P.assign l.val j.val)) (P.scaledHit x.2.2 R l.val j.val)).trans
    ((norm_sub_rev ..).le.trans he))
  apply scaledRank_le hR
  rw [add_comm]
  exact hn.trans (add_le_add le_rfl ((norm_le_l1 _).trans hb))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Interior (P : B.Physical D) (J N A m n : ℕ) :=
  2*m ≤ n ∧ ∀ q ∈ box 0 m, ∀ R ≤ 2*m,
    box q (2*R) ⊆ box 0 (N*n) ∧ box q (A*R) ⊆ box 0 (J*n) ∧
    ∀ z ∈ box q (A*R), front P n z = 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem interior (P : B.Physical D) (A : ℕ) (hj : 1 ≤ J) (hn : 1 ≤ N) :
    ∃ u : ℕ, 1 ≤ u ∧ ∀ n : ℕ, 0 < n → Interior P J N A (n/u) n := by
  let h := 2*A+5
  obtain ⟨u,hu⟩ := exists_nat_gt (‖P.A.toContinuousLinearMap‖*(h:ℝ))
  refine ⟨u+h,by unfold h; omega,fun n hpos => ?_⟩
  let m := n/(u+h)
  have he : (u+h)*m ≤ n := Nat.mul_div_le n _
  have hh : h*m ≤ n := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans he
  have hh' : 5*m ≤ n := (Nat.mul_le_mul_right m (by unfold h; omega : 5 ≤ h)).trans hh
  change Interior P J N A m n
  refine ⟨by omega,fun q hq R hr => ?_⟩
  have hR : A*R+m ≤ h*m := by
    unfold h
    have := Nat.mul_le_mul_left A hr
    nlinarith
  refine ⟨fun z hz => box_mono ?_ (mem_box_add hz hq),
    fun z hz => box_mono (hR.trans (hh.trans (Nat.le_mul_of_pos_left n hj))) (mem_box_add hz hq),?_⟩
  · exact le_trans (by omega : 2*R+m ≤ n) (Nat.le_mul_of_pos_left _ hn)
  intro z hz
  have hz' := box_mono hR (mem_box_add hz hq)
  apply cutoff_one
  have hz'' : ‖indexReal (z-0)‖ ≤ ((h*m:ℕ):ℝ) := index_le.mpr hz'
  rw [Physical.scaledRank,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (P.A.toContinuousLinearMap.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left hz'' (norm_nonneg _)).trans
  rw [Nat.cast_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg m)).trans
  have h' : (u:ℝ)*m ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right m (Nat.le_add_right u h)).trans he
  exact h'.trans (by linarith)
end Sweep
end OrchardTriple.FiniteRank
end
end SourceClusters
section SourcePairCost
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def opposed (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (p : Ordered B D) :=
  f (v p.2.val) = 1 ∧ c p.2.val = true ∧ f (v p.1.val) = 1 ∧ c p.1.val = false
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cost (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (p : Ordered B D) :=
  if opposed v f c p then 1/(2*L) else (0 : ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cost_bound {I : Finset (Live B D)} {p : Ordered B D} (hij : i ≠ j)
    (hp : p ∈ pairSet I i j) :
    0 ≤ cost v f c p ∧ cost v f c p ≤ pairBase p := by
  have ha := (S.patch 0).pos
  have hL := (S.patch 0).L_pos
  unfold cost
  split
  · refine ⟨by positivity,one_div_le_one_div_of_le
      (ha.trans_le (live_separation (pair_diff hij hp))) ?_⟩
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (B.slope_bound _) (B.slope_bound _))
  · exact ⟨le_rfl,pairBase_nonneg p⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shade (G : Schedule D.tests) (K : ℕ) (u : View)
    (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (z : Bool) :=
  (u.population G B K).filter (fun l => f (v l.val) = 1 ∧ c l.val = z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shade_le (z : Bool) :
    (shade G K u v f c z).card ≤ (u.active G B K).card :=
  (card_filter_le _ _).trans (population_card ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shade_minor (z : Bool) :
    (shade G K u v f c (!z)).card ≤ ((tagged v f (u.active G B K)).filter
      fun l => c l ≠ z).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro l hl
  obtain ⟨hp,hf,hc⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_population.mp hp,hf⟩,by simp [hc]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cost_support {p : Ordered B D} (hp : p ∈ pairSet (u.population G B K) i j)
    (ho : opposed v f c p) :
    p ∈ shade G K u v f c false ×ˢ shade G K u v f c true := by
  obtain ⟨hj,hi⟩ := mem_pairSet.mp hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_group.mp hj).1,ho.2.2⟩,
    mem_filter.mpr ⟨(mem_group.mp hi).1,ho.1,ho.2.1⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kernel_le (x : Pt) : kernel x ≤ 1 :=
  max_le zero_le_one (by linarith [sq_nonneg x.1,sq_nonneg x.2])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cost_small {x : Τ} {z : Bool}
    (ht : 0 < x.1) (hC : 0 < C) (he : 0 < ε)
    (hc : (((moving η x).active G B K).card:ℝ) ≤ C*x.1)
    (hz : (((tagged v f ((moving η x).active G B K)).filter fun l => c l ≠ z).card:ℝ) ≤
      (ε*(2*L)/C)*x.1) (i j : Fin 3) :
    localSum P (pairLoc P) (localPairs η G B K i j) (fun _ => cost v f c) x ≤ ε := by
  let I := localPairs η G B K i j x
  let A := shade G K (moving η x) v f c
  have hx : (0:ℝ) < x.1 := by exact_mod_cast ht
  have hL := (S.patch 0).L_pos
  have hc' (b) : ((A b).card:ℝ) ≤ C*x.1 := (Nat.cast_le.mpr (shade_le b)).trans hc
  have hz' : ((A (!z)).card:ℝ) ≤ (ε*(2*L)/C)*x.1 :=
    (Nat.cast_le.mpr (shade_minor z)).trans hz
  have hprod : ((A false).card:ℝ) * ((A true).card:ℝ) ≤ (ε*(2*L)/C*x.1)*(C*x.1) := by
    cases z
    · rw [mul_comm]
      exact mul_le_mul hz' (hc' false) (by positivity) (by positivity)
    · exact mul_le_mul hz' (hc' true) (by positivity) (by positivity)
  have hsub : I.filter (opposed v f c) ⊆ A false ×ˢ A true :=
    fun p hp => cost_support (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hcard : ((I.filter (opposed v f c)).card:ℝ) ≤ (ε*(2*L)/C*x.1)*(C*x.1) := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [card_product,Nat.cast_mul]
    exact hprod
  unfold localSum
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ p ∈ I, if opposed v f c p then 1/(2*L) else (0 : ℝ) := by
      apply sum_le_sum
      intro p _
      exact mul_le_of_le_one_left (show 0 ≤ cost v f c p by unfold cost; split <;> positivity)
        (kernel_le _)
    _ = ((I.filter (opposed v f c)).card:ℝ)*(1/(2*L)) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/(2*L))).trans
      (by field_simp; exact le_rfl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lowCost (η : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (K : ℕ)
    (M : ℝ) (b : ℕ → ℕ) (ε : ℝ) (x : Τ) :=
  ∀ c ∈ colors M P v H (b x.1), ∀ i j : Fin 3,
    localSum P (pairLoc P) (localPairs η G B K i j) (fun _ => cost v f c) x ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lowCost_typical (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G (typical J) (moving η)) (hM : 1 ≤ M) (K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, lowCost η G P v f H K M b ε x := by
  obtain ⟨b,hb⟩ := h.minorities hS s hM K
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨C,hC,hc⟩ := s.count Z K
  refine ⟨b,fun ε he => ?_⟩
  have hL := (S.patch 0).L_pos
  filter_upwards [s.pos,hc,hb (ε*(2*L)/C) (by positivity)] with x ht hu hx
  intro c hc'
  obtain ⟨z,hz⟩ := hx c hc'
  exact cost_small ht hC he hu hz
end Sweep
end OrchardTriple.FiniteRank
end
end SourcePairCost
section SourceUncovered
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def debt (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (N : ℕ) (i j : Fin 3)
    (c : B.Carrier → Bool) :=
  covered P (pairLoc P) (largePairs ν G B N i j) (fun _ => cost v f c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Frugal (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (N : ℕ)
    (M : ℝ) (b : ℕ → ℕ) (J K : ℕ) (ε : ℝ) (x : Τ) :=
  ∀ i j : Fin 3, i ≠ j → ∀ c ∈ colors M P v H (b x.1),
    Light J K (debt ν G P v f N i j c) ε x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem frugal_typical (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (hM : 1 ≤ M) (hj : aperture P.A 4 ≤ J) (hn : J+1 ≤ N) (hk : aperture P.A 1 ≤ K) :
    ∃ b : ℕ → ℕ, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in typical J, Frugal ν G P v f H N M b J A ε x := by
  obtain ⟨b,hb⟩ := lowCost_typical h hS u hM K
  obtain ⟨Z⟩ := P.good.routing
  refine ⟨b,fun A ε he => ?_⟩
  obtain ⟨e,he',hc⟩ := eps_bound (half_pos he) (cap A)
  unfold Frugal
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun _ h => (h hij).elim
  have hm := pair_mass s u Z (P.measured h.data.measured) (hj.trans (by omega)) hk
    (s.includes K hn η) hij
  let ok := lowCost η G P v f H K M b e
  let w := overhead P (pairLoc P) (largePairs ν G B N i j) (localPairs η G B K i j)
    ok pairBase
  have hw : ∀ x, 0 ≤ w x := fun _ => overhead_nn fun _ _ => pairBase_nonneg _
  filter_upwards [light_of_limit hw (fun _ => overhead_small hm hj (hb e he')) J A
    (half_pos he)] with x hx
  intro _ c hcol r hr hs
  have hh (q : Index) : debt ν G P v f N i j c (x.1,x.2.1,q) ≤ w (x.1,x.2.1,q)+e :=
    cost_upper (fun _ hp => cost_bound hij hp) he'.le (fun hu _ => hu c hcol i j)
  apply (sum_le_sum (fun q _ => hh q)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc' := mul_le_mul_of_nonneg_right (box_card_le A hr x.2.2) he'.le
  linarith only [hx r hr hs,hc',mul_le_mul_of_nonneg_right hc (sq_nonneg (r:ℝ))]
end Sweep
end OrchardTriple.FiniteRank
end
end SourceUncovered
section SourceReverseCost
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q : Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem micro_lower {Z : Finset Index} (n : ℕ)
    (hz : box p (aperture P.A 1*m) ⊆ Z) :
    massAt P m ≤ (∑ z ∈ Z, micro P (m,n,z) p) / (m:ℝ)^2 := by
  let V := box 0 (aperture P.A 1*m)
  have he : ∑ i ∈ V, kernel (P.scaledRank 0 m i) =
      ∑ z ∈ V.image (fun i => p-i), micro P (m,n,z) p := by
    rw [sum_image]
    · simp only [micro,Physical.scaledRank,sub_zero,sub_sub_cancel]
    exact fun _ _ _ _ h => sub_right_inj.mp h
  unfold massAt
  rw [he]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernel_nonneg _)
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  apply hz
  rw [mem_box_comm,← index_le,sub_sub_cancel]
  rw [← index_le,sub_zero] at hi
  exact hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gain (P : B.Physical D) := κ P / 2 * (1/(2*L))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gain_pos (P : B.Physical D) : 0 < gain P := by
  have := κ_pos P
  have := (S.patch 0).L_pos
  unfold gain
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem debt_lower {Z : Finset Index} {I : Finset (Ordered B D)}
    (hij : i ≠ j) (hm : κ P / 2 ≤ massAt P m)
    (hi : I ⊆ largePairs ν G B N i j n) (ho : ∀ p ∈ I, opposed v f c p)
    (hf : ∀ p ∈ I, front P n (pairLoc P p) = 1)
    (hz : ∀ p ∈ I, box (pairLoc P p) (aperture P.A 1*m) ⊆ Z) :
    (I.card:ℝ) * gain P ≤ ∑ z ∈ Z, debt ν G P v f N i j c (m,n,z) := by
  unfold debt covered localSum
  dsimp only
  rw [← sum_div,sum_comm,sum_div,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi ?_)
  · apply sum_le_sum
    intro p hp
    rw [← sum_mul,← div_mul_eq_mul_div,hf p hp,one_mul,cost,if_pos (ho p hp)]
    exact mul_le_mul_of_nonneg_right (hm.trans (micro_lower n (hz p hp)))
      (by have := (S.patch 0).L_pos; positivity)
  intro p hp _
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (kernel_nonneg _)
    (mul_nonneg (cutoff_nonneg _) (cost_bound hij hp).1)) (sq_nonneg _)
end Sweep
end OrchardTriple.FiniteRank
end
end SourceReverseCost
section SourceTooth
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def width (L : ℝ) : ℝ := ((2*stepBound L 2 2+1 : ℕ):ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem width_pos (L : ℝ) : 0 < width L := by unfold width; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tooth_count (Z : B.Routing) (hr : 0 < R)
    (hx : ∀ z ∈ X, z ∈ box q (2*R) ∧ markedTag D v f z) (i : Fin 3)
    {I : Finset B.Carrier} (hi : ∀ z ∈ X, tooth B i z ∈ I) :
    (X.card:ℝ) ≤ width L*R*I.card := by
  let w : View := ⟨q,R,0⟩
  have hh : X.card ≤ ((2*stepBound L 2 2+1)*R)*I.card := by
    refine card_le_mul_card_image_of_maps_to hi _ fun l _ => ?_
    apply le_trans _ (through_card (w := w) Z l hr 2)
    apply card_le_card_of_injOn B.lookup
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hq,hz'⟩ := hx z hz
      exact mem_through.mpr ⟨mem_nodes.mpr (by rw [(markedTag_active hz').1]; exact hq),i,he⟩
    intro x h y k he
    have hu := congrArg Subtype.val he
    rw [(markedTag_active (hx x (mem_filter.mp h).1).2).1,
      (markedTag_active (hx y (mem_filter.mp k).1).2).1] at hu
    exact hu
  unfold width
  exact_mod_cast hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def seen (D : S.Data) (B : Rooted S) (i : Fin 3) (X : Finset Index) :=
  (X.image (tooth B i)).subtype (B.live D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_seen {l : Live B D} :
    l ∈ seen D B i X ↔ ∃ z ∈ X, tooth B i z = l.val :=
  mem_subtype.trans mem_image
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem seen_count (P : B.Physical D) (hr : 0 < R)
    (hx : ∀ z ∈ X, z ∈ box q (2*R) ∧ markedTag D v f z) (i : Fin 3)
    (hX : ε * (R:ℝ)^2 ≤ X.card) :
    ε/width L * R ≤ ((seen D B i X).card:ℝ) := by
  obtain ⟨Z⟩ := P.good.routing
  have hh := tooth_count Z hr hx i (I := X.image (tooth B i))
    (fun z hz => mem_image_of_mem _ hz)
  have he : ∀ l ∈ X.image (tooth B i), B.live D l := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact P.good.chosen_live (markedTag_active (hx _ hz).2).2 _
  rw [seen,card_subtype,filter_true_of_mem he]
  apply le_of_mul_le_mul_left _ (mul_pos (width_pos L) (by positivity : 0 < (R:ℝ)))
  rw [show width L * (R:ℝ)*(ε/width L * R) = ε * (R:ℝ)^2 from by
    have := width_pos L; field_simp]
  exact hX.trans hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def votes (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (i : Fin 3) (a : Bool) :=
  X.filter fun z => c (tooth B i z) = a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem vote_total (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (i : Fin 3)
    (z : Bool) :
    ((votes B c X i z).card:ℝ) + ((votes B c X i (!z)).card:ℝ) = X.card := by
  rw [← Nat.cast_add,votes,votes]
  have hh : (fun p => c (tooth B i p) = !z) = (fun p => ¬c (tooth B i p) = z) := by
    funext p
    cases z <;> simp
  have he : (X.filter fun p => c (tooth B i p) = !z) =
      (X.filter fun p => ¬c (tooth B i p) = z) :=
    filter_congr (fun p _ => Iff.of_eq (congrFun hh p))
  rw [he]
  exact congrArg Nat.cast (card_filter_add_card_filter_not _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def NoSplit (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (t : ℝ) :=
  ∀ i j : Fin 3, i ≠ j → t ≤ (votes B c X i true).card → t ≤ (votes B c X j false).card → False
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Dominates (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (z : Bool) (t : ℝ) :=
  ∀ i : Fin 3, ((votes B c X i (!z)).card:ℝ) ≤ t
end Sweep
end OrchardTriple.FiniteRank
end
end SourceTooth
section SourceFootprint
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}
variable {T₀ : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def supporters (D : S.Data) (B : Rooted S) (c : B.Carrier → Bool)
    (X : Finset Index) (i : Fin 3) (z : Bool) :=
  seen D B i (votes B c X i z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem support_enough (P : B.Physical D)
    (hx : X = pool (green ν G v f n) q R) (hr : 0 < R)
    (hv : ε*(R:ℝ)^2 ≤ (votes B c X i a₁).card) :
    ε/width L * R ≤ ((supporters D B c X i a₁).card:ℝ) := by
  subst X
  refine seen_count (D := D) (v := v) (f := f) (q := q) P hr ?_ i hv
  intro z hz
  obtain ⟨hl,hh,_⟩ := mem_pool.mp (mem_filter.mp hz).1
  exact ⟨hl,hh⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem support_info (P : B.Physical D) (hb : Block D v f H)
    (hx : X = pool (green ν G v f n) q R) (hz : box q (2*R) ⊆ box 0 (N*n))
    {l : Live B D} (hl : l ∈ supporters D B c X i a₁) :
    l ∈ group ((rootView ν n).population G B N) i ∧
    (f (v l.val) = 1 ∧ c l.val = a₁) ∧
    ∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident l.val p := by
  subst X
  obtain ⟨p,hp,he⟩ := mem_seen.mp hl
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_pool.mp hp
  refine ⟨mem_group.mpr ⟨mem_population.mpr ?_,?_⟩,?_,?_⟩
  · rw [← he]
    exact tooth_active (w := rootView ν n) P h₂ h₃ (hz h₁) i
  · rw [← he,tooth,B.role_at]
  · rw [← he]
    exact ⟨tooth_tag hb h₂ i,hc⟩
  · exact ⟨B.lookup p,by rw [(markedTag_active h₂).1]; exact h₁,i,he⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def toll (P : B.Physical D) (ε : ℝ) := (ε/width L)^2 * gain P / 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem toll_pos (P : B.Physical D) (he : 0 < ε) : 0 < toll P ε := by
  have := gain_pos P
  have := width_pos L
  unfold toll
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem no_split (hb : Block D v f H)
    (hx : X = pool (green ν G v f n) q R)
    (hi : Interior P J N (aperture P.A 1+K) m n) (hq : q ∈ box 0 m)
    (hnear : Nearby P K q R) (hT : κ P / 2 ≤ massAt P T₀)
    (hr : 0 < R) (h₁ : T₀ ≤ R) (h₂ : R ≤ 2*m) (he : 0 < ε)
    (hcost : ∀ i j : Fin 3, i ≠ j →
      Light J (aperture P.A 1+K) (debt ν G P v f N i j c) (toll P ε) (T₀,n,q)) :
    NoSplit B c X (ε*(R:ℝ)^2) := by
  intro i j hij hu hv
  let I := supporters D B c X j false ×ˢ supporters D B c X i true
  let Z := box q ((aperture P.A 1+K)*R)
  obtain ⟨hbig,hs,hfr⟩ := hi.2 q hq R h₂
  have hinfo (p : Ordered B D) (hp : p ∈ I) :
      p ∈ largePairs ν G B N i j n ∧ opposed v f c p ∧ pairLoc P p ∈ box q (K*R) := by
    obtain ⟨h₃,h₄⟩ := mem_product.mp hp
    obtain ⟨hl,hl',hl''⟩ := support_info P hb hx hbig h₄
    obtain ⟨hk,hk',hk''⟩ := support_info P hb hx hbig h₃
    have hh := mem_pairSet.mpr ⟨hk,hl⟩
    exact ⟨hh,⟨hl'.1,hl'.2,hk'⟩,hnear _ _ (pair_diff hij hh) hl'' hk''⟩
  have hl := debt_lower (Z := Z) hij hT (I := I) (ν := ν) (G := G) (N := N) (n := n)
    (fun p hp => (hinfo p hp).1) (fun p hp => (hinfo p hp).2.1)
    (fun p hp => hfr _ (box_mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (hinfo p hp).2.2))
    (fun p hp z hz => by
      unfold Z
      rw [add_mul]
      exact box_mono (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) le_rfl)
        (mem_box_add hz (hinfo p hp).2.2))
  have hh := hl.trans (hcost i j hij R hr hs)
  have hw := width_pos L
  have hg := gain_pos P
  have hcard : (ε/width L * R)^2 ≤ (I.card:ℝ) := by
    unfold I
    rw [sq,card_product,Nat.cast_mul]
    exact mul_le_mul (support_enough P hx hr hv) (support_enough P hx hr hu)
      (by positivity) (by positivity)
  have hh' := (mul_le_mul_of_nonneg_right hcard hg.le).trans hh
  have hpos : 0 < (ε/width L * R)^2 * gain P := by positivity
  change _ ≤ (ε/width L)^2 * gain P / 2 * (R:ℝ)^2 at hh'
  linarith only [hh',hpos]
end Sweep
end OrchardTriple.FiniteRank
end
end SourceFootprint
section SourcePolarize
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem NoSplit.other (h : NoSplit B c X t) (hij : i ≠ j)
    (hi : t ≤ (votes B c X i a₁).card) : ((votes B c X j (!a₁)).card:ℝ) ≤ t := by
  apply le_of_not_ge
  cases a₁
  · intro hj
    exact h j i hij.symm hj hi
  exact h i j hij hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem NoSplit.dominates (h : NoSplit B c X t) (hx : 2*t ≤ X.card) :
    ∃ z, Dominates B c X z t := by
  obtain ⟨z,hz⟩ : ∃ z, t ≤ (votes B c X 0 z).card := by
    by_cases hz : t ≤ (votes B c X 0 false).card
    · exact ⟨false,hz⟩
    have he := vote_total B c X 0 false
    simp only [Bool.not_false] at he
    exact ⟨true,by linarith only [hx,hz,he]⟩
  refine ⟨z,fun i => ?_⟩
  by_cases hi : (0 : Fin 3) = i
  · subst i
    have hh := h.other (by decide : (0 : Fin 3) ≠ 1) hz
    exact h.other (by decide : (1 : Fin 3) ≠ 0)
      (by linarith only [hx,hh,vote_total B c X 1 z])
  exact h.other hi hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Dominates.agree {a₂ : Bool} (h₁ : Dominates B c X a₁ t)
    (h₂ : Dominates B c Y' a₂ b) (h : X ⊆ Y') (hx : t+b < X.card) :
    a₁ = a₂ := by
  by_contra hn
  have he : (!a₂) = a₁ := by cases a₁ <;> cases a₂ <;> simp_all
  have hh : ((votes B c X 0 a₁).card:ℝ) ≤ b := by
    rw [← he]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans (h₂ 0)
  linarith only [h₁ 0,hx,hh,vote_total B c X 0 a₁]
variable {g : Index → Prop} {T₀ : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Steady (B : Rooted S) (c : B.Carrier → Bool) (g : Index → Prop) (q : Index)
    (T₀ m : ℕ) (b : ℝ) :=
  ∀ R : ℕ, T₀ ≤ R → R ≤ 2*m →
    b*(R:ℝ)^2 ≤ (pool g q R).card ∧ NoSplit B c (pool g q R) (b/16*(R:ℝ)^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Steady.some (h : Steady B c g q T₀ m b) (hb : 0 < b)
    (hl : T₀ ≤ R) (hr : R ≤ 2*m) :
    ∃ z, Dominates B c (pool g q R) z (b/16*(R:ℝ)^2) := by
  obtain ⟨hx,hh⟩ := h R hl hr
  apply hh.dominates
  have hnn := mul_nonneg hb.le (sq_nonneg (R:ℝ))
  linarith only [hx,hnn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem overlap_limit (hb : 0 < b) (hr : 0 < R) (hm : m ≤ 2*R)
    (hx : b*(R:ℝ)^2 ≤ X.card) :
    b/16*(R:ℝ)^2 + b/16*(m:ℝ)^2 < X.card := by
  have hn : (m:ℝ)^2 ≤ (2*(R:ℝ))^2 := by gcongr; exact_mod_cast hm
  have hp : 0 < b*(R:ℝ)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hn hb.le,hx,hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Steady.extend (h : Steady B c g q T₀ m b) (hb : 0 < b) (ht : 0 < T₀)
    (hd : Dominates B c (pool g q T₀) a₁ (b/16*(T₀:ℝ)^2))
    (hl : T₀ ≤ R) (hr : R ≤ 2*m) :
    Dominates B c (pool g q R) a₁ (b/16*(R:ℝ)^2) := by
  induction R,hl using Nat.le_induction with
  | base => exact hd
  | succ k hk ih =>
    obtain ⟨z,hz⟩ := h.some hb (by omega : T₀ ≤ k+1) hr
    have he := (ih (by omega)).agree hz (pool_mono (Nat.le_succ k))
      (overlap_limit hb (by omega) (by omega) (h k hk (by omega)).1)
    exact he.symm ▸ hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Steady.same {p q : Index}
    (h : Steady B c g q T₀ m b)
    (hq : q ∈ box 0 m) (hp : p ∈ box 0 m) (hb : 0 < b)
    (ht : 0 < T₀) (hm : T₀ ≤ m)
    (hd : Dominates B c (pool g p (2*m)) a₁ (b/16*(↑(2*m:ℕ):ℝ)^2)) :
    Dominates B c (pool g q T₀) a₁ (b/16*(T₀:ℝ)^2) := by
  obtain ⟨z,hz⟩ := h.some hb (le_refl _) (by omega)
  have hs : pool g q m ⊆ pool g p (2*m) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_pool.mp hx
    refine mem_pool.mpr ⟨?_,hx'⟩
    exact box_mono (by omega) (mem_box_add hx (mem_box_add hq (mem_box_comm.mp hp)))
  have he := (h.extend hb ht hz hm (by omega)).agree hd hs
    (overlap_limit hb (by omega) le_rfl (h m hm (by omega)).1)
  exact he ▸ hz
end Sweep
end OrchardTriple.FiniteRank
end
end SourcePolarize
section SourceMajorities
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {M C : ℝ} {i j : Fin 3} {c : B.Carrier → Bool}
variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}
variable {T₀ U₀ : ℕ} {j₀ : ℕ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Center (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (U₀ : ℕ) (M b : ℝ)
    (j₀ : ℕ → ℕ) (x : Τ) :=
  0 < x.1 ∧ x.1 ≤ x.2.1 / U₀ ∧
  b*(x.1:ℝ)^2 ≤ (pool (green ν G v f x.2.1) x.2.2 x.1).card ∧
  (x.2.2 ∈ box 0 (x.2.1/U₀) → ∀ c ∈ colors M P v H (j₀ x.1),
    Steady B c (green ν G v f x.2.1) x.2.2 x.1 (x.2.1 / U₀) b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem centers_typical (h : MinimalBlock G v f H) (hS : Setting S k)
    (hp : AllScales P) (s : Survey P G U (rootView ν))
    (u : Survey P G (typical J) (moving η))
    (hM : 1 ≤ M) (hj : aperture P.A 4 ≤ J) (hj' : 1 ≤ J) :
    ∃ b : ℝ, 0 < b ∧ ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∃ j₀ : ℕ → ℕ,
      ∀ᶠ x in typical J, Center ν G P v f H U₀ M b j₀ x := by
  obtain ⟨b,hb,hx⟩ := plentiful_typical h s J
  obtain ⟨K,hK⟩ := nearby_typical hp J
  let A := aperture P.A 1+K
  obtain ⟨U₀,h₀,hU⟩ := interior P A hj' (show 1 ≤ J+1 by omega)
  obtain ⟨j₀,hj₀⟩ := frugal_typical h hS s u hM hj (le_refl _) (le_refl _)
  have he : 0 < b/16 := by positivity
  have hh : ∀ᶠ t in nested, t.1 ≤ t.2/U₀ :=
    eventually_curry_iff.mpr (.of_forall fun t =>
      (eventually_ge_atTop t).filter_mono ((Nat.tendsto_div_const_atTop
        (show U₀ ≠ 0 by omega)).mono_left U_le))
  refine ⟨b,hb,U₀,h₀,j₀,?_⟩
  filter_upwards [hx,hK,hj₀ A _ (toll_pos P he),nested_typical J hh,
    (typical_global J).eventually ((eventually_gt_atTop 0).filter_mono U_le),
    (typical_local J).eventually (eventually_gt_atTop 0),
    (typical_local J).eventually ((mass_limit P).eventually
      (lt_mem_nhds (half_lt_self (κ_pos P))))] with x hx' hK' hc hm hn ht hmass
  have hi := hU _ hn
  have ht' : x.1 ≤ x.2.1 := hm.trans (Nat.div_le_self _ _)
  refine ⟨ht,hm,hx' _ le_rfl ht',?_⟩
  intro hq c hcol R hR hR'
  refine ⟨hx' R hR (hR'.trans hi.1),?_⟩
  exact no_split h.block rfl hi hq (hK' R hR) hmass.le (ht.trans_le hR) hR hR' he
    (fun i j hij => hc _ _ hij c hcol)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem common_vote (hb : 0 < b) (hc : c ∈ colors M P v H (j₀ T₀)) :
    ∃ z, ∀ q ∈ box 0 (n/U₀), Center ν G P v f H U₀ M b j₀ (T₀,n,q) →
      Dominates B c (pool (green ν G v f n) q T₀) z (b/16*(T₀:ℝ)^2) := by
  by_cases hh : ∃ q ∈ box 0 (n/U₀), Center ν G P v f H U₀ M b j₀ (T₀,n,q)
  · obtain ⟨p,hp,ht,hm,_,hh⟩ := hh
    change T₀ ≤ n/U₀ at hm
    obtain ⟨z,hz⟩ := (hh hp c hc).some hb (show T₀ ≤ 2*(n/U₀) by omega) le_rfl
    exact ⟨z,fun q hq h => (h.2.2.2 hq c hc).same hq hp hb ht hm hz⟩
  exact ⟨true,fun q hq h => (hh ⟨q,hq,h⟩).elim⟩
end Sweep
end OrchardTriple.FiniteRank
end
end SourceMajorities
end
section
section SourceRational
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E ≃ₗ[ℝ] TabCoord E
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Idx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (finrank ℝ E)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Rational (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) :=
  ∀ i, C x i ∈ K
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Ray (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) :=
  ∃ t : ℝ, t ≠ 0 ∧ Rational K C (t • x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem table_field (j : ℕ) :
    ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ ∀ u ∈ algebraicTable j, u ∈ K := by
  let L : Set ℝ := ↑(algebraicTable j)
  let K := IntermediateField.adjoin ℚ L
  let : Finite L := inferInstanceAs (Finite ↥(algebraicTable j))
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    fun u hu => (algebraicTable_alg j u hu).isIntegral
  exact ⟨K,NumberField.mk,fun _ hu => IntermediateField.subset_adjoin ℚ L hu⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projection (K : IntermediateField ℚ ℝ) :
    ∃ g : ℝ →ₗ[K] K, ∀ u : K, g u = u := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap K ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun x y h => Subtype.ext h))
  exact ⟨g,fun u => DFunLike.congr_fun hg u⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def takeK (K : IntermediateField ℚ ℝ) := (projection K).choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem takeK_coe (x : K) : takeK K x = x := (projection K).choose_spec x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coe_takeK {u : ℝ} (hu : u ∈ K) : (takeK K u : ℝ) = u :=
  congrArg Subtype.val (takeK_coe (⟨u,hu⟩ : K))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem takeK_eq {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) :
    takeK K u = takeK K v ↔ u = v :=
  ⟨fun h => by rw [← coe_takeK hu,← coe_takeK hv,h],congrArg _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem takeK_mul {u : ℝ} (hu : u ∈ K) (v : ℝ) :
    takeK K (u*v) = takeK K u * takeK K v := by
  have hh := map_smul (takeK K) (⟨u,hu⟩ : K) v
  change takeK K (u*v) = (⟨u,hu⟩ : K) * takeK K v at hh
  exact hh.trans (congrArg (· * takeK K v) (takeK_coe (⟨u,hu⟩ : K)).symm)
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rational_table (h : ∀ a ∈ U, a ∈ K)
    (hu : ∀ i, C u i ∈ U) : Rational K C u := fun i => h _ (hu i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rational.smul (h : Rational K C u) (ha : a ∈ K) : Rational K C (a • u) := by
  intro i
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact K.mul_mem ha (h _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rational.sum {ι : Type*} {z : ι → E} {I : Finset ι}
    (h : ∀ i ∈ I, Rational K C (z i)) : Rational K C (∑ i ∈ I, z i) := by
  intro j
  rw [map_sum,Finset.sum_apply]
  exact K.sum_mem fun i hi => h i hi j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exists_entry (C : Chart E) (hu : u ≠ 0) : ∃ i, C u i ≠ 0 := by
  by_contra! h
  exact hu (C.injective (by rw [map_zero]; exact funext h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rational.factor (hu : u ≠ 0) (h : Rational K C u)
    (ha : Rational K C (a • u)) : a ∈ K := by
  obtain ⟨i,hi⟩ := exists_entry C hu
  have hh := ha i
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at hh
  simpa only [mul_div_cancel_right₀ _ hi] using K.div_mem hh (h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projected {ι : Type*} {z : ι → E} {I : Finset ι}
    (h : ∀ i ∈ I, Rational K C (z i)) (hu : Rational K C u)
    {r : ι → ℝ} (he : u = ∑ i ∈ I, r i • z i) :
    u = ∑ i ∈ I, (takeK K (r i) : ℝ) • z i := by
  apply C.injective
  funext j
  have hh := congrArg (fun x => takeK K (C x j)) he
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at hh ⊢
  rw [← coe_takeK (hu j),hh]
  rw [show (↑(∑ i ∈ I, takeK K (r i * C (z i) j)) : ℝ) =
    ∑ i ∈ I, (takeK K (r i * C (z i) j):ℝ) from map_sum K.val _ _]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm (r i),takeK_mul (h i hi j)]
  change (takeK K (C (z i) j):ℝ) * (takeK K (r i):ℝ) = _
  rw [coe_takeK (h i hi j),mul_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rational.coord {ι : Type*} [Fintype ι] {B : Basis ι ℝ E}
    (h : Rational K C u) (hb : ∀ i, Rational K C (B i)) (i : ι) :
    B.equivFun u i ∈ K := by
  have hp := projected (I := univ) (fun j _ => hb j) h (B.sum_equivFun u).symm
  have he : u = B.equivFun.symm (fun j => (takeK K (B.equivFun u j) : ℝ)) := by
    rw [Basis.equivFun_symm_apply]
    exact hp
  have hh := congrFun (B.equivFun.eq_symm_apply.mp he) i
  exact hh.symm ▸ (takeK K (B.equivFun u i)).property
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_rational {z : E} (hu : Rational K C u) (hw : Rational K C w)
    (hz : Rational K C z) (he : z = a • u + b • w)
    (hi : ∀ c d : ℝ, z = c • u + d • w → c = a ∧ d = b) : a ∈ K ∧ b ∈ K := by
  have hp := projected (I := univ) (z := fun s : Bool => if s then u else w)
    (r := fun s : Bool => if s then a else b)
    (by intro s _; cases s <;> simp [hu,hw]) hz (by simpa [Fintype.sum_bool] using he)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at hp
  obtain ⟨ha,hb⟩ := hi _ _ hp
  exact ⟨ha ▸ (takeK K a).property,hb ▸ (takeK K b).property⟩
end Atlas
end OrchardTriple.FiniteRank
end
end SourceRational
section SourceInterpolate
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {ι : Type*} [Fintype ι] {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def solve (W : ι → TabCoord E) (y : TabCoord E) : ι → ℝ :=
  Classical.epsilon (fun v => y = ∑ i, v i • W i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def arrangements (ι : Type*) [Fintype ι] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Finset ℝ) : Finset ℝ :=
  let Z : Finset (TabCoord E) := Fintype.piFinset (fun _ => U)
  let W : Finset (ι → TabCoord E) := Fintype.piFinset (fun _ => Z)
  W.biUnion fun A => Z.biUnion fun y => univ.image (solve (E := E) A y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem entries {r : ι → ℝ} {y : ι → E} (h : ∀ i j, C (y i) j ∈ U)
    (hu : ∀ j, C u j ∈ U) (he : u = ∑ i, r i • y i)
    (hi : ∀ a : ι → ℝ, u = ∑ i, a i • y i → a = r) (i : ι) :
    r i ∈ arrangements ι E U := by
  let W : ι → TabCoord E := fun i => C (y i)
  have he' (a : ι → ℝ) : C u = ∑ i, a i • W i ↔ u = ∑ i, a i • y i := by
    rw [← C.injective.eq_iff (a := u) (b := ∑ i, a i • y i)]
    simp only [map_sum,map_smul,W]
  have hs : solve (E := E) W (C u) = r :=
    hi _ ((he' _).mp (Classical.epsilon_spec (p := fun v : ι → ℝ => C u = ∑ i, v i • W i)
      ⟨r,(he' r).mpr he⟩))
  exact mem_biUnion.mpr ⟨W,Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mpr (h k)),
    mem_biUnion.mpr ⟨C u,Fintype.mem_piFinset.mpr hu,mem_image.mpr ⟨i,mem_univ _,congrFun hs i⟩⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cache (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Finset ℝ) :=
  let V := insert (0:ℝ) (insert 1 U)
  V ∪ arrangements (Idx E) E V ∪ arrangements Bool E V
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_cache (h : a ∈ U) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    a ∈ cache E U := mem_union_left _ (mem_union_left _ (mem_insert_of_mem
      (mem_insert_of_mem h)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem basis_cache (h : ∀ i j, C (B i) j ∈ U) (hu : ∀ j, C u j ∈ insert 0 (insert 1 U))
    (i : Idx E) : B.equivFun u i ∈ cache E U := by
  refine mem_union_left _ (mem_union_right _ ?_)
  refine entries (C := C) (y := B) (fun j k => mem_insert_of_mem (mem_insert_of_mem (h j k)))
    hu (B.sum_equivFun u).symm ?_ i
  intro a ha
  have he : u = B.equivFun.symm a := by rw [Basis.equivFun_symm_apply]; exact ha
  exact (B.equivFun.eq_symm_apply.mp he).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_cache {z : E} (hu : ∀ j, C u j ∈ U) (hw : ∀ j, C w j ∈ U)
    (hz : ∀ j, C z j ∈ U) (he : z = a • u + b • w)
    (hi : ∀ c d : ℝ, z = c • u + d • w → c = a ∧ d = b) :
    a ∈ cache E U ∧ b ∈ cache E U := by
  let r := fun s : Bool => if s then a else b
  let y := fun s : Bool => if s then u else w
  have hh (i : Bool) : r i ∈ cache E U := by
    refine mem_union_right _ (entries (C := C) (u := z) (r := r) (y := y) ?_ ?_ ?_ ?_ i)
    · intro i j
      refine mem_insert_of_mem (mem_insert_of_mem ?_)
      cases i
      · exact hw j
      exact hu j
    · exact fun j => mem_insert_of_mem (mem_insert_of_mem (hz j))
    · simpa [r,y,Fintype.sum_bool] using he
    intro f hf
    rw [Fintype.sum_bool] at hf
    obtain ⟨ha,hb⟩ := hi _ _ hf
    ext z
    cases z
    · exact hb
    exact ha
  exact ⟨hh true,hh false⟩
end Atlas
end OrchardTriple.FiniteRank
end
end SourceInterpolate
section SourcePrimes
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sizeAt (v : AbsoluteValue K ℝ) (x : ℝ) : ℝ := v (takeK K x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sizeAt_nn (v : AbsoluteValue K ℝ) (a : ℝ) : 0 ≤ sizeAt v a := v.nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem sizeAt_zero (v : AbsoluteValue K ℝ) : sizeAt v 0 = 0 := by
  simp [sizeAt]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem sizeAt_one (v : AbsoluteValue K ℝ) : sizeAt v 1 = 1 := by
  have hh : takeK K 1 = 1 := takeK_coe (1 : K)
  simp [sizeAt,hh]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem takeK_ne (ha : a ∈ K) (hn : a ≠ 0) : takeK K a ≠ 0 := by
  intro he
  apply hn
  rw [← coe_takeK ha,he]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sizeAt_pos (v : AbsoluteValue K ℝ) (ha : a ∈ K) (hn : a ≠ 0) :
    0 < sizeAt v a := v.pos (takeK_ne ha hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sizeAt_mul (v : AbsoluteValue K ℝ) (ha : a ∈ K) (b : ℝ) :
    sizeAt v (a*b) = sizeAt v a * sizeAt v b := by
  rw [sizeAt,takeK_mul ha,map_mul]; rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Clean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Finset ℝ) (v : AbsoluteValue K ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  above : ∀ a ∈ cache E U, a ∈ K → sizeAt v a ≤ M
  below : ∀ a ∈ cache E U, a ∈ K → a ≠ 0 → 1 ≤ M * sizeAt v a
  total : ∀ (f : Idx E → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) →
    v (∑ i, f i) ≤ M * b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.pos (h : Clean E U v M) : 0 < M := one_pos.trans_le h.one
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.unit (h : Clean E U v 1) (ha : a ∈ cache E U) (hk : a ∈ K) (hn : a ≠ 0) :
    sizeAt v a = 1 :=
  le_antisymm (h.above _ ha hk) (by simpa only [one_mul] using h.below _ ha hk hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem clean_large (v : AbsoluteValue K ℝ) (U : Finset ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ M : ℝ in atTop, Clean E U v M := by
  have hh : ∀ᶠ M : ℝ in atTop, ∀ a ∈ cache E U, sizeAt v a ≤ M ∧ (sizeAt v a)⁻¹ ≤ M :=
    (eventually_all_finset _).mpr fun a _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (finrank ℝ E : ℝ)]
    with M hm hM he
  refine ⟨hM,fun a ha _ => (hm a ha).1,?_,?_⟩
  · intro a ha hk hn
    rw [← div_le_iff₀ (sizeAt_pos v hk hn),one_div]
    exact (hm a ha).2
  intro f b hb hf
  apply (v.sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hf i)).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,Idx,Fintype.card_fin] using
    (mul_le_mul_of_nonneg_right he hb)
variable [NumberField K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem good_places (K : IntermediateField ℚ ℝ) [NumberField K] (U : Finset ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S → Clean E U v.val 1 := by
  have hh : ∀ᶠ v : FinitePlace K in cofinite, ∀ a ∈ cache E U,
      a ∈ K → a ≠ 0 → sizeAt v.val a = 1 := by
    refine (eventually_all_finset _).mpr fun a _ => ?_
    by_cases h : a ∈ K ∧ a ≠ 0
    · have he : ∀ᶠ v : FinitePlace K in cofinite, v (takeK K a) = 1 :=
        FinitePlace.hasFiniteMulSupport (takeK_ne h.1 h.2)
      exact he.mono fun _ hv _ _ => hv
    exact .of_forall fun _ ha hn => (h ⟨ha,hn⟩).elim
  have hS := eventually_cofinite.mp hh
  refine ⟨hS.toFinset,fun v hv => ?_⟩
  have hh' : ∀ a ∈ cache E U, a ∈ K → a ≠ 0 → sizeAt v.val a = 1 :=
    Classical.byContradiction fun h => hv (hS.mem_toFinset.mpr h)
  refine ⟨le_rfl,?_,fun a ha hk hn => by rw [hh' a ha hk hn,one_mul],?_⟩
  · intro a ha hk
    by_cases hn : a = 0
    · simp [hn]
    exact (hh' a ha hk hn).le
  intro f b hb hf
  rw [one_mul]
  have hna : IsNonarchimedean v.val := v.add_le
  rcases (univ : Finset (Idx E)).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,map_zero]
    exact hb
  exact (hna.apply_sum_le_sup he).trans (sup'_le he _ fun i _ => hf i)
end Atlas
end OrchardTriple.FiniteRank
end
end SourcePrimes
section SourceFFrame
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  (finrank ℝ E : ℝ) + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one_budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    1 ≤ budget E := by unfold budget; simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem basis_on [FiniteDimensional ℝ E] (h : SpansOn X x) (hs : ∀ i ∈ X, s i ≠ 0) :
    ∃ B : Basis (Idx E) ℝ E, ∀ j, ∃ l ∈ X, B j = s l • x l := by
  have hh := h.inj (g := (Subtype.val : X → α)) (fun l hl => ⟨⟨l,hl⟩,rfl⟩)
  obtain ⟨B,hB⟩ := basis_in_range (span_rescaled hh
    (s := fun l => s l.val) (fun l => hs _ l.property))
  exact ⟨B,fun j => by
    obtain ⟨l,hl⟩ := hB j
    exact ⟨l.val,l.property,hl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avoids (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card) (B : Basis (Idx E) ℝ E) :
    ∃ l ∈ X, ∀ i, B.equivFun (x l) i ≠ 0 := by
  by_contra! h
  let T (i : Idx E) := X.filter fun l => B.coord i (x l) = 0
  have he : X ⊆ univ.biUnion T := by
    intro l hl
    obtain ⟨i,hi⟩ := h l hl
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hl,hi⟩⟩
  have hi (i : Idx E) : ((T i).card:ℝ) ≤ t := by
    have hh : B.coord i ≠ 0 := by
      intro hz
      have hh : B.equivFun (B i) i = 0 := DFunLike.congr_fun hz (B i)
      simp [Basis.equivFun_self] at hh
    exact (hx _ hh).le
  have hl := (Nat.cast_le (α := ℝ)).mpr ((card_le_card he).trans card_biUnion_le)
  rw [Nat.cast_sum] at hl
  have hp := hl.trans (sum_le_sum (fun i _ => hi i))
  simp only [sum_const,card_univ,nsmul_eq_mul,Idx,Fintype.card_fin] at hp
  unfold budget at hc
  linarith only [hp,hc,ht]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem frame_on [FiniteDimensional ℝ E] (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card) (hs : ∀ i ∈ X, s i ≠ 0) :
    ∃ B : Basis (Idx E) ℝ E, (∀ j, ∃ l ∈ X, B j = s l • x l) ∧
      ∃ l ∈ X, ∀ j, B.equivFun (s l • x l) j ≠ 0 := by
  have hh := hx.spans ((le_mul_of_one_le_left ht.le (one_budget E)).trans hc.le)
  obtain ⟨B,hb⟩ := basis_on hh hs
  obtain ⟨l,hl,h⟩ := avoids hx ht hc B
  exact ⟨B,hb,l,hl,fun j => by
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (hs l hl) (h _)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem choose_ray (h : ∀ i ∈ X, Ray K C (x i)) :
    ∃ s : α → ℝ, (∀ i ∈ X, s i ≠ 0) ∧ ∀ i ∈ X, Rational K C (s i • x i) := by
  unfold Ray at h
  choose! s hs hs' using h
  exact ⟨s,hs,hs'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Listed (U : Finset ℝ) (C : Chart E) (x : α → E) (X : Finset α) (s : α → ℝ) :=
  (∀ i ∈ X, s i ≠ 0) ∧ ∀ l ∈ X, ∀ i, C (s l • x l) i ∈ U
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem choose_list (h : HasTable U x X) :
    ∃ (C : Chart E) (s : α → ℝ), Listed U C x X s := by
  obtain ⟨C,h⟩ := h
  unfold Uses at h
  choose! s hs h₁ using h
  exact ⟨C,s,hs,h₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Listed.rays (h : Listed U C x X s) (hU : ∀ a ∈ U, a ∈ K) :
    ∀ i ∈ X, Ray K C (x i) :=
  fun i hi => ⟨s i,h.1 _ hi,rational_table hU (h.2 _ hi)⟩
end Atlas
end OrchardTriple.FiniteRank
end
end SourceFFrame
section SourceRelations
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shifted (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ} (hr : ∀ i, r i ≠ 0) :=
  B.unitsSMul fun i => Units.mk0 _ (hr i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shifted_apply (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ}
    (hr : ∀ i, r i ≠ 0) (i : Idx E) : shifted B hr i = r i • B i := by
  rw [shifted,Basis.unitsSMul_apply]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shifted_coord (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ}
    (hr : ∀ i, r i ≠ 0) (u : E) (a : ℝ) (i : Idx E) :
    (shifted B hr).equivFun (a • u) i = a * B.equivFun u i / r i := by
  have he : a • u = (shifted B hr).equivFun.symm
      (fun i => a * B.equivFun u i / r i) := by
    rw [Basis.equivFun_symm_apply]
    calc
      _ = ∑ i, a • B.equivFun u i • B i := by rw [← Finset.smul_sum,B.sum_equivFun]
      _ = _ := sum_congr rfl fun j _ => by
        rw [shifted_apply,smul_smul,smul_smul,div_mul_cancel₀ _ (hr j)]
  exact congrFun ((shifted B hr).equivFun.eq_symm_apply.mp he) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rational_iff (hb : ∀ i, Rational K C (B i)) :
    Rational K C u ↔ ∀ i, B.equivFun u i ∈ K := by
  refine ⟨fun h => h.coord hb,fun h => ?_⟩
  have hh := Rational.sum (I := univ) (fun i _ => (hb i).smul (h i))
  rwa [B.sum_equivFun] at hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Match (K : IntermediateField ℚ ℝ) (C D : Chart E) (a : ℝ) :=
  a ≠ 0 ∧ ∀ u, Rational K C u ↔ Rational K D (a • u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Match.refl (K : IntermediateField ℚ ℝ) (C : Chart E) : Match K C C 1 :=
  ⟨one_ne_zero,fun _ => by rw [one_smul]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Match.symm (h : Match K C D a) : Match K D C a⁻¹ := by
  refine ⟨inv_ne_zero h.1,fun v => ?_⟩
  rw [h.2,smul_inv_smul₀ h.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Match.trans (h : Match K C D a) (h' : Match K D A b) : Match K C A (b*a) :=
  ⟨mul_ne_zero h'.1 h.1,fun v => by rw [h.2,h'.2,mul_smul]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Match.ray (h : Match K C D a) (hu : Ray K C u) : Ray K D u := by
  obtain ⟨t,ht,hu⟩ := hu
  exact ⟨a*t,mul_ne_zero h.1 ht,by rw [mul_smul]; exact (h.2 _).mp hu⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Ray.smul (h : Ray K C u) (ha : a ≠ 0) : Ray K C (a • u) := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t/a,div_ne_zero ht ha,by rw [smul_smul,div_mul_cancel₀ _ ha]; exact hu⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem match_of_basis (hc : ∀ i, Rational K C (B i))
    (ha : a ≠ 0) (hd : ∀ i, Rational K D (a • B i)) : Match K C D a := by
  let hr : ∀ _ : Idx E, a ≠ 0 := fun _ => ha
  have hd' : ∀ i, Rational K D (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact hd i
  refine ⟨ha,fun v => ?_⟩
  rw [rational_iff hc,rational_iff hd']
  simp only [shifted_coord,mul_div_cancel_left₀ _ ha]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem match_of_frame (hc : ∀ i, Rational K C (B i)) (hd : ∀ i, Ray K D (B i))
    (hu : Rational K C u) (hn : ∀ i, B.equivFun u i ≠ 0) (hv : Ray K D u) :
    ∃ a : ℝ, Match K C D a := by
  unfold Ray at hd
  choose r hr h using hd
  obtain ⟨a,ha,hu'⟩ := hv
  refine ⟨a,match_of_basis hc ha ?_⟩
  have hh : ∀ i, Rational K D (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact h i
  intro i
  have he := hu'.coord hh i
  rw [shifted_coord] at he
  have hdiv : a/r i ∈ K := by
    have := K.div_mem he (hu.coord hc i)
    rwa [div_right_comm,mul_div_cancel_right₀ _ (hn i)] at this
  have hz := (h i).smul hdiv
  rwa [smul_smul,div_mul_cancel₀ _ (hr i)] at hz
end Atlas
end OrchardTriple.FiniteRank
end
end SourceRelations
section SourceArch
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def peak {ι : Type*} [Fintype ι] (g : ι → ℝ) :=
  (insert (0:ℝ) (univ.image g)).max' (insert_nonempty ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) : 0 ≤ peak g :=
  le_max' _ _ (mem_insert_self _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem le_peak {ι : Type*} [Fintype ι] (g : ι → ℝ) (i : ι) : g i ≤ peak g :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem g (mem_univ i)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_le {ι : Type*} [Fintype ι] {g : ι → ℝ} (hb : 0 ≤ b) (h : ∀ i, g i ≤ b) :
    peak g ≤ b := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_mul {ι : Type*} [Fintype ι] (g : ι → ℝ) (ha : 0 ≤ a) :
    peak (fun i => a*g i) = a*peak g := by
  apply le_antisymm (peak_le (mul_nonneg ha (peak_nonneg g))
    (fun i => mul_le_mul_of_nonneg_left (le_peak _ i) ha))
  have he : peak g ∈ insert (0:ℝ) (univ.image g) := max'_mem ..
  rcases mem_insert.mp he with he|he
  · rw [he,mul_zero]
    exact peak_nonneg _
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  rw [← hi]
  exact le_peak (fun i => a*g i) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mag (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) :=
  peak fun i => sizeAt v (C u i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mag_nonneg (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) :
    0 ≤ mag v C u := peak_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem entry_le (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) (i : Idx E) :
    sizeAt v (C u i) ≤ mag v C u := le_peak (fun i => sizeAt v (C u i)) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mag_pos (v : AbsoluteValue K ℝ) (h : Rational K C u) (hu : u ≠ 0) :
    0 < mag v C u := by
  obtain ⟨i,hi⟩ := exists_entry C hu
  exact (sizeAt_pos v (h i) hi).trans_le (entry_le ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mag_smul (v : AbsoluteValue K ℝ) (C : Chart E) (ha : a ∈ K) (u : E) :
    mag v C (a • u) = sizeAt v a * mag v C u := by
  simp only [mag,map_smul,Pi.smul_apply,smul_eq_mul,sizeAt_mul v ha]
  exact peak_mul _ (sizeAt_nn ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.mag_one (h : Clean E U v 1) (hk : Rational K C u)
    (hu : u ≠ 0) (hh : ∀ i, C u i ∈ U) : mag v C u = 1 := by
  refine le_antisymm (peak_le zero_le_one fun i => h.above _ (mem_cache (hh i) E) (hk i)) ?_
  obtain ⟨i,hi⟩ := exists_entry C hu
  exact (h.unit (mem_cache (hh i) E) (hk i) hi).symm.le.trans (entry_le ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.combine (h : Clean E U v M) {y : Idx E → E}
    {r : Idx E → ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, r i ∈ K)
    (hc : ∀ i, sizeAt v (r i)*mag v C (y i) ≤ b) :
    mag v C (∑ i, r i • y i) ≤ M*b := by
  refine peak_le (mul_nonneg h.pos.le hb) (fun j => ?_)
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,sizeAt]
  apply h.total _ _ hb
  intro i
  rw [takeK_mul (hr i),map_mul]
  exact (mul_le_mul_of_nonneg_left (entry_le v C _ j) (sizeAt_nn _ _)).trans (hc i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.eval (h : Clean E U v M)
    (hd : ∀ i j, D (B i) j ∈ U) (hu : ∀ i, D u i ∈ insert 0 (insert 1 U))
    (hc : ∀ i, Rational K C (a • B i)) (hx : Rational K C (a • u)) (ha : a ≠ 0)
    (hb : 0 ≤ b) (hh : ∀ i, mag v C (a • B i) ≤ b) :
    mag v C (a • u) ≤ M^2*b := by
  let hr : ∀ _ : Idx E, a ≠ 0 := fun _ => ha
  have hc' : ∀ i, Rational K C (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact hc i
  have hr' (i) : B.equivFun u i ∈ K := by
    have := hx.coord hc' i
    rwa [shifted_coord,mul_div_cancel_left₀ _ ha] at this
  have he : a • u = ∑ i, B.equivFun u i • (a • B i) := by
    conv => lhs; rhs; rw [← B.sum_equivFun u]
    rw [Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..
  rw [he,sq,mul_assoc]
  exact h.combine (mul_nonneg h.pos.le hb) hr' fun i =>
    mul_le_mul (h.above _ (basis_cache hd hu i) (hr' i)) (hh i) (mag_nonneg ..) h.pos.le
end Atlas
end OrchardTriple.FiniteRank
end
end SourceArch
section SourceGenericMax
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stdVec (C : Chart E) (i : Idx E) := Basis.ofEquivFun C i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem std_entry (C : Chart E) (i j : Idx E) :
    C (stdVec C i) j = if i = j then 1 else 0 := by
  have h := (Basis.ofEquivFun C).equivFun_self i j
  rw [Basis.equivFun_ofEquivFun] at h
  exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem std_rational (K : IntermediateField ℚ ℝ) (C : Chart E) (i : Idx E) :
    Rational K C (stdVec C i) := by
  intro j
  rw [std_entry]
  split <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def amp (v : AbsoluteValue K ℝ) (D C : Chart E) (a : ℝ) :=
  peak fun i => mag v C (a • stdVec D i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem amp_nn (v : AbsoluteValue K ℝ) (D C : Chart E) (a : ℝ) :
    0 ≤ amp v D C a := peak_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.bound (h : Clean E U v 1) (hu : Rational K D u) :
    mag v C (a • u) ≤ amp v D C a * mag v D u := by
  have he : a • u = ∑ i, D u i • (a • stdVec D i) := by
    have hh := (Basis.ofEquivFun D).sum_equivFun u
    rw [Basis.equivFun_ofEquivFun] at hh
    calc
      _ = a • (∑ i, D u i • stdVec D i) := by unfold stdVec; rw [hh]
      _ = _ := by
        rw [Finset.smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm ..
  calc
    _ = _ := congrArg (mag v C) he
    _ ≤ 1 * (amp v D C a * mag v D u) := by
      apply h.combine (mul_nonneg (amp_nn ..) (mag_nonneg ..)) hu
      intro i
      rw [mul_comm]
      exact mul_le_mul (le_peak (fun i => mag v C (a • stdVec D i)) i)
        (entry_le ..) (sizeAt_nn ..) (amp_nn ..)
    _ = _ := one_mul _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Listed.upper (h : Listed U D x X s) (hv : Clean E U v 1)
    (hu : ∀ a ∈ U, a ∈ K) {l : α} (hl : l ∈ X) (hn : x l ≠ 0) :
    mag v C (a • s l • x l) ≤ amp v D C a := by
  have hr := rational_table hu (h.2 l hl)
  have he := hv.bound (C := C) (a := a) hr
  rwa [hv.mag_one hr (smul_ne_zero (h.1 l hl) hn) (h.2 l hl),mul_one] at he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Clean.on_basis (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K)
    (hm : Match K D C a) (h : ∀ i j, D (B i) j ∈ U)
    (hb : 0 ≤ b) (hh : ∀ i, mag v C (a • B i) ≤ b) : amp v D C a ≤ b := by
  apply peak_le hb
  intro j
  have he : ∀ i, D (stdVec D j) i ∈ insert (0:ℝ) (insert 1 U) := by
    intro i
    rw [std_entry]
    split <;> simp
  have hc := hv.eval h he (fun i => (hm.2 _).mp (rational_table hu (h i)))
    ((hm.2 _).mp (std_rational K D j)) hm.1 hb hh
  simpa only [one_pow,one_mul] using hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Listed.typical [FiniteDimensional ℝ E] (h : Listed U D x X s)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (hx : HyperSmall X x t) (ht : 0 < t) (hn : ∀ l ∈ X, x l ≠ 0) :
    ((X.filter fun l => mag v C (a • s l • x l) ≠ amp v D C a).card:ℝ) < t := by
  let g (l) := mag v C (a • s l • x l)
  let Y := X.filter fun l => g l ≠ amp v D C a
  by_contra! hsmall
  change t ≤ (Y.card:ℝ) at hsmall
  have hy : Y.Nonempty := card_pos.mp (Nat.cast_pos.mp (ht.trans_le hsmall))
  have hs : Y ⊆ X := filter_subset _ _
  obtain ⟨l,hl,hmax⟩ := Y.exists_max_image g hy
  obtain ⟨B,hB⟩ := basis_on ((hx.mono hs le_rfl).spans hsmall) (s := s)
    (fun i hi => h.1 i (hs hi))
  apply (mem_filter.mp hl).2
  refine le_antisymm (h.upper hv hu (hs hl) (hn l (hs hl)))
    (hv.on_basis (B := B) hu hm ?_ (mag_nonneg ..) ?_)
  · intro j k
    obtain ⟨p,hp,he⟩ := hB j
    rw [he]
    exact h.2 _ (hs hp) _
  intro j
  obtain ⟨p,hp,he⟩ := hB j
  rw [he]
  exact hmax p hp
end Atlas
end OrchardTriple.FiniteRank
end
end SourceGenericMax
section SourceFieldVote
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def quota (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ := 2*budget E
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quota_ge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    2 ≤ quota E := by unfold quota; linarith only [one_budget E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    budget E ≤ quota E := by unfold quota; linarith only [one_budget E]
variable [FiniteDimensional ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shared_frame (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card)
    (hC : ∀ i ∈ X, Ray K C (x i)) (hD : ∀ i ∈ X, Ray K D (x i)) :
    ∃ a : ℝ, Match K C D a := by
  obtain ⟨s,hs,hh⟩ := choose_ray hC
  obtain ⟨B,hb,l,hl,hb'⟩ := frame_on hx ht hc hs
  refine match_of_frame (B := B) ?_ ?_ (hh _ hl) hb' ((hD _ hl).smul (hs _ hl))
  · intro j
    obtain ⟨i,hi,he⟩ := hb j
    rw [he]
    exact hh i hi
  intro j
  obtain ⟨i,hi,he⟩ := hb j
  rw [he]
  exact (hD _ hi).smul (hs _ hi)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_by_charts {c : α → Bool} (hU : ∀ a ∈ U, a ∈ K)
    (h : ∀ i, c i = true → Ray K C (x i))
    (hchart : ∀ (I : Finset α) (t : ℝ), 0 < t → (∀ i ∈ I, x i ≠ 0) →
      ∀ (D : Chart E) (s : α → ℝ), Listed U D x I s → HyperSmall I x t →
        ∀ a : ℝ, Match K D C a →
          ∃ z, ((I.filter (fun i => c i ≠ z)).card:ℝ) ≤ quota E*t) :
    Allowed (quota E) U x c := by
  intro I t ht hn hh hx
  obtain ⟨D,s,hd⟩ := choose_list hh
  let Y := I.filter fun i => c i ≠ false
  by_cases hy : (Y.card:ℝ) ≤ quota E*t
  · exact ⟨false,hy⟩
  have hc : budget E*t < Y.card := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (budget_le E) ht.le) (lt_of_not_ge hy)
  obtain ⟨a,ha⟩ := shared_frame (hx.mono (show Y ⊆ I from filter_subset _ _) le_rfl) ht hc
    (fun i hi => hd.rays hU _ (mem_filter.mp hi).1)
    (fun i hi => h i (by simpa using (mem_filter.mp hi).2))
  exact hchart I t ht hn D s hd hx a ha
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fieldTest (K : IntermediateField ℚ ℝ) (C : Chart E) (x : α → E) (i : α) : Bool :=
  decide (Ray K C (x i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_allowed (C : Chart E) (x : α → E) (hU : ∀ a ∈ U, a ∈ K) :
    Allowed (quota E) U x (fieldTest K C x) := by
  refine test_by_charts hU (C := C) (fun _ hi => of_decide_eq_true hi) ?_
  intro I t ht _ D s hd _ a ha
  have he : (I.filter fun i => fieldTest K C x i ≠ true) = ∅ := by
    refine filter_false_of_mem fun i hi hu => hu ?_
    exact decide_eq_true (ha.ray (hd.rays hU i hi))
  refine ⟨true,?_⟩
  rw [he,card_empty,Nat.cast_zero]
  exact mul_nonneg (by linarith only [quota_ge E]) ht.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Joined (U : Finset ℝ) (x : α → E) (t : ℝ) (X Y : Finset α) :=
  ∀ c, Allowed (quota E) U x c → ∃ z : Bool,
    budget E*t < ((X.filter fun i => c i = z).card:ℝ) ∧
    budget E*t < ((Y.filter fun i => c i = z).card:ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Joined.matching (h : Joined U x t X Y)
    (hU : ∀ a ∈ U, a ∈ K) (hy : HyperSmall Y x t) (ht : 0 < t)
    (hC : ∀ i ∈ X, Ray K C (x i)) (hD : ∀ i ∈ Y, Ray K D (x i)) :
    ∃ a : ℝ, Match K D C a := by
  obtain ⟨z,hx,hz⟩ := h _ (field_allowed C x hU)
  have hp := mul_pos (zero_lt_one.trans_le (one_budget E)) ht
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp (hp.trans hx))
  obtain ⟨hl,he⟩ := mem_filter.mp hl
  have he' : z = true := he.symm.trans (decide_eq_true (hC l hl))
  exact shared_frame (hy.mono (filter_subset _ _) le_rfl) ht hz
    (fun i hi => hD _ (mem_filter.mp hi).1)
    (fun i hi => of_decide_eq_true ((mem_filter.mp hi).2.trans he'))
end Atlas
end OrchardTriple.FiniteRank
end
end SourceFieldVote
section SourceMetricVote
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ExactAt (v : AbsoluteValue K ℝ) (C D : Chart E) (a : ℝ) (u : E) :=
  mag v D (a • u) = amp v C D a * mag v C u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def test (v : AbsoluteValue K ℝ) (C D : Chart E) (a : ℝ) (x : α → E) (l : α) : Bool :=
  decide (∃ t : ℝ, t ≠ 0 ∧ Rational K C (t • x l) ∧ ExactAt v C D a (t • x l))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ExactAt.smul (h : ExactAt v C D a u) (hb : b ∈ K) :
    ExactAt v C D a (b • u) := by
  unfold ExactAt at h ⊢
  rw [smul_comm a b,mag_smul v D hb,mag_smul v C hb,h,mul_left_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_iff {l : α} (hn : x l ≠ 0) (hb : b ≠ 0)
    (hu : Rational K C (b • x l)) :
    test v C D a x l = true ↔ ExactAt v C D a (b • x l) := by
  rw [test,decide_eq_true_iff]
  refine ⟨?_,fun h => ⟨b,hb,hu,h⟩⟩
  rintro ⟨t,ht,hr,he⟩
  have hh : b/t ∈ K := hr.factor (smul_ne_zero ht hn)
    (by rw [smul_smul,div_mul_cancel₀ _ ht]; exact hu)
  have he' := he.smul hh
  rwa [smul_smul,div_mul_cancel₀ _ ht] at he'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem metric_allowed [FiniteDimensional ℝ E] (hm : Match K C D a)
    (hU : ∀ a ∈ U, a ∈ K) (hv : Clean E U v 1) (x : α → E) :
    Allowed (quota E) U x (test v C D a x) := by
  refine test_by_charts hU (C := C) ?_ ?_
  · intro l hl
    obtain ⟨t,ht,hr,_⟩ := of_decide_eq_true hl
    exact ⟨t,ht,hr⟩
  intro I t ht hn A s hl hx b hb
  let z : Bool := decide (amp v A D (a*b) = amp v C D a * amp v A C b)
  refine ⟨z,?_⟩
  let L := I.filter fun l => mag v C (b • s l • x l) ≠ amp v A C b
  let R := I.filter fun l => mag v D ((a*b) • s l • x l) ≠ amp v A D (a*b)
  have hh : (I.filter fun l => test v C D a x l ≠ z) ⊆ L ∪ R := by
    intro l hh'
    obtain ⟨hi,hc⟩ := mem_filter.mp hh'
    by_contra he
    have h₁ : mag v C (b • s l • x l) = amp v A C b :=
      Classical.byContradiction fun hu => he (mem_union_left _ (mem_filter.mpr ⟨hi,hu⟩))
    have h₂ : mag v D ((a*b) • s l • x l) = amp v A D (a*b) :=
      Classical.byContradiction fun hu => he (mem_union_right _ (mem_filter.mpr ⟨hi,hu⟩))
    have hk : Rational K C ((b*s l) • x l) := by
      rw [mul_smul]
      exact (hb.2 _).mp (rational_table hU (hl.2 _ hi))
    apply hc
    apply Bool.eq_iff_iff.mpr
    rw [test_iff (hn l hi) (mul_ne_zero hb.1 (hl.1 l hi)) hk,ExactAt,
      mul_smul,← mul_smul a b,h₁,h₂]
    exact decide_eq_true_iff.symm
  have h₁ : (L.card:ℝ) < t := hl.typical hv hU hb hx ht hn
  have h₂ : (R.card:ℝ) < t := hl.typical hv hU (hb.trans hm) hx ht hn
  apply (Nat.cast_le.mpr ((card_le_card hh).trans (card_union_le L R))).trans
  rw [Nat.cast_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (quota_ge E) ht.le]
end Atlas
end OrchardTriple.FiniteRank
end
end SourceMetricVote
section SourceAgreement
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Atlas
open Module NumberField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}
variable {C D A : Chart E} {u w : E} {s : α → ℝ}
variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}
variable [FiniteDimensional ℝ E] {s' : α → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Listed.attained (h : Listed U D x X s)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (hx : HyperSmall X x t) (ht : 0 < t) (hn : ∀ l ∈ X, x l ≠ 0)
    (hy : Y ⊆ X) (hc : budget E*t < Y.card) :
    ∃ l ∈ Y, mag v C (a • s l • x l) = amp v D C a := by
  by_contra! hne
  have hh := h.typical hv hu hm hx ht hn
  have hs : Y ⊆ X.filter (fun l => mag v C (a • s l • x l) ≠ amp v D C a) :=
    fun l hl => mem_filter.mpr ⟨hy hl,hne l hl⟩
  exact hh.not_ge (((le_mul_of_one_le_left ht.le (one_budget E)).trans hc.le).trans
    (Nat.cast_le.mpr (card_le_card hs)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Joined.product (h : Joined U x t X Y)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (ht : 0 < t) (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0) :
    1 = amp v D C a * amp v C D a⁻¹ := by
  obtain ⟨z,hx₁,hy₁⟩ := h _ (metric_allowed hm hu hv x)
  obtain ⟨l,hl,he⟩ := hd.attained hv hu hm hy ht hy' (filter_subset _ _) hy₁
  obtain ⟨hl,hh⟩ := mem_filter.mp hl
  have hr := rational_table hu (hd.2 l hl)
  have hz : z = true := by
    rw [← hh,test_iff (hy' l hl) (hd.1 l hl) hr,ExactAt,he,
      hv.mag_one hr (smul_ne_zero (hd.1 l hl) (hy' l hl)) (hd.2 l hl),mul_one]
  obtain ⟨j,hj,hj'⟩ := hc.attained hv hu hm.symm hx ht hx' (filter_subset _ _) hx₁
  obtain ⟨hj,hh'⟩ := mem_filter.mp hj
  have hr' := rational_table hu (hc.2 j hj)
  have hk : Rational K D ((a⁻¹ * s j) • x j) := by
    rw [mul_smul]; exact (hm.symm.2 _).mp hr'
  have hg := (test_iff (v := v) (D := C) (a := a) (hx' j hj)
    (mul_ne_zero hm.symm.1 (hc.1 j hj)) hk).mp (hh'.trans hz)
  rw [ExactAt,mul_smul,smul_inv_smul₀ hm.1,hj',
    hv.mag_one hr' (smul_ne_zero (hc.1 j hj) (hx' j hj)) (hc.2 j hj)] at hg
  exact hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Joined.similarity (h : Joined U x t X Y)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (ht : 0 < t) (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0)
    (hr : Rational K D u) :
    mag v C (a • u) = amp v D C a * mag v D u := by
  refine le_antisymm (hv.bound hr) ?_
  have he := h.product hv hu hm ht hc hd hx hy hx' hy'
  have hh := hv.bound (C := D) (a := a⁻¹) ((hm.2 _).mp hr)
  rw [inv_smul_smul₀ hm.1] at hh
  have hp := mul_le_mul_of_nonneg_left hh (amp_nn v D C a)
  rwa [← mul_assoc,← he,one_mul] at hp
end Atlas
end OrchardTriple.FiniteRank
end
end SourceAgreement
end
end
