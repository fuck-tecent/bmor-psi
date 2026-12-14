import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.RoughPairs

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

def e (γ : ℂ) (n : G) := gE (γ * ι n)
lemma e_add (γ : ℂ) (n m : G) : e γ (n+m) = e γ n * e γ m := by
  rw [e,map_add,mul_add,gE_add]; rfl
lemma e_freq (γ θ : ℂ) (n : G) : e (γ+θ) n = e γ n * e θ n := by
  rw [e,add_mul,gE_add]; rfl
lemma e_neg (γ : ℂ) (n : G) : e γ (-n) = starRingEnd ℂ (e γ n) := by
  rw [e,e,star_gE,map_neg,mul_neg]
lemma e_sub (γ : ℂ) (n m : G) : e γ (n-m) = e γ n * starRingEnd ℂ (e γ m) := by
  rw [sub_eq_add_neg,e_add,e_neg]
lemma e_norm (γ : ℂ) (n : G) : ‖e γ n‖ = 1 := norm_gE _

def freq {d : G} (u : GMod d) := ι (reprRes u) / ι d

lemma phases {d : G} (u : GMod d) (n : G) :
    e (freq u) n = gAddChar d (gModMk d n * u) := by
  conv_rhs => rw [← mk_repr u,← map_mul,gAddChar_mk]
  change gE (ι (reprRes u) / ι d * ι n) = gE (ι (n * reprRes u) / ι d)
  rw [map_mul,mul_comm (ι n),div_mul_eq_mul_div]

lemma complete {d : G} (hd : d ≠ 0) [Fintype (GMod d)] (n : G) :
    ∑ u : GMod d, e (freq u) n = if d ∣ n then (N d : ℂ) else 0 := by
  simp_rw [phases]
  rw [sum_gAddChar_mul hd]
  simp only [gModMk_eq_zero_iff,N_nat,Complex.ofReal_natCast]

lemma ortho {d : G} (hd : d ≠ 0) [Fintype (GMod d)] {n : G} (hn : N n < N d) :
    ∑ u : GMod d, e (freq u) n = if n = 0 then (N d : ℂ) else 0 := by
  have he : d ∣ n ↔ n = 0 := ⟨fun h => Classical.byContradiction fun hh =>
    (not_le.mpr hn) (N_dvd hh h),fun h => h.symm ▸ dvd_zero _⟩
  simp only [complete hd,he]

lemma large_mod (R : ℝ) : ∃ d : G, d ≠ 0 ∧ R < N d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 R)
  have h1 := lt_of_le_of_lt (le_max_left _ _) hn
  have hu := lt_of_le_of_lt (le_max_right _ _) hn
  have he : R < N (n:G) := by
    rw [N_nat,gnorm_natCast]
    push_cast
    nlinarith
  exact ⟨n,by exact_mod_cast (show n ≠ 0 from fun h => by simp [h] at h1; linarith),he⟩

def poly {α : Type} (S : Finset α) (z : α → G) (w : α → ℂ) (γ : ℂ) :=
  ∑ n ∈ S, w n * e γ (z n)

lemma poly_le {α : Type} (S : Finset α) (z : α → G) (w : α → ℂ) (γ : ℂ) :
    ‖poly S z w γ‖ ≤ ∑ n ∈ S, ‖w n‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,e_norm,mul_one,le_refl]

lemma poly_sq {α : Type} (S : Finset α) (z : α → G) (w : α → ℂ) (γ : ℂ) :
    ((‖poly S z w γ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, (w x * starRingEnd ℂ (w y)) * e γ (z x - z y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,e_sub]
  ring

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

variable {d : G} (hd : d ≠ 0) [Fintype (GMod d)]
include hd

lemma mass_sq {α : Type} (S : Finset α) (z : α → G) (w : α → ℂ)
    (hz : Function.Injective z)
    {R : ℝ} (hR : 4*R < N d) (hs : ∀ x ∈ S, N (z x) ≤ R) :
    ∑ u : GMod d, ‖poly S z w (freq u)‖ ^ 2 =
      N d * ∑ x ∈ S, ‖w x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum]
  simp_rw [poly_sq]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · rw [← mul_sum,ortho hd (by rw [sub_self,N_zero]; exact N_pos hd)]
    simp only [sub_self,ite_true,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]
  · intro y hy hne
    have h : N (z x - z y) < N d := (N_sub _ _).trans_lt (by linarith [hs x hx,hs y hy])
    rw [← mul_sum,ortho hd h,ite_eq_right (sub_ne_zero.mpr (hz.ne hne.symm)),mul_zero]

lemma mass_one {α : Type} (S : Finset α) (z : α → G) (w : α → ℂ)
    (hz : Function.Injective z) {R : ℝ} (hR : 4*R < N d)
    (hs : ∀ x ∈ S, N (z x) ≤ R) (hw : ∀ x ∈ S, ‖w x‖ ≤ 1) :
    ∑ u : GMod d, ‖poly S z w (freq u)‖ ^ 2 ≤ N d * S.card := by
  rw [mass_sq hd S z w hz hR hs]
  apply mul_le_mul_of_nonneg_left _ (N_nn _)
  have he := sum_le_sum (s := S) (fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (hw x hx) 2)
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using he

lemma eval_single (S : Finset G) (g : Fn) (x : G) (hx : x ∈ S)
    {R : ℝ} (hR : 4*R < N d) (hs : ∀ y ∈ S, N y ≤ R) :
    (∑ u : GMod d, e (freq u) x * poly S Neg.neg g (freq u)) = N d * g x := by
  unfold poly
  simp only [mul_sum]
  rw [sum_comm]
  have he (y) (hy : y ∈ S) :
      (∑ u : GMod d, e (freq u) x * (g y * e (freq u) (-y))) =
        g y * (if x - y = 0 then (N d:ℂ) else 0) := by
    rw [← ortho hd ((N_sub x y).trans_lt (by linarith [hs x hx,hs y hy])),mul_sum]
    exact sum_congr rfl fun u _ => by rw [sub_eq_add_neg,e_add]; ring
  rw [sum_eq_single_of_mem x hx,he x hx,sub_self,ite_eq_left rfl,mul_comm]
  intro y hy hne
  rw [he y hy,ite_eq_right (sub_ne_zero.mpr hne.symm),mul_zero]

lemma triple {α : Type} (Z : Finset α) (V S : Finset G)
    (z : α → G) (a : α → ℂ) (f g : Fn)
    {R : ℝ} (hR : 4*R < N d) (hs : ∀ y ∈ S, N y ≤ R)
    (hv : ∀ x ∈ Z, ∀ v ∈ V, v+z x ∈ S) :
    (∑ u : GMod d, poly Z z a (freq u) * poly V id f (freq u) * poly S Neg.neg g (freq u)) =
      (N d:ℂ) * ∑ x ∈ Z, a x * ∑ v ∈ V, f v * g (v+z x) := by
  have hZ (γ : ℂ) : poly Z z a γ = ∑ x ∈ Z, a x * e γ (z x) := rfl
  have hV (γ : ℂ) : poly V id f γ = ∑ v ∈ V, f v * e γ v := rfl
  simp only [hZ,hV,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv'
  have he := eval_single hd S g _ (hv x hx v hv') hR hs
  calc
    _ = a x * f v * (∑ u : GMod d, e (freq u) (v+z x) * poly S Neg.neg g (freq u)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      rw [e_add]
      ring
    _ = _ := by rw [he]; ring

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

def pairSet (S : Finset G) (t : G) := S.filter (fun n => n+t ∈ S)

lemma difference (S T : Finset G) (ht : ∀ n ∈ S, ∀ m ∈ S, m-n ∈ T)
    (F : G → G → ℂ) :
    (∑ m ∈ S, ∑ n ∈ S, F m n) =
      ∑ t ∈ T, ∑ n ∈ pairSet S t, F (n+t) n := by
  simp only [pairSet,sum_filter]
  rw [sum_comm,sum_comm (s:=T)]
  apply sum_congr rfl
  intro n hn
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m-n) (fun t _ => n+t) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨ht n hn m hm,by simpa using hm⟩
  · exact fun _ h => (mem_filter.mp h).2
  · intro m _
    abel
  · intro t _
    abel
  · intro m _
    simp

def lag (S : Finset G) (a : Fn) (t : G) :=
  ∑ n ∈ pairSet S t, a (n+t) * starRingEnd ℂ (a n)

lemma fourth_rewrite (S T : Finset G) (ht : ∀ n ∈ S, ∀ m ∈ S, m-n ∈ T)
    (k : G) (a : Fn) (γ : ℂ) :
    ‖poly S (k * ·) a γ‖ ^ 4 = ‖poly T (k * ·) (lag S a) γ‖ ^ 2 := by
  have he : ((‖poly S (k * ·) a γ‖ ^ 2 : ℝ):ℂ) = poly T (k * ·) (lag S a) γ := by
    rw [poly_sq,difference S T ht,poly]
    apply sum_congr rfl
    intro t _
    rw [lag,sum_mul]
    apply sum_congr rfl
    intro n _
    rw [mul_add,add_sub_cancel_left]
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  ring

lemma lag_bound {S : Finset G} {D : ℝ} (hd : 0 < D) {a : Fn}
    (ha : ∀ n ∈ S, ‖a n‖ ≤ 1/D) (t : G) :
    ‖lag S a t‖ ≤ (pairSet S t).card / D^2 := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => 1/D * (1/D)) ?_).trans_eq ?_
  · intro n hn
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (ha _ (mem_filter.mp hn).2) (ha _ (mem_filter.mp hn).1)
      (norm_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  field_simp

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open PairSieve

structure Rough (L D : ℝ) (S : Finset G) (a : Fn) : Prop where
  hL : 1000 ≤ L
  hd : exp (minLog L) ≤ D
  hu : D ≤ exp (2*L)
  hs : S ⊆ disk (3*D)
  hr : ∀ n ∈ S, rough L n
  ha : ∀ n ∈ S, ‖a n‖ ≤ 1/D

namespace Rough
variable {L D : ℝ} {S : Finset G} {a : Fn} (t : Rough L D S a)
include t
lemma one : 1 ≤ D :=
  (one_le_exp (zero_le_one.trans (minLog_one (by linarith [t.hL])))).trans t.hd
lemma pos : 0 < D := zero_lt_one.trans_le t.one
lemma range (n : G) (hn : n ∈ S) (m : G) (hm : m ∈ S) : m-n ∈ disk (12*D) := by
  rw [mem_disk]
  exact (N_sub m n).trans (by linarith [mem_disk.mp (t.hs hn),mem_disk.mp (t.hs hm)])
lemma card : (S.card:ℝ) ≤ 141*D :=
  (Nat.cast_le.mpr (card_le_card t.hs)).trans
    ((disk_le (by linarith [t.one] : 1 ≤ 3*D)).trans_eq (by ring))
lemma zero : ‖lag S a 0‖ ≤ 141/D := by
  apply (lag_bound t.pos t.ha 0).trans
  have he : ((pairSet S 0).card:ℝ) ≤ 141*D := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans t.card
  apply (div_le_div_of_nonneg_right he (sq_nonneg D)).trans
  have := t.pos
  exact le_of_eq (by field_simp)
lemma top_bound : 12*D ≤ exp (4*L) := by
  rw [show 4*L=2*L+2*L by ring,exp_add]
  exact mul_le_mul (by linarith [t.hL,Real.add_one_le_exp (2*L)]) t.hu t.pos.le (exp_pos _).le
end Rough

theorem lags :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, ∀ S : Finset G, ∀ a : Fn, Rough L D S a →
      ∑ h ∈ disk (12*D), ‖lag S a h‖ ^ 2 ≤ 20000000 * gain L (-18/5) / D := by
  filter_upwards [rough_pairs,log_tiny (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<199/200)]
    with L hp ht
  intro D S a t
  have hd := t.pos
  have hq := gain_pos L (-18/5)
  have hv : 1 ≤ D * gain L (-18/5) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right t.hd hq.le)
    rw [gain,← exp_add]
    exact one_le_exp (by unfold minLog; linarith [log_nonneg (by linarith [t.hL] : 1 ≤ L)])
  have hn : 0 ∈ disk (12*D) := mem_disk.mpr (by rw [N_zero]; positivity)
  have he (h : G) (hh : h ∈ (disk (12*D)).erase 0) :
      ‖lag S a h‖ ^ 2 ≤ (153/D)^2 * gain L (-18/5) := by
    obtain ⟨h0,hu⟩ := mem_erase.mp hh
    have hb := hp (3*D) (t.hd.trans (by linarith)) h h0 ((mem_disk.mp hu).trans t.top_bound)
      (pairSet S h) ((filter_subset _ _).trans t.hs) (fun n h =>
        ⟨t.hr n (mem_filter.mp h).1,t.hr _ (mem_filter.mp h).2⟩)
    have hl : ‖lag S a h‖ ≤ (153/D)*gain L (-9/5) := by
      apply (lag_bound hd t.ha h).trans
      apply (div_le_div_of_nonneg_right hb (sq_nonneg D)).trans
      exact le_of_eq (by field_simp; ring)
    apply (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    rw [mul_pow,gain_pow,show (↑(2:ℕ):ℝ)*(-9/5) = -18/5 by norm_num]
  rw [← add_sum_erase _ _ hn]
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) t.zero 2) (sum_le_sum he)).trans
  have hc : (((disk (12*D)).erase 0).card:ℝ) ≤ 564*D :=
    (Nat.cast_le.mpr card_erase_le).trans ((disk_le
      (by linarith [t.one] : 1 ≤ 12*D)).trans_eq (by ring))
  rw [sum_const,nsmul_eq_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sq_nonneg _) hq.le))).trans
  field_simp
  linarith

theorem fourth :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, ∀ S : Finset G, ∀ a : Fn, Rough L D S a →
      ∀ k : G, k ≠ 0 → N k ≤ gain L (1/100) →
      ∀ d : G, d ≠ 0 → ∀ [Fintype (GMod d)], 48 * gain L (1/100)*D < N d →
        ∑ u : GMod d, ‖poly S (k * ·) a (freq u)‖ ^ 4 ≤
          N d * (20000000 * gain L (-18/5) / D) := by
  filter_upwards [lags] with L hp
  intro D S a t k hk hK d hd _ hn
  have hu (x) (hx : x ∈ disk (12*D)) : N (k*x) ≤ gain L (1/100) * (12*D) := by
    rw [N_mul]
    exact mul_le_mul hK (mem_disk.mp hx) (N_nn x) (gain_pos _ _).le
  have h4 : 4*(gain L (1/100) * (12*D)) < N d := by linarith
  simp_rw [fourth_rewrite S (disk (12*D)) t.range k a]
  rw [mass_sq hd _ _ _ (mul_right_injective₀ hk) h4 hu]
  exact mul_le_mul_of_nonneg_left (hp D S a t) (N_nn _)

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

structure Local (D Y : ℝ) (V : Finset G) : Prop where
  dy : D ≤ Y
  loc : V ⊆ disk (4*Y)
  diameter : ∀ m ∈ V, ∀ n ∈ V, N (m-n) ≤ 4*D

def reach (S V : Finset G) (k : G) := (V ×ˢ S).image fun p => p.1 + k*p.2
lemma reach_mem {S V : Finset G} {k n : G} :
    n ∈ reach S V k ↔ ∃ v ∈ V, ∃ z ∈ S, n = v+k*z := by
  simp only [reach,mem_image,Prod.exists,mem_product]
  exact ⟨fun ⟨v,z,⟨hv,hz⟩,he⟩ => ⟨v,hv,z,hz,he.symm⟩,
    fun ⟨v,hv,z,hz,he⟩ => ⟨v,z,⟨hv,hz⟩,he.symm⟩⟩

lemma sparse_disk {T : Finset G} {R : ℝ} (hr : 1 ≤ R) (n : G) (ht : ∀ m ∈ T, N (m-n) ≤ R) :
    (T.card : ℝ) ≤ 47*R := by
  have he : T.image (fun m => m-n) ⊆ disk R := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact mem_disk.mpr (ht m hm)
  have hi : Function.Injective (fun m : G => m-n) := fun _ _ h => sub_left_inj.mp h
  rw [← card_image_of_injective _ hi]
  exact (Nat.cast_le.mpr (card_le_card he)).trans (disk_le hr)

lemma H_one {L : ℝ} (hl : 1 ≤ L) : 1 ≤ gain L (1/100) := gain_eq_one hl (by norm_num)

lemma radius_bound {H D Y : ℝ} (hh : 1 ≤ H) (hd : 0 ≤ D) (hdy : D ≤ Y) :
    2 * (4*Y + H * (3*D)) ≤ 16*H*Y := by
  nlinarith [mul_le_mul_of_nonneg_left hdy (zero_le_one.trans hh),
    mul_le_mul_of_nonneg_right hh (hd.trans hdy)]

variable {L D Y : ℝ} {S V : Finset G} {a : Fn} (t : Rough L D S a)
  (w : Local D Y V) {k : G} (hk : N k ≤ gain L (1/100))

include w in
lemma Local.v_card (hd : 1 ≤ D) : (V.card:ℝ) ≤ 188*D := by
  by_cases hv : V.Nonempty
  · obtain ⟨n,hn⟩ := hv
    exact (sparse_disk (by linarith : 1 ≤ 4*D) n
      (fun m hm => w.diameter m hm n hn)).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
  linarith

include t w hk in
lemma reach_card : ((reach S V k).card:ℝ) ≤ 752*gain L (1/100)*D := by
  have he := H_one (by linarith [t.hL] : 1 ≤ L)
  have hd := one_le_mul_of_one_le_of_one_le he t.one
  by_cases hv : V.Nonempty
  · obtain ⟨n,hn⟩ := hv
    have h (m) (hm : m ∈ reach S V k) : N (m-n) ≤ 16 * gain L (1/100) * D := by
      obtain ⟨v,hv,z,hz,rfl⟩ := reach_mem.mp hm
      rw [show v+k*z-n = (v-n)+k*z by ring]
      apply (N_add _ _).trans
      apply le_trans _ (radius_bound he t.pos.le le_rfl)
      rw [N_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (w.diameter v hv n hn)
        (mul_le_mul hk (mem_disk.mp (t.hs hz)) (N_nn _) (gain_pos _ _).le)) (by norm_num)
    exact (sparse_disk (by linarith : 1 ≤ 16*gain L (1/100)*D) n h).trans_eq (by ring)
  rw [show reach S V k = ∅ by simp [reach,not_nonempty_iff_eq_empty.mp hv],
    card_empty,Nat.cast_zero]
  linarith

include t w hk in
lemma reach_space (n : G) (hn : n ∈ reach S V k) : N n ≤ 16*gain L (1/100)*Y := by
  obtain ⟨v,hv,z,hz,rfl⟩ := reach_mem.mp hn
  apply (N_add _ _).trans
  apply le_trans _ (radius_bound (H_one (by linarith [t.hL])) t.pos.le w.dy)
  rw [N_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mem_disk.mp (w.loc hv))
    (mul_le_mul hk (mem_disk.mp (t.hs hz)) (N_nn _) (gain_pos _ _).le)) (by norm_num)

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

def kernel (S : Finset G) (a : Fn) (k : G) (L D : ℝ) {d : G} (u : GMod d) :=
  752 * gain L (79/25) * D * ‖poly S (k * ·) a (freq u)‖ ^ 4 / N d

lemma kernel_nn (S : Finset G) (a : Fn) (k : G) (L : ℝ) {D : ℝ} (hd : 0 < D) {d : G}
    (u : GMod d) : 0 ≤ kernel S a k L D u := by
  have := gain_pos L (79/25)
  have := N_nn d
  unfold kernel
  positivity

theorem kernel_mass :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, ∀ S : Finset G, ∀ a : Fn, Rough L D S a →
      ∀ k : G, k ≠ 0 → N k ≤ gain L (1/100) →
      ∀ d : G, d ≠ 0 → ∀ [Fintype (GMod d)], 48 * gain L (1/100)*D < N d →
        ∑ u : GMod d, kernel S a k L D u ≤ 15040000000 * gain L (-11/25) := by
  filter_upwards [fourth] with L ht
  intro D S a t k hk hK d hd _ hn
  have h0 := N_pos hd
  have hd0 := t.pos
  have hg := gain_pos L (79/25)
  rw [show (∑ u : GMod d, kernel S a k L D u) =
      (752 * gain L (79/25) * D *
        (∑ u : GMod d, ‖poly S (k * ·) a (freq u)‖ ^ 4)) / N d by
      rw [mul_sum,sum_div]; rfl]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ht D S a t k hk hK d hd hn) (by positivity : 0 ≤ 752 * gain L (79/25) * D)) h0.le).trans
  rw [show (-11/25:ℝ) = 79/25 + -18/5 by norm_num,← gain_add]
  exact le_of_eq (by field_simp; ring)

lemma split_size {x y z D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : 0 < D) {L : ℝ} (hg : z ≤ 752 * gain L (1/100) * D) :
    x*y*z ≤ gain L (-21/20) * (y^2 + z^2) +
      752 * gain L (79/25) * D * x^4 * y := by
  have h1 := gain_pos L (-21/20)
  have h2 := gain_pos L (79/25)
  rcases le_total x (gain L (-21/20)) with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul h (by nlinarith [sq_nonneg (y-z)]) (by positivity) h1.le
  apply le_add_of_nonneg_of_le (by positivity)
  have hb : gain L (1/100) ≤ gain L (79/25) * x^3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h 3) h2.le)
    rw [gain_pow,gain_add,show (79/25:ℝ)+ ↑(3:ℕ)*(-21/20) = 1/100 by norm_num]
  apply (mul_le_mul_of_nonneg_left hg (mul_nonneg hx hy)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 752)) hd.le)
    (mul_nonneg hx hy)).trans
  exact le_of_eq (by ring)

def localSum (S V : Finset G) (k : G) (a f g : Fn) : ℂ :=
  ∑ z ∈ S, a z * ∑ v ∈ V, f v * g (v+k*z)

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

lemma local_gain {L D Y : ℝ} {S V : Finset G} {k : G} {a f g : Fn}
    (t : Rough L D S a) (w : Local D Y V) (hK : N k ≤ gain L (1/100))
    (hf : ∀ v, ‖f v‖ ≤ 1) (hg : ∀ v, ‖g v‖ ≤ 1)
    {d : G} (hd : d ≠ 0) [Fintype (GMod d)] (hu : 64 * gain L (1/100) * Y < N d) :
    ‖localSum S V k a f g‖ ≤ 940 * D * gain L (-26/25) +
      ∑ u : GMod d, kernel S a k L D u * ‖poly V id f (freq u)‖ := by
  let R := 16 * gain L (1/100) * Y
  let T := reach S V k
  let A (u : GMod d) := poly S (k * ·) a (freq u)
  let F (u : GMod d) := poly V id f (freq u)
  let B (u : GMod d) := poly T Neg.neg g (freq u)
  have h0 := N_pos hd
  have ht := t.pos
  have h1 := H_one (by linarith [t.hL] : 1 ≤ L)
  have hR : 4 * R < N d := by unfold R; linarith
  have hT : ∀ y ∈ T, N y ≤ R := reach_space t w hK
  have hV (y) (hy : y ∈ V) : N (id y) ≤ R := by
    apply (mem_disk.mp (w.loc hy)).trans
    unfold R
    linarith [mul_le_mul_of_nonneg_right h1 (ht.le.trans w.dy),show 0 ≤ Y from ht.le.trans w.dy]
  have hB : (∑ u, ‖B u‖^2) ≤ N d * (752 * gain L (1/100) * D) :=
    (mass_one hd T Neg.neg g neg_injective hR
      (fun y hy => (N_neg y).le.trans (hT _ hy)) (fun _ _ => hg _)).trans
      (mul_le_mul_of_nonneg_left (reach_card t w hK) h0.le)
  have hF : (∑ u, ‖F u‖^2) ≤ N d * (188*D) :=
    (mass_one hd V id f Function.injective_id hR hV (fun _ _ => hf _)).trans
      (mul_le_mul_of_nonneg_left (w.v_card t.one) h0.le)
  have hb (u) : ‖B u‖ ≤ 752*gain L (1/100)*D := by
    apply (poly_le T Neg.neg g _).trans
    apply (sum_le_sum (fun y (_ : y ∈ T) => hg y)).trans
    simpa only [sum_const,nsmul_eq_mul,mul_one] using reach_card t w hK
  have he : (∑ u, A u * F u * B u) = (N d:ℂ) * localSum S V k a f g :=
    triple hd S V T (k * ·) a f g hR hT
      (fun z hz v hv => reach_mem.mpr ⟨v,hv,z,hz,rfl⟩)
  have hpoint (u) : ‖A u * F u * B u‖ ≤
      gain L (-21/20) * (‖F u‖ ^ 2 + ‖B u‖ ^ 2) +
      N d * (kernel S a k L D u * ‖F u‖) := by
    rw [norm_mul,norm_mul]
    apply (split_size (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ht (hb u)).trans
    rw [← mul_assoc (N d),kernel,mul_div_cancel₀ _ h0.ne']
  apply le_of_mul_le_mul_left _ h0
  have hn : N d * ‖localSum S V k a f g‖ = ‖∑ u, A u * F u * B u‖ := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
  rw [hn]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u _ => hpoint u)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,mul_add (N d)]
  apply add_le_add _ le_rfl
  have h2 := gain_pos L (-21/20)
  apply (mul_le_mul_of_nonneg_left (add_le_add hF hB) h2.le).trans
  have hc : N d * (188 * D) ≤ N d * (188 * gain L (1/100)*D) := by gcongr; nlinarith [ht]
  apply (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) h2.le).trans
  rw [show (-26/25:ℝ) = -21/20 + 1/100 by norm_num,← gain_add]
  exact le_of_eq (by ring)
