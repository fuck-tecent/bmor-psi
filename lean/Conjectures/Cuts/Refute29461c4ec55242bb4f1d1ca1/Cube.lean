import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Packet

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Cube.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## CubeMean -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {α β : Type} {s : Finset α} {t : Finset β}

def mean (s : Finset α) (f : α → ℝ) := (∑ a ∈ s, f a) / s.card

theorem mean_congr {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) : mean s f = mean s g := by
  rw [mean,mean,sum_congr rfl h]

theorem mean_const (hs : s.Nonempty) (x : ℝ) : mean s (fun _ => x) = x := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem mean_le {f g : α → ℝ} (h : ∀ a ∈ s, f a ≤ g a) : mean s f ≤ mean s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mean_bound {f : α → ℝ} {X : ℝ} (hx : 0 ≤ X) (h : ∀ a ∈ s, f a ≤ X) :
    mean s f ≤ X := by
  by_cases hs : s.Nonempty
  · exact (mean_le h).trans_eq (mean_const hs X)
  · rw [not_nonempty_iff_eq_empty.mp hs]; simpa [mean] using hx

theorem abs_mean_le (s : Finset α) (f : α → ℝ) :
    |mean s f| ≤ mean s (fun x => |f x|) := by
  rw [mean,mean,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem mean_comm (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun a => mean t (f a)) = mean t (fun b => mean s fun a => f a b) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_sum (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun a => ∑ b ∈ t, f a b) = ∑ b ∈ t, mean s (fun a => f a b) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem mean_mul_left (s : Finset α) (f : α → ℝ) (c : ℝ) :
    mean s (fun a => c * f a) = c * mean s f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_mul_right (s : Finset α) (f : α → ℝ) (c : ℝ) :
    mean s (fun a => f a * c) = mean s f * c := by
  rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mean_add (s : Finset α) (f g : α → ℝ) :
    mean s (fun a => f a+g a) = mean s f+mean s g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_product (s : Finset α) (t : Finset β) (f : α × β → ℝ) :
    mean (s ×ˢ t) f = mean s (fun a => mean t (fun b => f (a,b))) := by
  simp only [mean,← sum_div,sum_product,card_product,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem mean_pair (s : Finset α) (f : α → ℝ) :
    (mean s f)^2 = mean (s ×ˢ s) (fun p => f p.1*f p.2) := by
  rw [sq,mean_product]
  simp only [mean_mul_left,mean_mul_right]

theorem mean_sq_le (s : Finset α) (f : α → ℝ) :
    (mean s f)^2 ≤ mean s (fun a => (f a)^2) := by
  by_cases h : s.Nonempty
  · have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
    have ht := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at ht
    rw [mean,mean,div_pow]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right ht (sq_nonneg (s.card:ℝ))
      _ = _ := by field_simp
  · simp [not_nonempty_iff_eq_empty.mp h,mean]

theorem mean_pow4_le (s : Finset α) (f : α → ℝ) :
    (mean s f)^4 ≤ mean s (fun a => (f a)^4) := by
  simp only [show (4:ℕ)=2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (mean_sq_le s f) _).trans (mean_sq_le _ _)

theorem mean_pow8_le (s : Finset α) (f : α → ℝ) :
    (mean s f)^8 ≤ mean s (fun a => (f a)^8) := by
  simp only [show (8:ℕ)=4*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (mean_pow4_le s f) _).trans (mean_sq_le _ _)

theorem sum_translate {G : Type} [AddCommGroup G] (s t : Finset G) (f : G → ℝ) (x : G)
    (h : ∀ y : G, f y ≠ 0 → y ∈ t ∧ y-x ∈ s) :
    (∑ y ∈ s, f (y+x)) = ∑ y ∈ t, f y := by
  classical
  have hi : Set.InjOn (fun y : G => y+x) s := fun _ _ _ _ he => add_right_cancel he
  rw [← sum_image hi]
  trans ∑ y ∈ (s.image (fun y => y+x) ∪ t), f y
  · refine sum_subset subset_union_left ?_
    intro y _ hy
    by_contra he
    exact hy (mem_image.mpr ⟨y-x,(h y he).2,sub_add_cancel y x⟩)
  · symm
    refine sum_subset subset_union_right ?_
    intro y _ hy
    by_contra he
    exact hy (h y he).1

theorem mean_sample (n : ℕ) (f : Label → ℝ) :
    average (sample n) f = mean (slopes n) (fun z => mean (lifts n) fun l => f (label z l)) := by
  rw [average,sample,sum_map,card_map]
  exact mean_product (slopes n) (lifts n) (fun p => f (label p.1 p.2))


end IndependentPowerAudit.Cube

end

end

/-! ## CubeLine -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

/- Counting non-axis-aligned fibers with a signed Bézout coordinate. -/
theorem line_fiber {α : Type} {s : Finset α} {X Y : α → ℤ} {a b r : ℤ}
    (ha : a ≠ 0) (hi : Set.InjOn (fun p => (X p,Y p)) s)
    (h : ∀ p ∈ s, a*X p+b*Y p=r) {A R : ℝ}
    (hy : ∀ p ∈ s, |(Y p:ℝ)| ≤ R)
    (hA : 0 ≤ A) (hle : (a.gcd b:ℝ)*(2*R) ≤ |(a:ℝ)| * A) :
    (s.card:ℝ) ≤ 2*A+1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨o,ho⟩ := hs
    let v (p : α) := a.gcdA b*(Y p-Y o) - a.gcdB b*(X p-X o)
    have he (p : α) (hp : p ∈ s) : a*v p = (a.gcd b:ℤ)*(Y p-Y o) := by
      unfold v
      rw [Int.gcd_eq_gcd_ab]
      linear_combination a.gcdB b*(h o ho - h p hp)
    have hv : Set.MapsTo v s (side ⌊A⌋₊) := by
      intro p hp
      have hz : (a:ℝ) ≠ 0 := by exact_mod_cast ha
      have hvp : |(v p:ℝ)| ≤ A := by
        apply le_of_mul_le_mul_left _ (abs_pos.mpr hz)
        have hp' := he p hp
        have hr : (a:ℝ)*(v p:ℝ) = (a.gcd b:ℝ)*((Y p:ℝ)-Y o) := by exact_mod_cast hp'
        rw [← abs_mul,hr,abs_mul,abs_of_nonneg (Nat.cast_nonneg (a.gcd b))]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hle
        exact (abs_sub _ _).trans (by linarith [hy p hp,hy o ho])
      have hvp' : (v p).natAbs ≤ ⌊A⌋₊ := Nat.le_floor (by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
        exact hvp)
      exact mem_Icc.mpr (by omega)
    have hi' : Set.InjOn v s := by
      intro p hp q hq hpq
      have hg : (a.gcd b:ℤ) ≠ 0 := by
        exact_mod_cast (show a.gcd b ≠ 0 by simp [ha])
      have he' := he p hp
      rw [hpq,he q hq] at he'
      have hy' : Y q = Y p := by linarith [mul_left_cancel₀ hg he']
      have h1 := (h q hq).trans (h p hp).symm
      rw [hy'] at h1
      have hx' := mul_left_cancel₀ ha (add_right_cancel h1)
      exact hi hp hq (Prod.ext hx'.symm hy'.symm)
    have hc := card_le_card_of_injOn v hv hi'
    rw [side_card] at hc
    have hc' : (s.card:ℝ) ≤ 2*(⌊A⌋₊:ℝ)+1 := by exact_mod_cast hc
    linarith [Nat.floor_le hA]
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
    positivity

theorem flat_bound {α : Type} (s : Finset α) (g : α → ℤ)
    {M : ℝ} (hc : ∀ r : ℤ, ((s.filter fun p => g p = r).card:ℝ) ≤ M)
    (t : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ r ∈ t, 0 ≤ f r)
    (hz : ∀ p ∈ s, g p ∉ t → f (g p)=0) :
    (∑ p ∈ s, f (g p)) ≤ M*(∑ r ∈ t, f r) := by
  have he (p : α) (hp : p ∈ s) : f (g p) = ∑ r ∈ t, if g p = r then f r else 0 := by
    by_cases ht : g p ∈ t
    · simp [ht]
    · simp [ht,hz p hp ht]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc r) (hf _ hr)


end IndependentPowerAudit.Cube

end

end

/-! ## CubeFFT -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

/- Orthogonality and a fourth-power sampling bound. -/
theorem window_ortho {m L : ℕ} (hm : 2*L < m) {r t : ℤ}
    (hr : r ∈ side L) (ht : t ∈ side L) :
    ∑ z ∈ grid m, z^r*conj (z^t) = if r=t then (m:ℂ) else 0 := by
  have hp : 0 < m := by omega
  have he : (m:ℤ) ∣ r-t ↔ r=t := by
    constructor
    · intro h
      have h1 := mem_Icc.mp hr
      have h2 := mem_Icc.mp ht
      by_contra hne
      have h3 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr h)
      have h4 : |r-t| < (m:ℤ) := abs_lt.mpr (by omega)
      exact h4.not_ge h3
    · rintro rfl
      simp
  have ho := grid_ortho hp (r-t)
  simp only [he] at ho
  rw [← ho]
  refine sum_congr rfl fun z hz => ?_
  have h : z^t*conj (z^t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,grid_unit hp hz]
    simp
  calc
    _ = z^(r-t)*(z^t*conj (z^t)) := by
      rw [← mul_assoc,← zpow_add₀ (grid_ne hp hz),sub_add_cancel]
    _ = _ := by rw [h,mul_one]

def kern (L : ℕ) (x z : ℂ) := ∑ r ∈ side L, x^r * conj (z^r)

theorem kern_eval {m L : ℕ} (hm : 2*L < m) {r : ℤ} (hr : r ∈ side L) (x : ℂ) :
    ∑ z ∈ grid m, z^r * kern L x z = (m:ℂ)*x^r := by
  simp only [kern,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem r hr]
  · simp_rw [mul_left_comm (_^r) (x^r) _,← mul_sum]
    rw [window_ortho hm hr hr,ite_eq_left rfl,mul_comm]
  · intro t ht hne
    simp_rw [mul_left_comm (_^r) (x^t) _,← mul_sum]
    rw [window_ortho hm hr ht,ite_eq_right hne.symm,mul_zero]

theorem kern_mass {m L : ℕ} (hm : 2*L < m) {x : ℂ} (hx : ‖x‖ = 1) :
    (∑ z ∈ grid m, ‖kern L x z‖^2) = (m:ℝ)*(2*L+1) := by
  have he (z : ℂ) : ((‖kern L x z‖^2:ℝ):ℂ) =
      ∑ r ∈ side L, conj (x^r)*(z^r*kern L x z) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
    conv_lhs => lhs; rw [kern,map_sum]
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul,starRingEnd_self_apply,mul_assoc]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  trans ∑ _ ∈ side L, (m:ℂ)
  · refine sum_congr rfl fun r hr => ?_
    rw [← mul_sum,kern_eval hm hr,mul_comm (m:ℂ),← mul_assoc,
      mul_comm _ (x^r),Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hx]
    simp
  · rw [sum_const,nsmul_eq_mul,side_card]
    push_cast
    ring

def poly (L : ℕ) (f : ℤ → ℂ) (x : ℂ) := ∑ r ∈ side L, f r*x^r

theorem kern_sq {m L : ℕ} (hm : 4*L < m) (f : ℤ → ℂ) {x : ℂ} (hx : ‖x‖ = 1) :
    ∑ z ∈ grid m, (poly L f z)^2 * kern (2*L) x z = (m:ℂ)*(poly L f x)^2 := by
  have h (z : ℂ) (hz : z ≠ 0) : (poly L f z)^2 =
      ∑ r ∈ side L, ∑ t ∈ side L, (f r*f t)*z^(r+t) := by
    rw [sq,poly,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [zpow_add₀ hz]
    ring
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [h x h0,mul_sum]
  trans ∑ z ∈ grid m, ∑ r ∈ side L, ∑ t ∈ side L,
      (f r*f t)*(z^(r+t)*kern (2*L) x z)
  · refine sum_congr rfl fun z hz => ?_
    rw [h z (grid_ne (by omega) hz)]
    simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hrt : r+t ∈ side (2*L) := by
    obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
    obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr (by omega)
  rw [← mul_sum,kern_eval (by omega : 2*(2*L)<m) hrt]
  ring

theorem poly_fourth {m L : ℕ} (hm : 4*L < m) (f : ℤ → ℂ)
    {x : ℂ} (hx : ‖x‖ = 1) :
    ‖poly L f x‖^4 ≤ ∑ z ∈ grid m, ‖poly L f z‖^4 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hl : (m:ℝ)*‖poly L f x‖^2 ≤
      ∑ z ∈ grid m, ‖poly L f z‖^2 * ‖kern (2*L) x z‖ := by
    have h := norm_sum_le (grid m) (fun z => (poly L f z)^2 * kern (2*L) x z)
    rw [kern_sq hm f hx] at h
    simpa only [norm_mul,norm_pow,Complex.norm_natCast] using h
  have hcs := (pow_le_pow_left₀ (by positivity) hl 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [kern_mass (by omega : 2*(2*L)<m) hx,mul_pow] at hcs
  simp only [← pow_mul,show (2:ℕ)*2=4 by decide] at hcs
  have hw : (2:ℝ)*(↑(2*L:ℕ))+1 ≤ m := by
    exact_mod_cast (show 2*(2*L)+1 ≤ m by omega)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine hcs.trans ?_
  rw [mul_comm ((m:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_left hw hp.le)
    (sum_nonneg fun _ _ => by positivity)


def delta (w : ℤ → ℝ) (s r : ℤ) : ℂ := (w r*w (r+s):ℝ)

def residue (n : ℕ) (s : ℤ) : ℕ :=
  (if s<0 then s+100*(n:ℤ) else s).toNat

theorem residue_inj (_hn : 0 < n) : Set.InjOn (residue n) (side n) := by
  intro a ha b hb he
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
  unfold residue at he
  split_ifs at he <;> omega

theorem residue_bound (hn : 0 < n) {s : ℤ} (hs : s ∈ side n) :
    residue n s ∈ range (100*n) := by
  obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
  rw [mem_range,residue]
  split_ifs <;> omega

theorem delta_cyclic (hn : 0 < n) {s : ℤ} (hs : s ∈ side n)
    {r : ℤ} (hr : r ∈ side (2*n)) (w : ℤ → ℝ) :
    delta w s r = (derivative n w (residue n s) r : ℂ) := by
  obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  suffices cyclicRep n (r + residue n s) = r + s by
    rw [delta,derivative,this]
  have ht := Int.emod_eq_of_lt (by omega : 0 ≤ r+s+50*(n:ℤ))
    (by omega : r+s+50*(n:ℤ)<100*n)
  rw [cyclicRep,residue]
  split_ifs
  · rw [Int.toNat_of_nonneg (by omega), show r+(s+100*(n:ℤ))+50*n = r+s+50*n+100*n by omega,
      Int.add_emod,Int.emod_self,add_zero,Int.emod_emod,ht,add_sub_cancel_right]
  · rw [Int.toNat_of_nonneg (by omega),ht,add_sub_cancel_right]

theorem delta_ft (hn : 0<n) {s : ℤ} (hs : s ∈ side n) (w : ℤ → ℝ) (z : ℂ) :
    Packet.ft n (delta w s) z = 100*coeff n w (residue n s) z := by
  unfold Packet.ft coeff shortFT
  have he : (∑ r ∈ side (2*n), delta w s r * z^r) =
      ∑ r ∈ side (2*n), (derivative n w (residue n s) r:ℂ) * z^r :=
    sum_congr rfl fun _ hr => congrArg (·*z^_) (delta_cyclic hn hs hr w)
  rw [he]
  push_cast
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

def coeffMoment (n : ℕ) (w : ℤ → ℝ) (s : ℤ) :=
  ∑ z ∈ grid (100*n), ‖coeff n w (residue n s) z‖^4

theorem delta_fourth (hn : 0 < n) {s : ℤ} (hs : s ∈ side n) (w : ℤ → ℝ)
    {x : ℂ} (hx : ‖x‖=1) :
    ‖Packet.ft n (delta w s) x‖^4 ≤ 100^4*coeffMoment n w s := by
  have hl : ‖Packet.ft n (delta w s) x‖^4 ≤
      ∑ z ∈ grid (100*n), ‖Packet.ft n (delta w s) z‖^4 := by
    simp only [Packet.ft,norm_div,Complex.norm_natCast,div_pow]
    rw [← sum_div]
    exact div_le_div_of_nonneg_right
      (poly_fourth (by omega : 4*(2*n)<100*n) (delta w s) hx) (by positivity)
  apply hl.trans
  simp only [delta_ft hn hs w,norm_mul,Complex.norm_ofNat,mul_pow,← mul_sum,coeffMoment]
  exact le_rfl

theorem delta_moments (hn : 0 < n) (w : ℤ → ℝ) :
    (∑ s ∈ side n, coeffMoment n w s) ≤ 100*n*cubeEnergy n w := by
  have hi : (side n).image (residue n) ⊆ range (100*n) :=
    image_subset_iff.mpr fun _ hs => residue_bound hn hs
  have hm : (0:ℝ) < 100*n := by positivity
  unfold cubeEnergy
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ hm.ne']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi
    (f:= fun s => ∑ z ∈ grid (100*n), ‖coeff n w s z‖^4) (fun _ _ _ => by positivity))
  rw [sum_image (residue_inj hn)]
  exact le_rfl



end IndependentPowerAudit.Cube

end

end

/-! ## CubeCoset -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

/- A probability-free convolution estimate on the multiplicative grids.
   All sums have counting measure. -/
variable {d e m : ℕ} {z x : ℂ}

theorem grid_mul (hm : 0<m) (hz : z ∈ grid m) (hx : x ∈ grid m) :
    z*x ∈ grid m := by
  rw [grid_mem hm,mul_pow,(grid_mem hm).mp hz,(grid_mem hm).mp hx,one_mul]

theorem grid_incl (hd : 0<d) (hm : 0<m) (h : d ∣ m) : grid d ⊆ grid m := by
  intro x hx
  rw [grid_mem hm]
  obtain ⟨t,ht⟩ := h
  rw [ht,pow_mul,(grid_mem hd).mp hx,one_pow]

theorem grid_shift {α : Type} [AddCommMonoid α] (hm : 0<m) (hz : z ∈ grid m)
    (f : ℂ → α) : (∑ x ∈ grid m, f (z*x)) = ∑ x ∈ grid m, f x :=
  sum_permute _ f (fun x => z*x) (fun _ => grid_mul hm hz)
    (fun _ _ _ _ he => mul_left_cancel₀ (grid_ne hm hz) he)

theorem grid_lcm (hd : 0<d) (he : 0<e) (hz : z ∈ grid (d.lcm e)) :
    ∃ a ∈ grid d, ∃ b ∈ grid e, z=a*b := by
  let g := d.gcd e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hl : 0 < d.lcm e := Nat.lcm_pos hd he
  have hu : Nat.Coprime (d/g) (e/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨u,v,h⟩ := hu.isCoprime
  have h1 : e/g*d = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right d e),mul_comm e,Nat.gcd_mul_lcm]
  have h2 : d/g*e = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),Nat.gcd_mul_lcm]
  refine ⟨z^(v*((e/g:ℕ):ℤ)), ?_,z^(u*((d/g:ℕ):ℤ)), ?_,?_⟩
  · rw [grid_mem hd,← zpow_natCast,← zpow_mul,mul_assoc,← Nat.cast_mul,h1,zpow_mul',
      zpow_natCast,(grid_mem hl).mp hz,one_zpow]
  · rw [grid_mem he,← zpow_natCast,← zpow_mul,mul_assoc,← Nat.cast_mul,h2,zpow_mul',
      zpow_natCast,(grid_mem hl).mp hz,one_zpow]
  · rw [mul_comm,← zpow_add₀ (grid_ne hl hz),h,zpow_one]

def Invariant (d : ℕ) (f : ℂ → ℝ) : Prop := ∀ u ∈ grid d, ∀ x, f (u*x) = f x

theorem Invariant.lcm {f : ℂ → ℝ} (hf : Invariant d f) (hg : Invariant e f)
    (hd : 0<d) (he : 0<e) : Invariant (d.lcm e) f := by
  intro u hu x
  obtain ⟨a,ha,b,hb,rfl⟩ := grid_lcm hd he hu
  rw [mul_assoc,hf a ha,hg b hb]

theorem Invariant.sum {f : ℂ → ℝ} (hf : Invariant d f) (hd : 0<d) :
    (∑ u ∈ grid d, f u) = (d:ℝ)*f 1 := by
  have h (u : ℂ) (hu : u ∈ grid d) : f u = f 1 := by simpa using hf u hu 1
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,grid_card hd]

theorem periodic_product {f g : ℂ → ℝ}
    (hm : 0<m) (hd : 0<d) (he : 0<e) (hdm : d ∣ m) (hem : e ∣ m)
    (hf : Invariant d f) (hg : Invariant e g)
    (hf' : ∀ x ∈ grid m, 0 ≤ f x) (hg' : ∀ x ∈ grid m, 0 ≤ g x) :
    ((d.lcm e:ℕ):ℝ) * (∑ x ∈ grid m, f x*g x) ≤
      (∑ x ∈ grid m, f x)*(∑ x ∈ grid m, g x) := by
  let S (y : ℂ) := ∑ x ∈ grid m, f x*g (y*x)
  have h1 : Invariant d S := by
    intro u hu y
    conv_rhs => unfold S; rw [← grid_shift hm (grid_incl hd hm hdm hu)]
    unfold S
    refine sum_congr rfl fun x _ => ?_
    rw [hf u hu,mul_assoc,mul_left_comm u y x]
  have h2 : Invariant e S := by
    intro u hu y
    unfold S
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc,hg u hu]
  have h3 := (h1.lcm h2 hd he).sum (Nat.lcm_pos hd he)
  have h4 : (∑ u ∈ grid (d.lcm e), S u) ≤ ∑ u ∈ grid m, S u :=
    sum_le_sum_of_subset_of_nonneg
      (grid_incl (Nat.lcm_pos hd he) hm (Nat.lcm_dvd hdm hem))
      (fun u hu _ => sum_nonneg fun x hx => mul_nonneg (hf' x hx)
        (hg' _ (grid_mul hm hu hx)))
  rw [h3] at h4
  unfold S at h4
  simp only [one_mul] at h4
  refine h4.trans (le_of_eq ?_)
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum]
  simp_rw [mul_comm _ x]
  rw [grid_shift hm hx]


abbrev Trip := ℂ × ℂ × ℂ

def triples (m : ℕ) : Finset Trip := grid m ×ˢ grid m ×ˢ grid m

def freq (p : Trip) : ℂ := p.1 * (p.2.1 * p.2.2)

def weight (f g : ℂ → ℝ) (p : Trip) : ℝ := f (p.2.1*p.1) * g (p.2.2*p.1)

def bind (m : ℕ) (W : Trip → ℝ) (F : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∑ p ∈ triples m, W p * F (x*freq p)

theorem triple_mem (p : Trip) :
    p ∈ triples m ↔ p.1 ∈ grid m ∧ p.2.1 ∈ grid m ∧ p.2.2 ∈ grid m := by
  simp only [triples,mem_product]

theorem freq_mem (hm : 0<m) {p : Trip} (hp : p ∈ triples m) : freq p ∈ grid m := by
  obtain ⟨hc,ha,hb⟩ := (triple_mem p).mp hp
  exact grid_mul hm hc (grid_mul hm ha hb)

theorem bind_transport {W : Trip → ℝ} {F : ℂ → ℝ} (h : Invariant d F) :
    Invariant d (bind m W F) := by
  intro u hu x
  refine sum_congr rfl fun p _ => ?_
  rw [mul_assoc u,h u hu]

theorem bind_invariant (hm : 0<m) (hd : 0<d) (he : 0<e) (hdm : d ∣ m) (hem : e ∣ m)
    {f g : ℂ → ℝ} (hf : Invariant d f) (hg : Invariant e g) (A F : ℂ → ℝ) :
    Invariant (d.lcm e) (bind m (fun p => weight f g p * A p.1) F) := by
  apply Invariant.lcm _ _ hd he
  · intro u hu x
    simp only [bind,triples,sum_product]
    refine sum_congr rfl fun c _ => ?_
    conv_rhs => rw [← grid_shift hm (grid_incl hd hm hdm hu)]
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    simp only [weight,freq,mul_assoc,hf u hu]
    rw [show u*(x*(c*(a*b))) = x*(c*(u*(a*b))) by ring]
  · intro u hu x
    simp only [bind,triples,sum_product]
    refine sum_congr rfl fun c _ => ?_
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← grid_shift hm (grid_incl he hm hem hu)]
    refine sum_congr rfl fun b _ => ?_
    simp only [weight,freq,mul_assoc,hg u hu]
    rw [show u*(x*(c*(a*b))) = x*(c*(a*(u*b))) by ring]

theorem triple_sum {f g A : ℂ → ℝ} (hm : 0<m) :
    (∑ p ∈ triples m, weight f g p*A p.1) =
      (∑ x ∈ grid m, f x)*(∑ x ∈ grid m, g x)*(∑ x ∈ grid m,A x) := by
  simp only [triples,sum_product,weight]
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  conv_rhs => rw [← grid_shift hm hc f,← grid_shift hm hc g]
  simp only [sum_mul,mul_sum,mul_comm _ c]
  rw [sum_comm]

theorem double_bind {u r h : ℕ} {T : ℝ} (hm : 0<m) (hu : 0<u) (hr : 0<r)
    {W V : Trip → ℝ} {F : ℂ → ℝ}
    (hW : ∀ p ∈ triples m, 0 ≤ W p)
    (hV : ∀ p ∈ triples m, 0 ≤ V p)
    (h1 : ∀ A : ℂ → ℝ, Invariant u (bind m W A))
    (h2 : Invariant r (bind m V F))
    (hh : u.lcm r ∣ h) (hp : 0<h)
    (hF : ∀ x ∈ grid m, ∑ z ∈ grid h,F (x*z) ≤ (T:ℝ))
    (hF' : ∀ x : ℂ, 0 ≤ F x) :
    ((u.lcm r:ℕ):ℝ) * bind m W (bind m V F) 1 ≤
      (∑ p ∈ triples m,W p)*(∑ q ∈ triples m,V q)*T := by
  have hs := ((h1 _).lcm (bind_transport h2) hu hr).sum (Nat.lcm_pos hu hr)
  rw [← hs]
  conv_lhs => simp only [bind,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_mul,sum_mul]
  refine sum_le_sum fun p hp' => ?_
  rw [sum_comm]
  conv_rhs => rw [mul_sum,sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_sum,← mul_sum,mul_assoc (W p) (V q)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hV q hq)) (hW p hp')
  refine le_trans ?_ (hF _ (grid_mul hm (freq_mem hm hp') (freq_mem hm hq)))
  simp_rw [mul_assoc, mul_comm _ (freq p*freq q)]
  simp only [mul_assoc]
  exact sum_le_sum_of_subset_of_nonneg (grid_incl (Nat.lcm_pos hu hr) hp hh)
    (fun _ _ _ => hF' _)



end IndependentPowerAudit.Cube

end

end

/-! ## CubeSpectral -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

abbrev Idx := ℕ × ℕ
def idx (L : ℕ) := range L ×ˢ range L

theorem idx_card (L : ℕ) : (idx L).card = L^2 := by
  rw [idx,card_product,card_range,sq]

def step (d : ℤ) (i : ℕ) := d*i
def shift (d : ℤ) (p : Idx) := step d p.1 - step d p.2

variable {m L : ℕ} {d : ℤ}

theorem step_le (h : d.natAbs*L ≤ n) {i : ℕ} (hi : i ∈ range L) :
    step d i ∈ side n := by
  apply mem_Icc.mpr
  apply abs_le.mp
  have hr := (Nat.mul_le_mul_left d.natAbs (mem_range.mp hi).le).trans h
  rw [step,abs_mul,abs_of_nonneg (Int.natCast_nonneg i),← Int.natCast_natAbs]
  exact_mod_cast hr

theorem shift_le (h : d.natAbs*L ≤ n) {p : Idx} (hp : p ∈ idx L) :
    shift d p ∈ side n := by
  have hi := mem_range.mp (mem_product.mp hp).1
  have hj := mem_range.mp (mem_product.mp hp).2
  have hl : |(p.1:ℤ)-p.2| ≤ L := abs_le.mpr (by omega)
  apply mem_Icc.mpr
  apply abs_le.mp
  rw [shift,step,step,← mul_sub,abs_mul,← Int.natCast_natAbs]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℤ) ≤ d.natAbs)).trans ?_
  exact_mod_cast h

def kernel (L : ℕ) (d : ℤ) (z : ℂ) : ℝ :=
  ‖∑ i ∈ range L, z^(step d i)‖^2/(L:ℝ)^2

theorem kernel_nonneg (L : ℕ) (d : ℤ) (z : ℂ) : 0 ≤ kernel L d z := by
  unfold kernel
  positivity

theorem kernel_inv (hd : d ≠ 0) (L : ℕ) : Invariant d.natAbs (kernel L d) := by
  intro u hu x
  have hp : 0 < d.natAbs := by omega
  have he : u^d = 1 := by
    have h : u^(d.natAbs:ℤ) = 1 := by rw [zpow_natCast,(grid_mem hp).mp hu]
    by_cases h' : 0 ≤ d
    · rwa [Int.natCast_natAbs,abs_of_nonneg h'] at h
    · rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h')] at h
      rw [← neg_neg d,zpow_neg,h,inv_one]
  have ht (i : ℕ) : (u*x)^(step d i) = x^(step d i) := by
    rw [mul_zpow,step,zpow_mul,he,one_zpow,one_mul]
  simp only [kernel,ht]

theorem kernel_eval (hL : 0<L) (d : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ p ∈ idx L, z^(shift d p)) = (L:ℂ)^2 * (kernel L d z:ℂ) := by
  have hp : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [kernel,Complex.ofReal_div,Complex.ofReal_pow (L:ℝ),Complex.ofReal_natCast,
    mul_div_cancel₀ _ (pow_ne_zero 2 hp),← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,sum_mul,idx,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change z^(step d i-step d j) = _
  have h : z^(step d j)*conj (z^(step d j))=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hz]
    simp
  calc
    _ = z^(step d i-step d j)*(z^(step d j)*conj (z^(step d j))) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,← zpow_add₀ hz0,sub_add_cancel]

theorem kernel_sum (hm : 2*n<m) (hL : 0<L) (hd : d≠0) (hb : d.natAbs*L ≤ n) :
    (∑ z ∈ grid m, kernel L d z) = (m:ℝ)/L := by
  have hp : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [mul_sum]
  trans ∑ z ∈ grid m, ∑ p ∈ idx L, z^(shift d p)
  · exact sum_congr rfl fun z hz => (kernel_eval hL d (grid_unit (by omega) hz)).symm
  rw [sum_comm,idx,sum_product]
  trans ∑ _i ∈ range L, (m:ℂ)
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · simp [shift,grid_card (show 0<m by omega)]
    · intro j hj hne
      change (∑ z ∈ grid m,z^(step d i-step d j)) = (0:ℂ)
      rw [grid_ortho (by omega),ite_eq_right]
      intro h
      have ha := mem_Icc.mp (step_le hb hi)
      have hb' := mem_Icc.mp (step_le hb hj)
      have hz : step d i-step d j ≠ 0 := by
        intro he
        have : (i:ℤ) = j := mul_left_cancel₀ hd (sub_eq_zero.mp he)
        omega
      have hh := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr h)
      exact (abs_lt.mpr (by omega : -(m:ℤ) < step d i-step d j ∧ step d i-step d j < m)).not_ge hh
  · rw [sum_const,nsmul_eq_mul,card_range]
    field_simp

def tf (m n : ℕ) (f : ℤ → ℝ) (z : ℂ) :=
  conj ((∑ r ∈ side (2*n), (f r:ℂ)*z^r) / (m:ℂ))

theorem tf_inverse (hm : 10*n<m) {f : ℤ → ℝ} (hf : ∀ r ∉ side (2*n), f r = 0)
    {r : ℤ} (hr : r ∈ side (5*n)) : (∑ z ∈ grid m, tf m n f z*z^r) = f r := by
  have hpos : (m:ℂ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  simp only [tf,map_div₀,map_natCast,map_sum,map_mul,Complex.conj_ofReal,div_mul_eq_mul_div,
    ← sum_div,sum_mul]
  rw [div_eq_iff hpos,sum_comm]
  have h (u : ℤ) (hu : u ∈ side (2*n)) :
      (∑ z ∈ grid m, f u * conj (z^u) * z^r) =
        if r=u then (f r:ℂ)*m else 0 := by
    have hu' : u ∈ side (5*n) := by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
      exact mem_Icc.mpr (by omega)
    simp_rw [mul_assoc,mul_comm (conj (_^u)) _,← mul_sum]
    rw [window_ortho (by omega : 2*(5*n)<m) hr hu']
    split
    · rename_i h; rw [h]
    · rw [mul_zero]
  rw [sum_congr rfl h]
  by_cases h : r ∈ side (2*n)
  · simp [h]
  · simp [hf _ h]

theorem tf_budget (hm : 10*n<m) {f : ℤ → ℝ} (hf : ∀ r ∉ side (2*n), f r = 0)
    (hb : ∀ r, |f r| ≤ 1) : (∑ z ∈ grid m, ‖tf m n f z‖^2) ≤ 1 := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hs : (∑ z ∈ grid m, ‖tf m n f z‖^2) =
      (∑ r ∈ side (2*n), (f r)^2) / m := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_sum]
    have h (z : ℂ) : ((‖tf m n f z‖^2:ℝ):ℂ) =
        (∑ r ∈ side (2*n), (f r:ℂ)*(tf m n f z*z^r))/m := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      conv_lhs => rhs; rw [tf,starRingEnd_self_apply]
      rw [← mul_div_assoc,mul_sum]
      refine congrArg (·/(m:ℂ)) (sum_congr rfl fun r _ => ?_)
      ring
    simp_rw [h]
    rw [← sum_div,sum_comm]
    refine congrArg (·/(m:ℂ)) (sum_congr rfl fun r hr => ?_)
    have hr' : r ∈ side (5*n) := by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
      exact mem_Icc.mpr (by omega)
    rw [← mul_sum,tf_inverse hm hf hr',Complex.ofReal_pow,sq]
  rw [hs,div_le_iff₀ hpos,one_mul]
  calc
    _ ≤ ∑ _ ∈ side (2*n), (1:ℝ) := sum_le_sum fun r _ => by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb r) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,side_card]
      exact_mod_cast (show 2*(2*n)+1 ≤ m by omega)


end IndependentPowerAudit.Cube

end

end

/-! ## CubeWeight -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {m d e : ℕ} {S : ℝ}

def Layer (m d : ℕ) (S : ℝ) (X : Trip → ℝ) : Prop :=
  0 < d ∧ ∃ A B : Trip → ℝ, (∀ p ∈ triples m, X p^2=A p*B p) ∧
    (∀ p ∈ triples m, 0 ≤ A p) ∧ (∀ p ∈ triples m, 0 ≤ B p) ∧
    (d:ℝ)*(∑ p ∈ triples m, A p) ≤ S^2 ∧ (∑ p ∈ triples m, B p) ≤ S^2 ∧
    ∀ F : ℂ → ℝ, Invariant d (bind m B F)

def layerWeight (f g U : ℂ → ℝ) (p : Trip) :=
  weight f g p * U p.1 * U p.2.1 * U p.2.2

theorem primary_part (hm : 0 < m) (hd : 0 < d) (he : 0 < e)
    (hdm : d ∣ m) (hem : e ∣ m) {f g U : ℂ → ℝ}
    (hf : Invariant d f) (hg : Invariant e g)
    (hf' : ∀ z, 0 ≤ f z) (hg' : ∀ z, 0 ≤ g z)
    (hsf : (∑ z ∈ grid m, f z) = S) (hsg : (∑ z ∈ grid m, g z) = S)
    (hu : (∑ z ∈ grid m, U z^2) ≤ 1) :
    ((d.lcm e:ℕ):ℝ) * (∑ p ∈ triples m, weight f g p * (U p.2.1)^2 * (U p.2.2)^2) ≤ S^2 := by
  have h (a : ℂ) (ha : a ∈ grid m) (b : ℂ) (hb : b ∈ grid m) :
      ((d.lcm e:ℕ):ℝ)*(∑ c ∈ grid m, f (a*c)*g (b*c)) ≤ S^2 := by
    have hf0 : Invariant d (fun x => f (a*x)) := fun z hz x => by
      change f (a*(z*x)) = f (a*x)
      rw [mul_left_comm a z x, hf z hz]
    have hg0 : Invariant e (fun x => g (b*x)) := fun z hz x => by
      change g (b*(z*x)) = g (b*x)
      rw [mul_left_comm b z x, hg z hz]
    have h := periodic_product hm hd he hdm hem hf0 hg0
      (fun _ _ => hf' _) (fun _ _ => hg' _)
    rw [grid_shift hm ha,grid_shift hm hb,hsf,hsg,← sq] at h
    exact h
  simp only [triples,sum_product,weight]
  rw [sum_comm]
  rw [mul_sum]
  have h2 : (∑ z ∈ grid m, U z^2) * (∑ z ∈ grid m, U z^2) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hu hu (by positivity) zero_le_one
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg S) h2)
  conv_rhs => rw [sum_mul,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [sum_comm,mul_sum]
  conv_rhs => rw [mul_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  simp only [← sum_mul]
  have h' := mul_le_mul_of_nonneg_right (h a ha b hb) (mul_nonneg (sq_nonneg (U a)) (sq_nonneg (U b)))
  linarith only [h']

theorem layer_of_ker (hm : 0 < m) (hd : 0 < d) (he : 0 < e)
    (hdm : d ∣ m) (hem : e ∣ m) {f g U : ℂ → ℝ}
    (hf : Invariant d f) (hg : Invariant e g)
    (hf' : ∀ z, 0 ≤ f z) (hg' : ∀ z, 0 ≤ g z)
    (hsf : (∑ z ∈ grid m, f z) = S) (hsg : (∑ z ∈ grid m, g z) = S)
    (hu : (∑ z ∈ grid m, U z^2) ≤ 1) :
    Layer m (d.lcm e) S (layerWeight f g U) := by
  refine ⟨Nat.lcm_pos hd he, fun p => weight f g p * (U p.2.1)^2 * (U p.2.2)^2,
     fun p => weight f g p * (U p.1)^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    unfold layerWeight
    ring
  · intro p _
    exact mul_nonneg (mul_nonneg (mul_nonneg (hf' _) (hg' _)) (sq_nonneg _)) (sq_nonneg _)
  · intro p _
    exact mul_nonneg (mul_nonneg (hf' _) (hg' _)) (sq_nonneg _)
  · exact primary_part hm hd he hdm hem hf hg hf' hg' hsf hsg hu
  · rw [triple_sum (A:=fun z => U z^2) hm,hsf,hsg,← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) hu
  · exact bind_invariant hm hd he hdm hem hf hg (fun z => U z^2)

def pairTotal (m : ℕ) (X Y : Trip → ℝ) (F : ℂ → ℝ) :=
  ∑ p ∈ triples m, ∑ q ∈ triples m,
      X p * Y q * F (freq p*freq q)

theorem weighted_cs {X Y A B C D : Trip → ℝ}
    (hX : ∀ p ∈ triples m, X p ^ 2 = A p * B p)
    (hY : ∀ p ∈ triples m, Y p ^ 2 = C p * D p)
    (hA : ∀ p ∈ triples m, 0 ≤ A p) (hB : ∀ p ∈ triples m, 0 ≤ B p)
    (hC : ∀ p ∈ triples m, 0 ≤ C p) (hD : ∀ p ∈ triples m, 0 ≤ D p) (F : ℂ → ℝ) :
    (pairTotal m X Y F)^2 ≤
      (∑ p ∈ triples m,A p)*(∑ q ∈ triples m,C q)*bind m B (bind m D (fun z => F z^2)) 1 := by
  let s := triples m ×ˢ triples m
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun t => X t.1 * Y t.2 * F (freq t.1*freq t.2))
    (f := fun t => A t.1*C t.2)
    (g := fun t => B t.1*(D t.2*F (freq t.1*freq t.2)^2))
    (fun _ ht => mul_nonneg (hA _ (mem_product.mp ht).1) (hC _ (mem_product.mp ht).2))
    (fun _ ht => mul_nonneg (hB _ (mem_product.mp ht).1)
      (mul_nonneg (hD _ (mem_product.mp ht).2) (sq_nonneg _))) (by
        intro t ht
        rw [mul_pow,mul_pow,hX _ (mem_product.mp ht).1,hY _ (mem_product.mp ht).2]
        exact le_of_eq (by ring))
  simp only [s,sum_product,← mul_sum,← sum_mul] at h
  simpa only [pairTotal,bind,one_mul,← mul_sum] using h

theorem layer_pair {X Y : Trip → ℝ} {F : ℂ → ℝ} {h : ℕ} {T : ℝ}
    (hm : 0 < m) (hX : Layer m d S X) (hY : Layer m e S Y)
    (hh : d.lcm e ∣ h) (hp : 0<h)
    (hF : ∀ x ∈ grid m, ∑ z ∈ grid h,F (x*z)^2 ≤ T)
    (hT : 0 ≤ T) :
    (d:ℝ)*e*((d.lcm e:ℕ):ℝ) * (pairTotal m X Y F)^2 ≤ S^8*T := by
  obtain ⟨hd,A,B,hx,hA,hB,ha,hb,hB'⟩ := hX
  obtain ⟨he,C,D,hy,hC,hD,hc,hd',hD'⟩ := hY
  have hs := weighted_cs hx hy hA hB hC hD F
  have hu := double_bind hm hd he hB hD hB' (hD' (fun z => F z^2))
    hh hp hF (fun _ => sq_nonneg _)
  have h₁ := mul_le_mul ha hc
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg hC)) (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hb hd' (sum_nonneg hD) (sq_nonneg _)) hT
  have hb0 := mul_nonneg (Nat.cast_nonneg (d.lcm e) : 0 ≤ ((d.lcm e:ℕ):ℝ))
    (show 0 ≤ bind m B (bind m D (fun z => F z^2)) 1 from
      sum_nonneg fun p hp' => mul_nonneg (hB p hp')
        (sum_nonneg fun q hq => mul_nonneg (hD q hq) (sq_nonneg _)))
  have h₃ := mul_le_mul h₁ (hu.trans h₂) hb0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ (d:ℝ)*e*((d.lcm e:ℕ):ℝ))).trans ?_
  linarith only [h₃]



end IndependentPowerAudit.Cube

end

end

/-! ## CubeOperator -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {m L : ℕ} {d e : ℤ}

def op (L : ℕ) (d e : ℤ) (g : ℤ → ℝ) (x : ℤ) : ℝ :=
  mean (idx L) (fun i => mean (idx L) fun j =>
    g (x+shift d i) * g (x+shift e j) * g (x+shift d i+shift e j))

theorem op_abs (L : ℕ) (d e : ℤ) {g : ℤ → ℝ} (hg : ∀ x, |g x| ≤ 1) (x : ℤ) :
    |op L d e g x| ≤ 1 := by
  refine (abs_mean_le _ _).trans (mean_bound zero_le_one ?_)
  intro i _
  refine (abs_mean_le _ _).trans (mean_bound zero_le_one ?_)
  intro j _
  simp only [abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hg _)).trans
    ((mul_le_of_le_one_right (by positivity) (hg _)).trans (hg _))

def U (m n : ℕ) (g : ℤ → ℝ) (p : Trip) :=
  tf m n g p.1 * tf m n g p.2.1 * tf m n g p.2.2

def coef (m n L : ℕ) (g : ℤ → ℝ) (d e : ℤ) (p : Trip) :=
  U m n g p * (kernel L d (p.2.1*p.1):ℂ) * (kernel L e (p.2.2*p.1):ℂ)

theorem coef_layer (hm : 10*n<m) (hL : 0<L) (hd : d≠0) (he : e≠0)
    (hdm : d.natAbs ∣ m) (hem : e.natAbs ∣ m)
    (hdb : d.natAbs*L ≤ n) (heb : e.natAbs*L ≤ n)
    {g : ℤ → ℝ} (hg : ∀ r ∉ side (2*n), g r = 0) (hb : ∀ r, |g r| ≤ 1) :
    Layer m (d.natAbs.lcm e.natAbs) ((m:ℝ)/L)
      (fun p => ‖coef m n L g d e p‖) := by
  have heq : (fun p => ‖coef m n L g d e p‖) =
      layerWeight (kernel L d) (kernel L e) (fun z => ‖tf m n g z‖) := by
    funext p
    simp only [coef,U,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (kernel_nonneg _ _ _),layerWeight,weight]
    ring
  rw [heq]
  exact layer_of_ker (by omega) (by omega) (by omega) hdm hem
    (kernel_inv hd L) (kernel_inv he L) (kernel_nonneg _ _) (kernel_nonneg _ _)
    (kernel_sum (by omega : 2*n<m) hL hd hdb) (kernel_sum (by omega : 2*n<m) hL he heb)
    (tf_budget hm hg hb)

theorem translated_product (hm : 10*n<m) {g : ℤ → ℝ}
    (hg : ∀ r ∉ side (2*n), g r = 0) {x a b : ℤ}
    (hx : x ∈ side (3*n)) (ha : a ∈ side n) (hb : b ∈ side n) :
    ((g (x+a)*g (x+b)*g (x+a+b):ℝ):ℂ) =
      ∑ p ∈ triples m, U m n g p * freq p ^ x *
        (p.2.1*p.1)^a * (p.2.2*p.1)^b := by
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  have h1 : x+a ∈ side (5*n) := mem_Icc.mpr (by omega)
  have h2 : x+b ∈ side (5*n) := mem_Icc.mpr (by omega)
  have h3 : x+a+b ∈ side (5*n) := mem_Icc.mpr (by omega)
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← tf_inverse hm hg h1,
    ← tf_inverse hm hg h2,← tf_inverse hm hg h3]
  rw [mul_comm _ (∑ z ∈ grid m,tf m n g z*z^(x+a+b)),sum_mul]
  simp only [triples,sum_product]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hp : 0<m := by omega
  simp only [U,freq,mul_zpow,zpow_add₀ (grid_ne hp hz),
    zpow_add₀ (grid_ne hp hy),zpow_add₀ (grid_ne hp ht)]
  ring

theorem op_expansion (hm : 10*n<m) (hL : 0<L) (hdb : d.natAbs*L ≤ n)
    (heb : e.natAbs*L ≤ n) {g : ℤ → ℝ} (hg : ∀ r ∉ side (2*n), g r = 0)
    {x : ℤ} (hx : x ∈ side (3*n)) :
    (op L d e g x:ℂ) = ∑ p ∈ triples m, coef m n L g d e p * freq p ^ x := by
  have hp : 0<m := by omega
  let F (i j : Idx) (p : Trip) := U m n g p * freq p ^ x *
      (p.2.1*p.1)^(shift d i) * (p.2.2*p.1)^(shift e j)
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [op,mean,← sum_div,idx_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_pow,Nat.cast_pow]
  rw [div_eq_iff (pow_ne_zero 2 hL'),div_eq_iff (pow_ne_zero 2 hL')]
  trans ∑ i ∈ idx L, ∑ j ∈ idx L, ∑ p ∈ triples m, F i j p
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact translated_product hm hg hx (shift_le hdb hi) (shift_le heb hj)
  simp_rw [sum_comm (s:=idx L) (t:=triples m)]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun p hp' => ?_
  obtain ⟨hc,ha,hb⟩ := (triple_mem p).mp hp'
  unfold F coef
  simp only [← mul_sum,← sum_mul]
  rw [kernel_eval hL d (grid_unit hp (grid_mul hp ha hc)),
    kernel_eval hL e (grid_unit hp (grid_mul hp hb hc))]
  ring

def diff (w : ℤ → ℝ) (s x : ℤ) := w x * w (x+s)

theorem diff_support {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0)
    (s : ℤ) (r : ℤ) (hr : r ∉ side (2*n)) : diff w s r = 0 := by
  rw [diff,hw _ hr,zero_mul]

theorem diff_abs {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1) (s r : ℤ) :
    |diff w s r| ≤ 1 := by
  rw [diff,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hw _)

def ext (L : ℕ) (w : ℤ → ℝ) (d e s x : ℤ) :=
  w (x+s)*op L d e (diff w s) x

def coupled (n L : ℕ) (w : ℤ → ℝ) (d e d' e' s t : ℤ) :=
  (∑ x ∈ side (3*n), ext L w d e s x * ext L w d' e' t x) / (n:ℝ)

theorem ext_abs (L : ℕ) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1) (d e s x : ℤ) :
    |ext L w d e s x| ≤ 1 := by
  rw [ext,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (op_abs _ _ _ (diff_abs hw s) x)).trans (hw _)

theorem coupled_abs (hn : 0<n) (L : ℕ) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (d e d' e' s t : ℤ) : |coupled n L w d e d' e' s t| ≤ 7 := by
  rw [coupled,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ side (3*n), (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ext_abs _ hw _ _ _ _)).trans (ext_abs _ hw _ _ _ _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,side_card]
      exact_mod_cast (show 2*(3*n)+1 ≤ 7*n by omega)

theorem shift_pair {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0) {t : ℤ}
    (ht : t ∈ side n) (L : ℕ) (d e d' e' s : ℤ) :
    coupled n L w d e d' e' s t =
      (∑ r ∈ side (2*n), diff w (s-t) r * op L d e (diff w s) (r-t) *
        op L d' e' (diff w t) (r-t)) / n := by
  let F (r : ℤ) := diff w (s-t) r * op L d e (diff w s) (r-t) *
        op L d' e' (diff w t) (r-t)
  have h (r : ℤ) (hr : F r ≠ 0) : r ∈ side (2*n) ∧ r-t ∈ side (3*n) := by
    have h0 : r ∈ side (2*n) := by
      by_contra hh
      exact hr (by simp [F,diff,hw _ hh])
    have h1 := mem_Icc.mp h0
    have h2 := mem_Icc.mp ht
    exact ⟨h0,mem_Icc.mpr (by omega)⟩
  unfold coupled
  change _ = (∑ r ∈ side (2*n),F r) / (n:ℝ)
  rw [← sum_translate (side (3*n)) (side (2*n)) F t h]
  refine congrArg (·/(n:ℝ)) (sum_congr rfl fun x _ => ?_)
  simp only [ext,F,diff,add_sub_cancel_right,show x+t+(s-t) = x+s by omega]
  ring


end IndependentPowerAudit.Cube

end

end

/-! ## CubePair -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {m L : ℕ} {d e : ℤ}
theorem pair_bound (hm : 10*n<m) (hL : 0<L) {d e d' e' : ℤ}
    (hd : d.natAbs*L ≤ n) (he : e.natAbs*L ≤ n)
    (hd' : d'.natAbs*L ≤ n) (he' : e'.natAbs*L ≤ n)
    {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0)
    {t : ℤ} (ht : t ∈ side n) (s : ℤ) :
    |coupled n L w d e d' e' s t| ≤
      pairTotal m (fun p => ‖coef m n L (diff w s) d e p‖)
        (fun p => ‖coef m n L (diff w t) d' e' p‖)
        (fun z => ‖Packet.ft n (delta w (s-t)) z‖) := by
  let A := coef m n L (diff w s) d e
  let B := coef m n L (diff w t) d' e'
  let F := delta w (s-t)
  have h : (coupled n L w d e d' e' s t:ℂ) =
      ∑ p ∈ triples m, ∑ q ∈ triples m, A p*B q*
        ((freq p*freq q)^(-t)*Packet.ft n F (freq p*freq q)) := by
    rw [shift_pair hw ht,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
    trans (∑ r ∈ side (2*n), ∑ p ∈ triples m, ∑ q ∈ triples m,
      F r*(A p*freq p^(r-t))*(B q*freq q^(r-t))) / (n:ℂ)
    · refine congrArg (·/(n:ℂ)) (sum_congr rfl fun r hr => ?_)
      have h₁ := mem_Icc.mp hr
      have h₂ := mem_Icc.mp ht
      have hx : r-t ∈ side (3*n) := mem_Icc.mpr (by omega)
      rw [Complex.ofReal_mul,Complex.ofReal_mul,
        op_expansion hm hL hd he (diff_support hw s) hx,
        op_expansion hm hL hd' he' (diff_support hw t) hx]
      conv_lhs => lhs; rw [mul_sum]
      rw [sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      rfl
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun q hq => ?_
    have hm' : 0<m := by omega
    have hpq := grid_mul hm' (freq_mem hm' hp) (freq_mem hm' hq)
    rw [Packet.ft,← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
    refine congrArg (·/(n:ℂ)) (sum_congr rfl fun r _ => ?_)
    rw [sub_eq_add_neg,zpow_add₀ (grid_ne hm' (freq_mem hm' hp)),
      zpow_add₀ (grid_ne hm' (freq_mem hm' hq)),mul_zpow,mul_zpow]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,h]
  refine (norm_sum_le _ _).trans ?_
  unfold pairTotal
  refine sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro q hq
  have hm' : 0<m := by omega
  have hpq := grid_mul hm' (freq_mem hm' hp) (freq_mem hm' hq)
  have hab : ‖(freq p*freq q)^(-t)‖ = 1 := by
    rw [norm_zpow, grid_unit hm' hpq,one_zpow]
  simp only [A,B,F,norm_mul,hab,one_mul]
  exact le_rfl


theorem unit_max (m : ℕ) (F : ℂ → ℝ) :
    ∃ x : ℂ, ‖x‖=1 ∧ ∀ y ∈ grid m, F y ≤ F x := by
  by_cases h : 0<m
  · obtain ⟨x,hx,hl⟩ := exists_max_image (grid m) F ⟨1,grid_one h⟩
    exact ⟨x,grid_unit h hx,hl⟩
  · have h0 : m=0 := by omega
    subst m
    exact ⟨1,norm_one,fun y hy => by simp [grid] at hy⟩

def peak (m n k : ℕ) (w : ℤ → ℂ) := Classical.choose (unit_max m (Packet.energy n w k))

theorem peak_unit (m n k : ℕ) (w : ℤ → ℂ) : ‖peak m n k w‖=1 :=
  (Classical.choose_spec (unit_max m (Packet.energy n w k))).1

theorem paired_packet (hm : 10*n<m) (hL : 0<L) {d e d' e' : ℤ}
    (hd : d.natAbs*L ≤ n) (he : e.natAbs*L ≤ n)
    (hd' : d'.natAbs*L ≤ n) (he' : e'.natAbs*L ≤ n)
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hd0' : d' ≠ 0) (he0' : e' ≠ 0)
    {k : ℕ} (hk : k=(d.natAbs*e.natAbs)*(d'.natAbs*e'.natAbs)) (hkm : k ∣ m)
    {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0) (hb : ∀ r, |w r| ≤ 1)
    {t : ℤ} (ht : t ∈ side n) (s : ℤ) :
    let x := peak m n k (delta w (s-t))
    let D := d.natAbs.lcm e.natAbs
    let D' := d'.natAbs.lcm e'.natAbs
    (D:ℝ)*D'*((D.lcm D':ℕ):ℝ) * (coupled n L w d e d' e' s t)^2 ≤
      ((m:ℝ)/L)^8 * Packet.energy n (delta w (s-t)) k x := by
  intro x D D'
  have hd1 : 0 < d.natAbs := by omega
  have he1 : 0 < e.natAbs := by omega
  have hd2 : 0 < d'.natAbs := by omega
  have he2 : 0 < e'.natAbs := by omega
  have hp : 0<k := by rw [hk]; positivity
  have h1 : d.natAbs*e.natAbs ∣ k := hk ▸ dvd_mul_right _ _
  have h2 : d'.natAbs*e'.natAbs ∣ k := hk ▸ dvd_mul_left _ _
  have h3 : d.natAbs ∣ m := dvd_trans (dvd_mul_right _ _) (dvd_trans h1 hkm)
  have h4 : e.natAbs ∣ m := dvd_trans (dvd_mul_left _ _) (dvd_trans h1 hkm)
  have h5 : d'.natAbs ∣ m := dvd_trans (dvd_mul_right _ _) (dvd_trans h2 hkm)
  have h6 : e'.natAbs ∣ m := dvd_trans (dvd_mul_left _ _) (dvd_trans h2 hkm)
  have hXX := coef_layer hm hL hd0 he0 h3 h4 hd he (diff_support hw s) (diff_abs hb s)
  have hYY := coef_layer hm hL hd0' he0' h5 h6 hd' he' (diff_support hw t) (diff_abs hb t)
  have hdd : D.lcm D' ∣ k :=
    Nat.lcm_dvd (dvd_trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) h1)
      (dvd_trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) h2)
  have hF : ∀ z ∈ grid m, Packet.energy n (delta w (s-t)) k z ≤
      Packet.energy n (delta w (s-t)) k x :=
    (Classical.choose_spec (unit_max m (Packet.energy n (delta w (s-t)) k))).2
  have hT : 0 ≤ Packet.energy n (delta w (s-t)) k x := sum_nonneg fun _ _ => sq_nonneg _
  rw [← sq_abs]
  have hs := pair_bound hm hL hd he hd' he' hw ht s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2) (by positivity :
      0 ≤ (D:ℝ)*D'*((D.lcm D':ℕ):ℝ))).trans ?_
  exact layer_pair (by omega) hXX hYY hdd hp hF hT


end IndependentPowerAudit.Cube

end

end

/-! ## CubeBox -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {α β γ : Type}

def tri (s : Finset α) (t : Finset β) (u : Finset γ) (H : α → β → γ → ℝ) :=
  mean s fun a => mean t fun b => mean u fun c => H a b c

def pairStep (F : α → β → γ → ℝ) (b : β) (c : γ) (p : α × α) :=
  F p.1 b c * F p.2 b c

theorem tri_step (s : Finset α) (t : Finset β) (u : Finset γ)
    (A : β → γ → ℝ) (F : α → β → γ → ℝ)
    (h : ∀ b ∈ t, ∀ c ∈ u, |A b c| ≤ 1) :
    (tri s t u fun a b c => A b c * F a b c)^2 ≤
      tri t u (s ×ˢ s) (pairStep F) := by
  unfold tri
  rw [mean_comm s t]
  refine (mean_sq_le _ _).trans (mean_le ?_)
  intro b hb
  rw [mean_comm s u]
  refine (mean_sq_le _ _).trans (mean_le ?_)
  intro c hc
  rw [mean_mul_left,mul_pow]
  have ht : (A b c)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h b hb c hc) 2
  refine (mul_le_of_le_one_left (sq_nonneg _) ht).trans ?_
  rw [mean_pair]
  exact le_rfl

def boxAverage (s : Finset α) (t : Finset β) (u : Finset γ) (F : α → β → γ → ℝ) :=
  tri (s ×ˢ s) (t ×ˢ t) (u ×ˢ u) (pairStep (pairStep (pairStep F)))

theorem box_inequality (s : Finset α) (t : Finset β) (u : Finset γ)
    (A : β → γ → ℝ) (B : α → γ → ℝ) (C : α → β → ℝ) (F : α → β → γ → ℝ)
    (ha : ∀ b ∈ t, ∀ c ∈ u, |A b c| ≤ 1)
    (hb : ∀ a ∈ s, ∀ c ∈ u, |B a c| ≤ 1)
    (hc : ∀ a ∈ s, ∀ b ∈ t, |C a b| ≤ 1) :
    (tri s t u fun a b c => A b c * B a c * C a b * F a b c)^8 ≤ boxAverage s t u F := by
  let B' (c : γ) (i : α × α) := B i.1 c * B i.2 c
  let C' (i : α × α) (b : β) := C i.1 b * C i.2 b
  let C'' (i : α × α) (j : β × β) := C' i j.1 * C' i j.2
  have hb' (c : γ) (hc' : c ∈ u) (i : α × α) (hi : i ∈ s ×ˢ s) : |B' c i| ≤ 1 := by
    simp only [B',abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ (mem_product.mp hi).2 _ hc')).trans
      (hb _ (mem_product.mp hi).1 _ hc')
  have hc' (i : α × α) (hi : i ∈ s ×ˢ s) (b : β) (hb' : b ∈ t) : |C' i b| ≤ 1 := by
    simp only [C',abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc _ (mem_product.mp hi).2 _ hb')).trans
      (hc _ (mem_product.mp hi).1 _ hb')
  have hc'' (i : α × α) (hi : i ∈ s ×ˢ s) (j : β × β) (hj : j ∈ t ×ˢ t) :
      |C'' i j| ≤ 1 := by
    simp only [C'',abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc' _ hi _ (mem_product.mp hj).2)).trans
      (hc' _ hi _ (mem_product.mp hj).1)
  let F₁ (a : α) (b : β) (c : γ) := B a c*(C a b*F a b c)
  let F₂ (b : β) (c : γ) (i : α × α) := C' i b * pairStep F b c i
  have h₁ : pairStep F₁ = (fun b c i => B' c i*F₂ b c i) := by
    funext b c i
    simp only [F₁,F₂,B',C',pairStep]
    ring
  have h₂ : pairStep F₂ = (fun c i j => C'' i j*pairStep (pairStep F) c i j) := by
    funext c i j
    simp only [F₂,C'',pairStep]
    ring
  have h₃ := tri_step s t u A F₁ ha
  have h₄ := tri_step t u (s ×ˢ s) B' F₂ hb'
  have h₅ := tri_step u (s ×ˢ s) (t ×ˢ t) C'' (pairStep (pairStep F)) hc''
  rw [h₁] at h₃
  rw [h₂] at h₄
  have h₆ := (pow_le_pow_left₀ (sq_nonneg _) h₃ 2).trans h₄
  have h₇ := (pow_le_pow_left₀ (sq_nonneg _) h₆ 2).trans h₅
  simpa only [F₁,mul_assoc,← pow_mul,show (2:ℕ)*(2*2)=8 by decide,boxAverage] using h₇

theorem box_nonneg (s : Finset α) (t : Finset β) (u : Finset γ) (F : α → β → γ → ℝ) :
    0 ≤ boxAverage s t u F := by
  exact le_trans (by positivity) (box_inequality s t u (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 1) F (by simp) (by simp) (by simp))


end IndependentPowerAudit.Cube

end

end

/-! ## CubeGeom -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {z : Pair}

def R (z : Pair) := z.1^2-z.2^2
def D (z : Pair) := 2*z.1*z.2
def E (z : Pair) := z.1^2+z.2^2

theorem absR (z : Pair) : (R z).natAbs = Packet.detDiff z := rfl
theorem absD (z : Pair) : (D z).natAbs = Packet.detProd z := rfl
theorem absE (z : Pair) : (E z).natAbs = modulus z := by
  unfold E
  rw [← modulus_int,Int.natAbs_natCast]

structure Fits (n L : ℕ) : Prop where
  hn : 0<n
  hk : 8 ≤ K n
  hl : 0<L
  upper : 100*(K n)^2*L ≤ n

theorem Fits.hp (h : Fits n L) : 0 < K n := by linarith [h.hk]

theorem Fits.hρ (h : Fits n L) : K n ≤ radius n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.hn) (by norm_num)

theorem Fits.kL (h : Fits n L) : 100*K n*L ≤ radius n := by
  apply le_of_mul_le_mul_left _ h.hp
  rw [scale_product n h.hn]
  linarith only [h.upper]

theorem Fits.short (h : Fits n L) (hz : z ∈ slopes n) : modulus z * L ≤ n/2 := by
  have hl := mul_le_mul_of_nonneg_right (slope_bounds hz).2.2.le (Nat.cast_nonneg L : (0:ℝ) ≤ L)
  have h₂ : (2:ℝ)*((modulus z:ℝ)*L) ≤ n := by
    linarith only [hl,h.upper,show 0 ≤ K n^2*L by positivity]
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by
    rw [mul_comm]
    exact_mod_cast h₂)

theorem Fits.shortR (h : Fits n L) (hz : z ∈ slopes n) : (R z).natAbs * L ≤ n/2 :=
  (Nat.mul_le_mul_right L (Packet.detDiff_le z)).trans (h.short hz)

theorem Fits.shortD (h : Fits n L) (hz : z ∈ slopes n) : (D z).natAbs * L ≤ n :=
  (Nat.mul_le_mul_right L (Packet.detProd_le z)).trans ((h.short hz).trans (Nat.div_le_self _ _))

theorem Fits.shortE (h : Fits n L) (hz : z ∈ slopes n) : (E z).natAbs * L ≤ n := by
  rw [absE]
  exact (h.short hz).trans (Nat.div_le_self _ _)

theorem slope_sides (hz : z ∈ slopes n) :
    |(z.1:ℝ)| ≤ 2*K n ∧ |(z.2:ℝ)| ≤ 2*K n := by
  have hh := (slope_bounds hz).2.2
  rw [modulus_real,lengthSq] at hh
  constructor
  · apply le_of_sq_le_sq _ (by unfold K; positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (z.2:ℝ)]
  · apply le_of_sq_le_sq _ (by unfold K; positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (z.1:ℝ)]

def move (z : Pair) (a b c : ℕ) : Pair :=
  (-z.2*(a:ℤ)+z.1*b+z.2*c, z.1*(a:ℤ)+z.2*b+z.1*c)

theorem move_length {a b c : ℕ} (hf : Fits n L) (hz : z ∈ slopes n)
    (ha : a ∈ range L) (hb : b ∈ range L) (hc : c ∈ range L) :
    lengthSq (move z a b c) ≤ (radius n)^2 / 4 := by
  have h (x : ℤ) (hx : |(x:ℝ)| ≤ 2*K n) (j : ℕ) (hj : j ∈ range L) :
      |(x:ℝ)*(j:ℝ)| ≤ 2*K n*L := by
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul hx (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)
      ((abs_nonneg _).trans hx)
  obtain ⟨hk,hj⟩ := slope_sides hz
  have h1 : |((move z a b c).1:ℝ)| ≤ radius n / 4 := by
    simp only [move]
    push_cast
    rw [neg_mul]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    linarith only [h _ hj a ha,h _ hk b hb,h _ hj c hc,hf.kL,
      show 0 ≤ K n*L from mul_nonneg hf.hp.le (Nat.cast_nonneg _)]
  have h2 : |((move z a b c).2:ℝ)| ≤ radius n / 4 := by
    simp only [move]
    push_cast
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [h _ hk a ha,h _ hj b hb,h _ hk c hc,hf.kL,
      show 0 ≤ K n*L from mul_nonneg hf.hp.le (Nat.cast_nonneg _)]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3 h4
  unfold lengthSq
  nlinarith only [h3,h4,sq_nonneg (radius n)]

/- The sample average is unchanged under each translate used in the box argument. -/
def row (a f c : Vec n) (w : ℤ → ℝ) (z l : Pair) :=
  value a (label z l).x * value f (label z l).y * value c (label z l).u * w (label z l).v

theorem row_length (hf : Fits n L) (hz : z ∈ slopes n)
    {a f c : Vec n} {w : ℤ → ℝ} {l : Pair} (h : row a f c w z l ≠ 0) :
    lengthSq l ≤ 2*(radius n)^2 := by
  have hv (v : Vec n) (x : ℤ) (hx : value v x ≠ 0) : (x:ℝ)^2 ≤ (n:ℝ)^2 := by
    obtain ⟨h1,h2⟩ := (support_or_zero v x).resolve_left hx
    exact pow_le_pow_left₀ (by exact_mod_cast h1.le) (by exact_mod_cast h2) _
  have hx := hv a (label z l).x (by intro he; simp [row,he] at h)
  have hy := hv f (label z l).y (by intro he; simp [row,he] at h)
  have hlo := (slope_bounds hz).2.1
  rw [modulus_real] at hlo
  have hl : 0 ≤ lengthSq l := by unfold lengthSq; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hf.hp)
  have hmul : K n^2 * (2*radius n^2) = 2*(n:ℝ)^2 := by
    rw [show K n^2 * (2*radius n^2) = 2*(K n*radius n)^2 by ring, scale_product n hf.hn]
  rw [hmul]
  linarith only [hx,hy,image_norm z l,mul_le_mul_of_nonneg_right hlo hl]

theorem lift_of_length {l : Pair} (h : lengthSq l ≤ (2*radius n)^2) : l ∈ lifts n := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h⟩
  · exact side_mem ((le_add_of_nonneg_right (sq_nonneg _)).trans h) (by unfold radius; positivity)
  · exact side_mem ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (by unfold radius; positivity)

theorem translate_row (hf : Fits n L) (hz : z ∈ slopes n)
    (a f c : Vec n) (w : ℤ → ℝ) {i j k : ℕ}
    (hi : i ∈ range L) (hj : j ∈ range L) (hk : k ∈ range L) :
    mean (lifts n) (fun l => row a f c w z (l+move z i j k)) =
      mean (lifts n) (row a f c w z) := by
  unfold mean
  congr 1
  apply sum_translate
  intro l hl
  have h1 := row_length hf hz hl
  have h2 := move_length hf hz hi hj hk
  set m := move z i j k
  constructor
  · apply lift_of_length
    linarith only [h1,sq_nonneg (radius n)]
  · apply lift_of_length
    simp only [lengthSq,Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at h1 h2 ⊢
    linarith only [h1,h2,sq_nonneg ((l.1:ℝ)+2*m.1),sq_nonneg ((l.2:ℝ)+2*m.2),
      sq_nonneg (radius n)]

theorem many_lifts' (n : ℕ) : radius n ^2 ≤ ((lifts n).card:ℝ) := by
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n),show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  exact (pow_le_pow_left₀ (by unfold radius; positivity) hw _).trans (many_lifts n)

theorem v_bound (hf : Fits n L) (hz : z ∈ slopes n) {l : Pair} (hl : l ∈ lifts n) :
    (label z l).v ∈ side (8*n) := by
  obtain ⟨hk,hj⟩ := slope_sides hz
  obtain ⟨hh,hb⟩ := sublift_square (Subset.refl (lifts n)) l hl
  have h : |((label z l).v:ℝ)| ≤ 8*n := by
    simp only [label,Label.v,Int.cast_add,Int.cast_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hk hb (abs_nonneg _) ((abs_nonneg _).trans hk))
      (mul_le_mul hj hh (abs_nonneg _) ((abs_nonneg _).trans hj))).trans ?_
    linarith only [scale_product n hf.hn]
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h))

theorem v_fiber (hf : Fits n L) (hz : z ∈ slopes n) (r : ℤ) :
    (((lifts n).filter fun l => (label z l).v = r).card:ℝ) ≤
      17*((lifts n).card:ℝ)/n := by
  classical
  let t := (lifts n).filter fun l => (label z l).v = r
  let A := 8*radius n / K n
  have hp := hf.hp
  have hρ := hf.hρ
  have hA : 0 ≤ A := by unfold A; exact div_nonneg (by linarith) hp.le
  have hbig (k : ℤ) (hk : K n ≤ 2*|(k:ℝ)|) :
      k ≠ 0 ∧ (2:ℝ)*(2*radius n) ≤ |(k:ℝ)| * A := by
    constructor
    · rintro rfl
      simp at hk
      linarith
    · unfold A
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hk (hp.le.trans hρ)]
  have hsq (p : Pair) (hp : p ∈ t) := sublift_square (Subset.refl (lifts n)) p (mem_filter.mp hp).1
  have hg := (mem_filter.mp hz).2.2.1
  have hcost : (t.card:ℝ) ≤ 2*A+1 := by
    by_cases hk : K n ≤ 2*|(z.1:ℝ)|
    · obtain ⟨hne,hle⟩ := hbig _ hk
      refine line_fiber (X := Prod.snd) (Y := Prod.fst) (b := z.2) (r := r) hne
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p h => (mem_filter.mp h).2) (fun p h => (hsq p h).1) hA ?_
      rw [hg,Nat.cast_one]
      linarith only [hle,hρ,hp]
    · have hj : K n ≤ 2*|(z.2:ℝ)| := by
        by_contra! h
        have hh := (slope_bounds hz).2.1
        rw [modulus_real,lengthSq] at hh
        have ht1 := pow_lt_pow_left₀ (lt_of_not_ge hk) (by positivity) (by decide : (2:ℕ) ≠ 0)
        have ht2 := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
        rw [mul_pow,sq_abs] at ht1 ht2
        linarith only [hh,ht1,ht2,sq_nonneg (K n)]
      obtain ⟨hne,hle⟩ := hbig _ hj
      refine line_fiber (X := Prod.fst) (Y := Prod.snd) (b := z.1) (r := r) hne
        (fun _ _ _ _ h => h)
        (fun p h => (add_comm _ _).trans (mem_filter.mp h).2) (fun p h => (hsq p h).2) hA ?_
      rw [Int.gcd_comm,hg,Nat.cast_one]
      linarith only [hle,hρ,hp]
  refine hcost.trans ?_
  rw [le_div_iff₀ (by exact_mod_cast hf.hn : (0:ℝ) < n),← scale_product n hf.hn]
  have hA' : A * K n = 8*radius n := div_mul_cancel₀ _ hp.ne'
  linarith only [many_lifts' n,mul_le_mul_of_nonneg_right hρ (hp.le.trans hρ),
    congrArg (fun x : ℝ => x*radius n) hA']



end IndependentPowerAudit.Cube

end

end

/-! ## CubeSparse -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {z : Pair}

def walk (z : Pair) (w : ℤ → ℝ) (x : ℤ) (i j k : ℕ) :=
  w (x + step (R z) i + step (D z) j + step (E z) k)

def boxes (L : ℕ) (z : Pair) (w : ℤ → ℝ) (x : ℤ) :=
  boxAverage (range L) (range L) (range L) (walk z w x)

def shifted (a f c : Vec n) (w : ℤ → ℝ) (L : ℕ) (z l : Pair) :=
  tri (range L) (range L) (range L) (fun i j k => row a f c w z (l + move z i j k))

theorem shifted_mean (hf : Fits n L) (hz : z ∈ slopes n)
    (a f c : Vec n) (w : ℤ → ℝ) :
    mean (lifts n) (shifted a f c w L z) = mean (lifts n) (row a f c w z) := by
  have h0 : (range L).Nonempty := ⟨0,mem_range.mpr hf.hl⟩
  unfold shifted tri
  rw [mean_comm]
  conv => rhs; rw [← mean_const h0 (mean (lifts n) (row a f c w z))]
  apply mean_congr
  intro i hi
  rw [mean_comm]
  conv => rhs; rw [← mean_const h0 (mean (lifts n) (row a f c w z))]
  apply mean_congr
  intro j hj
  rw [mean_comm]
  conv => rhs; rw [← mean_const h0 (mean (lifts n) (row a f c w z))]
  apply mean_congr
  intro k hk
  exact translate_row hf hz a f c w hi hj hk

theorem shifted_box {a f c : Vec n} (ha : Bounded a 1) (hb : Bounded f 1)
    (hc : Bounded c 1) (w : ℤ → ℝ) (L : ℕ) (z l : Pair) :
    (shifted a f c w L z l)^8 ≤ boxes L z w (label z l).v := by
  let A := fun j k => value a (label z (l+move z 0 j k)).x
  let B := fun i k => value f (label z (l+move z i 0 k)).y
  let C := fun i j => value c (label z (l+move z i j 0)).u
  have he : (fun i j k => row a f c w z (l+move z i j k)) =
      (fun i j k => A j k * B i k * C i j * walk z w (label z l).v i j k) := by
    funext i j k
    simp only [A,B,C,walk,row,move,label,Label.x,Label.y,Label.u,Label.v,Prod.fst_add,
      Prod.snd_add,step,R,D,E,Nat.cast_zero]
    ring_nf
  rw [shifted,he]
  exact box_inequality _ _ _ A B C _
    (fun _ _ _ _ => value_le ha _) (fun _ _ _ _ => value_le hb _) (fun _ _ _ _ => value_le hc _)

theorem sparse_row (hf : Fits n L) (hz : z ∈ slopes n)
    {a f c : Vec n} (ha : Bounded a 1) (hb : Bounded f 1)
    (hc : Bounded c 1) (w : ℤ → ℝ) :
    (mean (lifts n) (row a f c w z))^8 ≤
      17 * ((∑ x ∈ side (8*n),boxes L z w x) / n) := by
  rw [← shifted_mean hf hz]
  refine (mean_pow8_le _ _).trans ((mean_le fun l _ => shifted_box ha hb hc w L z l).trans ?_)
  have hbound := flat_bound (lifts n) (fun l => (label z l).v) (v_fiber hf hz)
    (side (8*n)) (boxes L z w) (fun _ _ => box_nonneg _ _ _ _)
    (fun _ hl he => (he (v_bound hf hz hl)).elim)
  have hp : (0:ℝ) < (lifts n).card :=
    lt_of_lt_of_le (sq_pos_of_pos (hf.hp.trans_le hf.hρ)) (many_lifts' n)
  rw [mean,div_le_iff₀ hp]
  refine hbound.trans_eq ?_
  ring

theorem sparse_mixed (hf : Fits n L)
    {a f c : Vec n} (ha : Bounded a 1) (hb : Bounded f 1)
    (hc : Bounded c 1) (w : ℤ → ℝ) :
    (mixedTest a f c w)^8 ≤
      17 * mean (slopes n) (fun z => (∑ x ∈ side (8*n),boxes L z w x)/n) := by
  rw [mixedTest,mean_sample,← mean_mul_left]
  exact (mean_pow8_le _ _).trans (mean_le fun _ hz => sparse_row hf hz ha hb hc w)


def anchor (z : Pair) (p q r : Idx) := step (R z) p.2 + step (D z) q.2 + step (E z) r.2

def cell (w : ℤ → ℝ) (s d e x : ℤ) :=
  w x * (w (x+s) * (diff w s (x+d) * diff w s (x+e) * diff w s (x+d+e)))

theorem cell_formula (z : Pair) (w : ℤ → ℝ) (x : ℤ) (p q r : Idx) :
    pairStep (pairStep (pairStep (walk z w x))) p q r =
      cell w (shift (R z) p) (shift (D z) q) (shift (E z) r) (x+anchor z p q r) := by
  simp only [pairStep,walk,cell,diff,shift,anchor]
  ring_nf

theorem cell_sum (hf : Fits n L) (hz : z ∈ slopes n)
    {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0)
    {p q r : Idx} (hp : p ∈ idx L) (hq : q ∈ idx L) (hr : r ∈ idx L) :
    (∑ x ∈ side (8*n), pairStep (pairStep (pairStep (walk z w x))) p q r) =
      ∑ x ∈ side (3*n), cell w (shift (R z) p) (shift (D z) q) (shift (E z) r) x := by
  simp only [cell_formula]
  apply sum_translate
  intro x hx
  have h1 : x ∈ side (2*n) := by
    by_contra h
    simp [cell,hw _ h] at hx
  have h2 := step_le (hf.shortR hz) (mem_product.mp hp).2
  have h3 := step_le (hf.shortD hz) (mem_product.mp hq).2
  have h4 := step_le (hf.shortE hz) (mem_product.mp hr).2
  simp only [anchor,side,mem_Icc] at h1 h2 h3 h4 ⊢
  omega

def expr (L : ℕ) (w : ℤ → ℝ) (z : Pair) (p : Idx) :=
  ext L w (D z) (E z) (shift (R z) p)

theorem box_sum (hf : Fits n L) (hz : z ∈ slopes n)
    {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0) :
    (∑ x ∈ side (8*n), boxes L z w x) =
      ∑ x ∈ side (3*n), w x * mean (idx L) (fun p => expr L w z p x) := by
  unfold boxes boxAverage tri
  rw [← mean_sum]
  trans mean (idx L) fun p => mean (idx L) fun q => mean (idx L) fun r =>
    ∑ x ∈ side (3*n), cell w (shift (R z) p) (shift (D z) q) (shift (E z) r) x
  · apply mean_congr
    intro p hp
    rw [← mean_sum]
    apply mean_congr
    intro q hq
    rw [← mean_sum]
    exact mean_congr fun r hr => cell_sum hf hz hw hp hq hr
  · simp only [mean_sum,cell,expr,ext,op,mean_mul_left]


end IndependentPowerAudit.Cube

end

end

/-! ## CubeMixed -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ}

theorem mean_div {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    mean s (fun x => f x / d) = mean s f / d := by
  simp only [mean,← sum_div]
  exact div_right_comm _ _ _

def center (n L : ℕ) (w : ℤ → ℝ) (x : ℤ) :=
  mean (slopes n) fun z => mean (idx L) fun p => expr L w z p x

theorem mixed_center (hf : Fits n L)
    {a f c : Vec n} (ha : Bounded a 1) (hb : Bounded f 1)
    (hc : Bounded c 1) {w : ℤ → ℝ} (hw : ∀ r ∉ side (2*n), w r = 0) :
    (mixedTest a f c w)^8 ≤
      17*((∑ x ∈ side (3*n), w x * center n L w x)/n) := by
  refine (sparse_mixed hf ha hb hc w).trans_eq ?_
  have he : mean (slopes n) (fun z => ∑ x ∈ side (8*n), boxes L z w x) =
      mean (slopes n) (fun z => ∑ x ∈ side (3*n), w x *
        mean (idx L) (fun p => expr L w z p x)) :=
    mean_congr fun _ hz => box_sum hf hz hw
  rw [mean_div,he,mean_sum]
  simp only [mean_mul_left,center]

abbrev directions (n : ℕ) := slopes n ×ˢ slopes n
abbrev draws (L : ℕ) := idx L ×ˢ idx L

def corr (n L : ℕ) (w : ℤ → ℝ) (l : Pair × Pair) (u : Idx × Idx) :=
  coupled n L w (D l.1) (E l.1) (D l.2) (E l.2)
    (shift (R l.1) u.1) (shift (R l.2) u.2)

theorem center_square (n L : ℕ) (w : ℤ → ℝ) :
    (∑ x ∈ side (3*n), (center n L w x)^2)/n =
      mean (directions n) (fun l => mean (draws L) (corr n L w l)) := by
  unfold corr coupled
  simp only [directions,draws,center,mean_pair,mean_div,mean_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  apply mean_congr
  intro l _
  rw [mean_product]
  simp only [expr,mean_mul_left,mean_mul_right]

theorem center_cauchy (hn : 0<n)
    {w : ℤ → ℝ} (hb : ∀ r, |w r| ≤ 1) (L : ℕ) :
    ((∑ x ∈ side (3*n), w x * center n L w x)/n)^2 ≤
      7 * mean (directions n) (fun l => mean (draws L) (corr n L w l)) := by
  have hs : (∑ x ∈ side (3*n), (w x)^2) ≤ 7*(n:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ side (3*n), (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one,side_card]
        exact_mod_cast (show 2*(3*n)+1 ≤ 7*n by omega)
  rw [← center_square,div_pow]
  refine (div_le_div_of_nonneg_right ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))) (by positivity)).trans_eq ?_
  field_simp

def corr2 (n L : ℕ) (w : ℤ → ℝ) (l : Pair × Pair) :=
  mean (draws L) (fun u => (corr n L w l u)^2)

theorem mixed_corr (hf : Fits n L)
    {a f c : Vec n} (ha : Bounded a 1) (hb : Bounded f 1)
    (hc : Bounded c 1) {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1)
    (hw : ∀ r ∉ side (2*n), w r = 0) :
    (mixedTest a f c w)^32 ≤
      (17^2*7:ℝ)^2 * mean (directions n) (corr2 n L w) := by
  have h := pow_le_pow_left₀ (by positivity) (mixed_center hf ha hb hc hw) 2
  rw [← pow_mul,mul_pow] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (center_cauchy hf.hn h1 L) (by positivity))
  rw [← mul_assoc,show (8:ℕ)*2=16 by decide] at ht
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [← pow_mul,mul_pow] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left ((mean_sq_le _ _).trans
    (mean_le fun l _ => mean_sq_le _ (corr n L w l))) (by positivity))


end IndependentPowerAudit.Cube

end

end

/-! ## CubeParameters -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {Y : ℝ} {l : Pair × Pair}

structure Control (n L : ℕ) (Y : ℝ)  : Prop extends Fits n L where
  reg : Packet.RegularCounts n Y
  lower : (n:ℝ) ≤ 200*(K n)^2*L
  ample : K n ^2 ≤ L
  big : 10^20 ≤ Y

theorem Control.one (h : Control n L Y) : 1 ≤ Y := h.reg.one
theorem Control.pos (h : Control n L Y) : 0 < Y := h.reg.pos

theorem control_eventually {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, ∃ L, Control n L ((n:ℝ)^a) := by
  have he : ((1/1000:ℝ)*(2:ℕ))*(2:ℕ) < 1 := by norm_num
  have hy : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [Packet.regular_counts ha,absorb 200 he,hy.eventually (eventually_ge_atTop (10^20))]
    with n h ht hbig
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg n),Real.rpow_mul_natCast (Nat.cast_nonneg n),
    Real.rpow_one] at ht
  change 200*(K n ^2)^2 ≤ (n:ℝ) at ht
  let P := K n^2
  have hP : 1 ≤ P := by unfold P; nlinarith only [h.k,sq_nonneg (K n - 8)]
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let L := ⌊(n:ℝ)/(100*P)⌋₊
  have ht' : (n:ℝ) < ((L:ℝ)+1)*(100*P) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hpl : P ≤ L := by
    apply le_of_mul_le_mul_left _ hp
    change 200*P^2 ≤ (n:ℝ) at ht
    linarith only [ht',ht,mul_le_mul_of_nonneg_left hP hp.le]
  have hl : 0 < L := by exact_mod_cast hp.trans_le hpl
  have h1 : 100*P*L ≤ (n:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h2 : (n:ℝ) ≤ 200*P*L := by
    linarith only [ht',mul_le_mul_of_nonneg_left (hP.trans hpl) hp.le]
  exact ⟨L,⟨⟨h.npos,h.k,hl,h1⟩,h,h2,hpl,hbig⟩⟩

def period (n : ℕ) (l : Pair × Pair) :=
  Packet.cubeOrder l * (10*n / Packet.cubeOrder l + 1)

theorem period_multiple (n : ℕ) (l : Pair × Pair) : Packet.cubeOrder l ∣ period n l :=
  dvd_mul_right _ _

theorem order_pos (h : Control n L Y) (hl : l ∈ directions n) : 0 < Packet.cubeOrder l := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  exact Nat.mul_pos
    (Nat.mul_pos (Packet.detProd_pos h.hk hz) (slope_bounds hz).1)
    (Nat.mul_pos (Packet.detProd_pos h.hk hz') (slope_bounds hz').1)

theorem order_le (h : Control n L Y) (hl : l ∈ directions n) : Packet.cubeOrder l ≤ n := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  have h1 := modulus_le hz
  have h2 := modulus_le hz'
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul ((Packet.detProd_le _).trans h1) h1)
    (Nat.mul_le_mul ((Packet.detProd_le _).trans h2) h2)
  exact h3.trans (by
    rw [← sq,← sq,← pow_mul]
    apply le_trans _ h.reg.size
    exact Nat.le_self_pow (by decide : 2 ≠ 0) _ |>.trans_eq (pow_mul _ 4 2).symm)

theorem period_bounds (h : Control n L Y) (hl : l ∈ directions n) :
    10*n < period n l ∧ (period n l:ℝ)/L ≤ Y*(K n)^2 := by
  have hk := order_pos h hl
  have hkn := order_le h hl
  let k := Packet.cubeOrder l
  have hm : 10*n < k*(10*n/k+1) := by
    have ht := Nat.mod_lt (10*n) hk
    rw [mul_add,mul_one]
    have he := Nat.mod_add_div (10*n) k
    change 10*n % k < k at ht
    omega
  have h1 : k*(10*n/k+1) ≤ 11*n := by
    rw [mul_add,mul_one]
    have ht := Nat.mul_div_le (10*n) k
    change k ≤ n at hkn
    omega
  have ht : (period n l:ℝ) ≤ 11*n := by exact_mod_cast h1
  refine ⟨hm,(div_le_iff₀ (by exact_mod_cast h.hl : (0:ℝ)<L)).mpr ?_⟩
  have ht' : 2200 ≤ Y := by linarith only [h.big]
  linarith only [ht,h.lower,mul_le_mul_of_nonneg_right ht'
    (show 0 ≤ (K n)^2*L by positivity)]

end IndependentPowerAudit.Cube

end

end

/-! ## CubeLoss -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {Y : ℝ} {l : Pair × Pair} {z : Pair}

def joint (z : Pair) := (Packet.detProd z).lcm (modulus z)

def divisor (l : Pair × Pair) : ℝ :=
  (joint l.1 : ℝ)*joint l.2*((joint l.1).lcm (joint l.2))

theorem joint_pos (h : Control n L Y) (hz : z ∈ slopes n) :
    0 < joint z := Nat.lcm_pos (Packet.detProd_pos h.hk hz) (slope_bounds hz).1

theorem joint_dvd (z : Pair) : joint z ∣ Packet.detProd z * modulus z :=
  Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

theorem divisor_pos (h : Control n L Y) (hl : l ∈ directions n) : 0 < divisor l := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  have h1 := joint_pos h hz
  have h2 := joint_pos h hz'
  have h3 := Nat.lcm_pos h1 h2
  unfold divisor
  positivity

theorem joint_control (h : Control n L Y) (hz : z ∈ slopes n)
    (hg : K n^2 ≤ (Packet.detProd z:ℝ)*Y^50) :
    (K n^2)^2 ≤ (joint z:ℝ)*Y^51 := by
  let g := (Packet.detProd z).gcd (modulus z)
  have h0 : (g:ℝ) ≤ 2 := by exact_mod_cast Packet.coprime_slope hz
  have h1 : (g:ℝ) ≤ Y := by linarith only [h0,h.big]
  have h2 : (Packet.detProd z:ℝ)*modulus z = (joint z:ℝ)*g := by
    exact_mod_cast (Nat.lcm_mul_gcd _ _).symm
  have hp := h.pos
  calc
    _ ≤ ((Packet.detProd z:ℝ)*Y^50)*modulus z := by
      rw [sq (K n^2)]
      exact mul_le_mul hg (slope_bounds hz).2.1 (sq_nonneg _) (by positivity)
    _ = ((joint z:ℝ)*g)*Y^50 := by rw [← h2]; ring
    _ ≤ ((joint z:ℝ)*Y)*Y^50 := by gcongr
    _ = _ := by ring

theorem gcd_control (h : Control n L Y) (hl : l ∈ directions n)
    (hg : Packet.Good n Y l) :
    (joint l.1:ℝ)*joint l.2 ≤ ((joint l.1).lcm (joint l.2):ℝ)*Y^200 := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  have hpos := Nat.mul_pos (Packet.detProd_pos h.hk hz) (slope_bounds hz).1
  have hd := Nat.dvd_gcd ((Nat.gcd_dvd_left (joint l.1) (joint l.2)).trans (joint_dvd _))
    ((Nat.gcd_dvd_right _ _).trans (joint_dvd _))
  have ht := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) hd
  have hg' : ((joint l.1).gcd (joint l.2):ℝ) ≤ Y^200 :=
    (Nat.cast_le.mpr ht).trans hg.2.2.2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _))
  exact le_of_eq (by exact_mod_cast (Nat.lcm_mul_gcd _ _).symm)

theorem loss_control (h : Control n L Y) (hl : l ∈ directions n)
    (hg : Packet.Good n Y l) :
    ((period n l:ℝ)/L)^8 ≤ divisor l * Y^412 := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  have hp := h.pos
  have h1 := joint_control h hz hg.2.2.1
  have h2 := joint_control h hz' hg.2.2.2.1
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 := gcd_control h hl hg
  calc
    _ ≤ (Y*K n^2)^8 := pow_le_pow_left₀ (by positivity) (period_bounds h hl).2 _
    _ = Y^8 * ((K n^2)^2*(K n^2)^2)^2 := by ring
    _ ≤ Y^8 * (((joint l.1:ℝ)*Y^51)*((joint l.2:ℝ)*Y^51))^2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ((joint l.1:ℝ)*joint l.2*Y^212)*((joint l.1:ℝ)*joint l.2) := by ring
    _ ≤ ((joint l.1:ℝ)*joint l.2*Y^212)*(((joint l.1).lcm (joint l.2):ℝ)*Y^200) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by unfold divisor; ring

def gap (l : Pair × Pair) (u : Idx × Idx) :=
  shift (R l.1) u.1 - shift (R l.2) u.2

theorem half_shift (h : Control n L Y) (hz : z ∈ slopes n) {p : Idx} (hp : p ∈ idx L) :
    shift (R z) p ∈ side (n/2) := shift_le (h.toFits.shortR hz) hp

theorem gap_small (h : Control n L Y) (hl : l ∈ directions n)
    {u : Idx × Idx} (hu : u ∈ draws L) : gap l u ∈ side n := by
  have h1 := half_shift h (mem_product.mp hl).1 (mem_product.mp hu).1
  have h2 := half_shift h (mem_product.mp hl).2 (mem_product.mp hu).2
  simp only [side,mem_Icc,gap] at h1 h2 ⊢
  omega

def topEnergy (n : ℕ) (w : ℤ → ℝ) (l : Pair × Pair) (y : ℤ) :=
  Packet.energy n (delta w y) (Packet.cubeOrder l)
    (peak (period n l) n (Packet.cubeOrder l) (delta w y))

theorem topEnergy_nonneg (n : ℕ) (w : ℤ → ℝ) (l : Pair × Pair) (y : ℤ) :
    0 ≤ topEnergy n w l y := by
  unfold topEnergy Packet.energy
  positivity

theorem corr_le (h : Control n L Y) (hl : l ∈ directions n)
    (hg : Packet.Good n Y l) {u : Idx × Idx} (hu : u ∈ draws L)
    {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1) (hw : ∀ r ∉ side (2*n), w r = 0) :
    (corr n L w l u)^2 ≤ Y^412 * topEnergy n w l (gap l u) := by
  obtain ⟨hz,hz'⟩ := mem_product.mp hl
  have hD (z : Pair) (hz : z ∈ slopes n) : D z ≠ 0 :=
    Int.natAbs_pos.mp (Packet.detProd_pos h.hk hz)
  have hE (z : Pair) (hz : z ∈ slopes n) : E z ≠ 0 := by
    apply Int.natAbs_pos.mp
    rw [absE]
    exact (slope_bounds hz).1
  have horder : Packet.cubeOrder l =
      ((D l.1).natAbs*(E l.1).natAbs)*((D l.2).natAbs*(E l.2).natAbs) := by
    rw [absE,absE]; rfl
  have ht : shift (R l.2) u.2 ∈ side n := by
    have hh := half_shift h hz' (mem_product.mp hu).2
    simp only [side,mem_Icc] at hh ⊢
    omega
  have hp := paired_packet (period_bounds h hl).1 h.hl
    (h.toFits.shortD hz) (h.toFits.shortE hz) (h.toFits.shortD hz') (h.toFits.shortE hz')
    (hD _ hz) (hE _ hz) (hD _ hz') (hE _ hz') horder (period_multiple n l) hw h1
    ht (shift (R l.1) u.1)
  dsimp only at hp
  rw [absE,absE] at hp
  apply le_of_mul_le_mul_left _ (divisor_pos h hl)
  rw [← mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_right (loss_control h hl hg) (topEnergy_nonneg _ _ _ _))

theorem corr_triv (hn : 0<n) {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1)
    (l : Pair × Pair) (u : Idx × Idx) : (corr n L w l u)^2 ≤ 49 := by
  rw [← sq_abs,show (49:ℝ)=7^2 by norm_num]
  exact pow_le_pow_left₀ (abs_nonneg _) (coupled_abs hn L h1 _ _ _ _ _ _) 2



end IndependentPowerAudit.Cube

end

end

/-! ## CubeGap -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {Y : ℝ} {l : Pair × Pair}

def frame (b a : Idx) : Idx × Idx := ((b.1,a.1),(b.2,a.2))

theorem in_draws {b a : Idx} (hb : b ∈ idx L) (ha : a ∈ idx L) :
    frame b a ∈ draws L := by
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
  obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
  exact mem_product.mpr ⟨mem_product.mpr ⟨hb₁,ha₁⟩,mem_product.mpr ⟨hb₂,ha₂⟩⟩

theorem draw_reorder (L : ℕ) (F : Idx × Idx → ℝ) :
    mean (draws L) F = mean (idx L) fun b => mean (idx L) fun a => F (frame b a) := by
  simp only [draws,idx,mean_product,frame]
  apply mean_congr
  intro x _
  rw [mean_comm]

theorem flat_cost (h : Control n L Y) :
    2*(2*Y^100*L/(K n)^2)+1 ≤ ((idx L).card:ℝ)*(Y^101/n) := by
  have hy := h.pos
  have hn : (0:ℝ)<n := by exact_mod_cast h.hn
  have hp := h.toFits.hp
  have hp' := sq_pos_of_pos hp
  have h1 : (K n)^2 ≤ Y^100*L :=
    h.ample.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h.one))
  have h2 : 1000 ≤ Y := by linarith only [h.big]
  have h3 : 5*(n:ℝ) ≤ (K n)^2*Y*L := by
    linarith only [h.lower,mul_le_mul_of_nonneg_right h2
      (show 0 ≤ (K n)^2*L by positivity)]
  calc
    _ ≤ 5*Y^100*L/(K n)^2 := by
      rw [← mul_div_assoc,← le_sub_iff_add_le',← sub_div,le_div_iff₀ hp']
      linarith only [h1]
    _ ≤ _ := by
      rw [idx_card,Nat.cast_pow,← mul_div_assoc,div_le_div_iff₀ hp' hn]
      linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ Y^100*L by positivity)]

theorem gap_fiber (h : Control n L Y) (hl : l ∈ directions n) (hg : Packet.Good n Y l)
    (b : Idx) (y : ℤ) :
    (((idx L).filter fun a => gap l (frame b a) = y).card:ℝ) ≤
      ((idx L).card:ℝ)*(Y^101/n) := by
  have hr : R l.1 ≠ 0 := Int.natAbs_pos.mp (Packet.detDiff_pos (mem_product.mp hl).1)
  have hp := h.toFits.hp
  have hy := h.pos
  have h0 : ((R l.1).gcd (-R l.2):ℝ) ≤ Y^50 := by
    change ((R l.1).natAbs.gcd (-R l.2).natAbs:ℝ) ≤ Y^50
    rw [Int.natAbs_neg]
    exact hg.2.2.2.2.1
  have h1 : K n ^2 ≤ |(R l.1:ℝ)| * Y^50 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact hg.1
  refine le_trans ?_ (flat_cost h)
  refine line_fiber (X := fun a : Idx => a.1) (Y := fun a => a.2) (b := -R l.2)
    (r := step (R l.1) b.1 - step (R l.2) b.2 - y)
    hr (fun _ _ _ _ he => by simp at he; exact Prod.ext he.1 he.2) ?_ (R := (L:ℝ)) ?_ (by positivity) ?_
  · intro a ha
    have he := (mem_filter.mp ha).2
    simp only [gap,frame,shift,step] at he ⊢
    linarith only [he]
  · intro a ha
    rw [Int.cast_natCast,Nat.abs_cast]
    exact Nat.cast_le.mpr (mem_range.mp (mem_product.mp (mem_filter.mp ha).1).2).le
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)]
    have ht := mul_le_mul h0 h1 (sq_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

theorem flat_gap (h : Control n L Y) (hl : l ∈ directions n) (hg : Packet.Good n Y l)
    (B : ℤ → ℝ) (hb : ∀ r ∈ side n, 0 ≤ B r) :
    mean (draws L) (fun u => B (gap l u)) ≤ (Y^101/n)*∑ y ∈ side n, B y := by
  have hy := h.pos
  rw [draw_reorder]
  refine mean_bound (mul_nonneg (by positivity) (sum_nonneg hb)) ?_
  intro b hb'
  have hk := flat_bound (idx L) (fun a => gap l (frame b a)) (gap_fiber h hl hg b)
    (side n) B hb (fun a ha hbad => (hbad (gap_small h hl (in_draws hb' ha))).elim)
  have hp : (0:ℝ) < (idx L).card := by
    rw [idx_card]
    have := h.hl
    positivity
  rw [mean,div_le_iff₀ hp]
  exact hk.trans_eq (by ring)


end IndependentPowerAudit.Cube

end

end

/-! ## CubeMajor -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {L : ℕ} {Y Q : ℝ} {l : Pair × Pair}

def major (n : ℕ) (Y : ℝ) (w : ℤ → ℝ) (l : Pair × Pair) (y : ℤ) :=
  min 49 (Y^412 * topEnergy n w l y)

theorem major_nonneg (n : ℕ) (Y : ℝ) (w : ℤ → ℝ) (l : Pair × Pair) (y : ℤ) :
    0 ≤ major n Y w l y :=
  le_min (by norm_num) (mul_nonneg (by positivity) (topEnergy_nonneg _ _ _ _))

theorem corr2_good (h : Control n L Y) (hl : l ∈ directions n)
    (hg : Packet.Good n Y l) {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1)
    (hw : ∀ r ∉ side (2*n), w r = 0) :
    corr2 n L w l ≤ (Y^101/n)*∑ y ∈ side n, major n Y w l y := by
  refine le_trans ?_ (flat_gap h hl hg (major n Y w l) (fun y _ => major_nonneg _ _ _ _ _))
  exact mean_le fun u hu => le_min (corr_triv h.hn h1 _ _) (corr_le h hl hg hu h1 hw)

theorem mean_filter_bound {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P]
    {A : ℝ} (hA : 0<A) (h : ((s.filter P).card:ℝ) ≤ (s.card:ℝ)/A) :
    mean s (fun x => if P x then 49 else 0) ≤ 49/A := by
  rw [mean,← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hs : s.Nonempty
  · have hs' : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    rw [div_le_iff₀ hs']
    exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤49)).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,div_zero]
    positivity

open Classical in
theorem slope_exception (h : Control n L Y)
    (hg : (((directions n).filter (fun p => ¬Packet.Good n Y p)).card:ℝ) ≤
      ((directions n).card:ℝ)/Y^40)
    {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1) (hw : ∀ r ∉ side (2*n), w r = 0) :
    mean (directions n) (corr2 n L w) ≤
      49/Y^40 + (Y^101/n)*(∑ y ∈ side n, mean (directions n) fun l => major n Y w l y) := by
  have hy := h.pos
  refine le_trans ?_ (add_le_add (mean_filter_bound _ _ (by positivity) hg) le_rfl)
  rw [← mean_sum,← mean_mul_left,← mean_add]
  refine mean_le fun l hl => ?_
  by_cases hgood : Packet.Good n Y l
  · rw [ite_eq_right (not_not.mpr hgood),zero_add]
    exact corr2_good h hl hgood h1 hw
  · rw [ite_eq_left hgood]
    exact le_add_of_le_of_nonneg
      (mean_bound (by norm_num) (fun u _ => corr_triv h.hn h1 l u))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => major_nonneg _ _ _ _ _))

theorem delta_budget (hn : 0<n) (hQ : 3 ≤ Q)
    {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1) (y : ℤ) :
    (∑ r ∈ side (2*n), ‖delta w y r‖^2) ≤ n*Q^2 := by
  calc
    _ ≤ ∑ _r ∈ side (2*n), (1:ℝ) := by
      refine sum_le_sum fun r _ => ?_
      rw [delta,Complex.norm_real,Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (diff_abs h1 y r) 2).trans_eq (one_pow _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,side_card]
      have ht : (2*(2*n)+1:ℕ) ≤ 9*n := by omega
      have ht' : (9:ℝ) ≤ Q^2 := by nlinarith only [hQ,sq_nonneg (Q-3)]
      exact (Nat.cast_le.mpr ht).trans (by
        rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (9:ℝ)]
        exact mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _))

theorem major_packet (hn : 0<n) (hQ : 3 ≤ Q)
    (hp : Packet.Conclusion n (directions n) Packet.cubeOrder Q)
    {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1) (y : ℤ)
    (hsmall : ∀ z : ℂ, ‖z‖ = 1 → ‖Packet.ft n (delta w y) z‖ ≤ (Q^1000000)⁻¹) :
    mean (directions n) (fun l => major n Y w l y) ≤ Y^412/Q^100 := by
  have hpos : 0<Q := by linarith
  have ht := hp (delta w y) (delta_budget hn hQ h1 y) hsmall
    (fun l => peak (period n l) n (Packet.cubeOrder l) (delta w y))
    (fun _ => peak_unit _ _ _ _)
  have hh : (∑ l ∈ directions n, topEnergy n w l y) ≤ ((directions n).card:ℝ)/Q^100 := ht
  refine (mean_le (s := directions n)
    (fun l _ => min_le_right 49 (Y^412 * topEnergy n w l y))).trans ?_
  rw [mean_mul_left,mean]
  by_cases hs : (directions n).Nonempty
  · have hs' : (0:ℝ) < (directions n).card := by exact_mod_cast card_pos.mpr hs
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hs'.le)
      (show 0 ≤ Y^412 by positivity)).trans_eq ?_
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,div_zero,mul_zero]
    positivity

theorem major_moment {T : ℝ} (hT : 0<T) (hn : 0<n) {w : ℤ → ℝ} {y : ℤ} (hy : y ∈ side n)
    (hlarge : ¬ ∀ z : ℂ, ‖z‖ = 1 → ‖Packet.ft n (delta w y) z‖ ≤ T⁻¹) :
    mean (directions n) (fun l => major n Y w l y) ≤ (49*100^4*T^4)*coeffMoment n w y := by
  push Not at hlarge
  obtain ⟨z,hz,hz'⟩ := hlarge
  have ht := (pow_lt_pow_left₀ hz' (by positivity) (by decide : (4:ℕ)≠0)).le.trans
    (delta_fourth hn hy w hz)
  rw [inv_pow,inv_eq_one_div,div_le_iff₀ (by positivity)] at ht
  refine (mean_bound (by norm_num : (0:ℝ) ≤ 49)
    (fun l _ => min_le_left 49 (Y^412*topEnergy n w l y))).trans ?_
  linarith only [ht]


theorem major_sum {T : ℝ} (hT : T = Q^1000000)
    (hn : 0<n) (hQ : 3 ≤ Q)
    (hp : Packet.Conclusion n (directions n) Packet.cubeOrder Q)
    {w : ℤ → ℝ} (h1 : ∀ r, |w r| ≤ 1) :
    (∑ y ∈ side n, mean (directions n) fun l => major n Y w l y) ≤
      (3*n)*(Y^412/Q^100) + (49*100^4*T^4)*(100*n*cubeEnergy n w) := by
  have hq : 0<Q := by linarith
  have ht : 0<T := by rw [hT]; positivity
  have hsum (y : ℤ) (hy : y ∈ side n) :
      mean (directions n) (fun l => major n Y w l y) ≤
        Y^412/Q^100 + (49*100^4*T^4)*coeffMoment n w y := by
    by_cases hh : ∀ z : ℂ, ‖z‖ = 1 → ‖Packet.ft n (delta w y) z‖ ≤ T⁻¹
    · rw [hT] at hh
      exact le_add_of_le_of_nonneg (major_packet hn hQ hp h1 y hh)
        (by unfold coeffMoment; positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (major_moment ht hn hy hh)
  refine (sum_le_sum hsum).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,side_card,← mul_sum]
  have h2 : ((2*n+1:ℕ):ℝ) ≤ 3*n := by exact_mod_cast (show 2*n+1 ≤ 3*n by omega)
  exact add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
    (mul_le_mul_of_nonneg_left (delta_moments hn w) (by positivity))



end IndependentPowerAudit.Cube

end

end

/-! ## CubeBudget -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

variable {Y Q T E₀ : ℝ}

theorem bad_budget (hy : 10^20 ≤ Y) (hq : 0<Q) (hn : 0<n)
    (hcut : Y^553 ≤ Q^100) (he : Y^141*T^4*E₀ ≤ 1)
    (hc : (Y⁻¹)^32 ≤ (17^2*7:ℝ)^2 * (49/Y^40 + (Y^101/n)*
      ((3*n)*(Y^412/Q^100) + (49*100^4*T^4)*(100*n*E₀)))) : False := by
  apply (not_lt_of_ge hc)
  have hp : 0<Y := by linarith
  have h1 : 3*Y^513 / Q^100 ≤ 3/Y^40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hcut]
  have h2 : 49*100^5*Y^101*T^4*E₀ ≤ 49*100^5/Y^40 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [he]
  have h3 : (17^2*7:ℝ)^2 * (49+3+49*100^5) < Y^8 := by
    have hh : 1 ≤ Y := by linarith
    exact lt_of_lt_of_le (by linarith only [hy]) (le_self_pow₀ hh (by decide : 8 ≠ 0))
  have h4 : (Y^101/n)*((3*n)*(Y^412/Q^100) + (49*100^4*T^4)*(100*n*E₀)) =
      3*Y^513/Q^100 + 49*100^5*Y^101*T^4*E₀ := by
    field_simp
  rw [h4]
  calc
    _ ≤ (17^2*7:ℝ)^2 * (49/Y^40 + (3/Y^40 + 49*100^5/Y^40)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add h1 h2)) (by positivity)
    _ = (17^2*7:ℝ)^2 * (49+3+49*100^5) / Y^40 := by ring
    _ < Y^8 / Y^40 := div_lt_div_of_pos_right h3 (by positivity)
    _ = _ := by field_simp

theorem cuts {b : ℝ} (hb : 0 < b) (hn : 0<n) :
    let Y := (n:ℝ)^(10*b)
    let Q := (n:ℝ)^((10*b)*20)
    3 ≤ Y → 3 ≤ Q ∧ Y^553 ≤ Q^100 ∧
      Y^141*(Q^1000000)^4*((n:ℝ)^(-(8*10^9*b))) ≤ 1 := by
  intro Y Q hy
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by positivity
  have h0 : (0:ℝ)≤n := hn0.le
  refine ⟨hy.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)),?_,?_⟩
  · unfold Y Q
    rw [← Real.rpow_mul_natCast h0,← Real.rpow_mul_natCast h0]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    push_cast
    linarith
  · unfold Y Q
    rw [← Real.rpow_mul_natCast h0,← Real.rpow_mul_natCast h0,
      ← Real.rpow_mul_natCast h0,← Real.rpow_add hn0,← Real.rpow_add hn0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn'
    push_cast
    linarith


end IndependentPowerAudit.Cube

end

end

/-! ## Cube -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Cube

variable {n : ℕ}

theorem compare {Y Q T : ℝ} {w : ℤ → ℝ} {x : ℝ}
    (hy : 10^20 ≤ Y) (hq : 0 < Q) (hn : 0<n)
    (hcut : Y^553 ≤ Q^100) (he : Y^141*T^4*cubeEnergy n w ≤ 1)
    (hE : (Y⁻¹)^32 ≤ x^32)
    (hD : x^32 ≤ (17^2*7:ℝ)^2 * (49/Y^40 + (Y^101/n)*
      ((3*n)*(Y^412/Q^100) + (49*100^4*T^4)*(100*n*cubeEnergy n w)))) : False := by
  exact bad_budget hy hq hn hcut he (hE.trans hD)

/-- Bounded cube estimate in the exact normalization of the independent power audit. -/
theorem cube_goal : CubeGoal := by
  intro b hb hb'
  have h0 : 0 < 10*b := by positivity
  have h1 : 10*b ≤ 1/10^10 := by linarith only [hb']
  have h2 : 10*b*20 ≤ 1/10^8 := by linarith only [hb']
  filter_upwards [control_eventually h0,Packet.good_eventually (10*b) h0 h1,
    Packet.cube_packet_eventually (10*b*20) (by positivity) h2] with n h hg hp
  obtain ⟨L,h⟩ := h
  intro a f c w ha hf hc hw hs hmix
  let Y := (n:ℝ)^(10*b)
  let Q := (n:ℝ)^((10*b)*20)
  let T := Q^1000000
  have hy : 10^20 ≤ Y := h.big
  have hy' : 0 < Y := h.pos
  have hn := h.hn
  obtain ⟨hq,hcut,he⟩ := cuts hb hn (by linarith only [hy] : 3 ≤ Y)
  have hq' : 0 < Q := by change 3 ≤ Q at hq; linarith
  have hA := slope_exception h hg hw hs
  have hB := major_sum (Y := Y) (T := T) (Q := Q) rfl hn hq hp hw
  have hC := hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB
    (show 0 ≤ Y^101/n by positivity)))
  have hD := (mixed_corr h.toFits ha hf hc hw hs).trans
    (mul_le_mul_of_nonneg_left hC (by positivity))
  have hY : Y = ((n:ℝ)^b)^10 := by
    unfold Y
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    push_cast
    rw [mul_comm b]
  rw [← hY] at hmix
  have hE := pow_le_pow_left₀ (by positivity) hmix 32
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (mixedTest a f c w)^32)] at hE
  by_contra! hbad
  have hF : Y^141*T^4*cubeEnergy n w ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbad.le (by positivity : 0 ≤ Y^141*T^4)).trans he
  change Y^553 ≤ Q^100 at hcut
  exact @compare n Y Q T w (mixedTest a f c w) hy hq' hn hcut hF hE hD


end IndependentPowerAudit.Cube

end

end
