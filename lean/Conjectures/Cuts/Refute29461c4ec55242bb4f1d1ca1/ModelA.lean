import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.AuditB
import Mathlib.Algebra.Order.Monoid.Prod

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Model.lean (first part). Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## ModelLine -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Horizontal residue lines, for separated radial anchors in B.5.
   The line parameter is integral. The translated linear coefficient is retained. -/

def group (D : ℕ) (w : Pair) : Pair := (w.1 % (D:ℤ),w.2)
def tile (s : Finset Pair) (D : ℕ) (t : Pair) := s.filter fun w => group D w = t
def prog (t : Pair) (D : ℕ) (A : ℤ) (i : ℕ) : Pair :=
  (t.1 + D * (A + (i:ℤ)),t.2)

theorem tile_eq {s : Finset Pair} {D : ℕ} {t w : Pair} (hw : w ∈ tile s D t) :
    w = (t.1 + D * (w.1 / (D:ℤ)), t.2) := by
  rw [← (mem_filter.mp hw).2]
  simp [group,Int.emod_add_mul_ediv]

theorem tile_interval {s : Finset Pair} (hs : Slices s) {D : ℕ} (hd : 0 < D)
    {t : Pair} (ht : (tile s D t).Nonempty) :
    ∃ (A : ℤ) (L : ℕ), 0 < L ∧
      (∀ i ∈ range L, prog t D A i ∈ tile s D t) ∧
      (∀ w ∈ tile s D t, ∃ i ∈ range L, prog t D A i = w) := by
  let f (w : Pair) := w.1 / (D:ℤ)
  obtain ⟨u,hu,hmin⟩ := exists_min_image (tile s D t) f ht
  obtain ⟨v,hv,hmax⟩ := exists_max_image (tile s D t) f ht
  let L := (f v + 1 - f u).toNat
  have hn := hmin v hv
  have hD : 0 < (D:ℤ) := by omega
  have ht₁ : t.1 % (D:ℤ) = t.1 := by
    rw [← (mem_filter.mp hu).2]
    simp [group]
  refine ⟨f u,L,by unfold L; omega,?_,?_⟩
  · intro i hi
    have hi' := mem_range.mp hi
    unfold L at hi'
    refine mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨a,l,hl⟩ := hs .hor t.2
      have h₁ : onSlice .hor t.2 (t.1+D*f u) ∈ s := by
        change (t.1+D*(u.1/(D:ℤ)),t.2) ∈ s
        rw [← tile_eq hu]
        exact (mem_filter.mp hu).1
      have h₂ : onSlice .hor t.2 (t.1+D*f v) ∈ s := by
        change (t.1+D*(v.1/(D:ℤ)),t.2) ∈ s
        rw [← tile_eq hv]
        exact (mem_filter.mp hv).1
      exact (hl _).mpr ⟨((hl _).mp h₁).1.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (by omega) hD.le) _),
        lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
          (show f u + (i:ℤ) ≤ f v by omega) hD.le) _) ((hl _).mp h₂).2⟩
    · simp only [prog,group,Int.add_mul_emod_self_left,ht₁]
  · intro w hw
    have h₁ := hmin w hw
    have h₂ := hmax w hw
    refine ⟨(f w-f u).toNat,mem_range.mpr (by unfold L; omega),?_⟩
    unfold prog
    rw [show f u + (↑(f w-f u).toNat:ℤ) = f w by omega]
    exact (tile_eq hw).symm

theorem tile_large {H R : ℝ} {D : ℕ} (hh : 1 ≤ H) (hr : 100 ≤ R) (hd : 0 < D)
    {s : Finset Pair} (hs : InSquare H s) (p : Coeff) (g : Pair → ℂ)
    (hg : ∀ t, ‖g t‖ ≤ 1)
    (hl : H^2 ≤ 8*R*‖∑ w ∈ s, g (group D w)*phase (p.eval w.1 w.2)‖) :
    ∃ t : Pair, (tile s D t).Nonempty ∧ 4*H / D / R^3 ≤ ‖planeSum p (tile s D t)‖ := by
  let B := (Ico (0:ℤ) D) ×ˢ (side ⌊H⌋₊)
  have hD : 0 < (D:ℤ) := by omega
  have hb : B.Nonempty := ⟨(0,0),mem_product.mpr
    ⟨mem_Ico.mpr ⟨le_rfl,hD⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩
  have hmap (w : Pair) (hw : w ∈ s) : group D w ∈ B :=
    mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD⟩,
      mem_side_floor (hs w hw).2⟩
  let f (t : Pair) := ‖planeSum p (tile s D t)‖
  obtain ⟨t,_,hmax⟩ := exists_max_image B f hb
  have hc : (B.card:ℝ) ≤ (D:ℝ)*(3*H) := by
    unfold B
    rw [card_product,Int.card_Ico,side_card,Nat.cast_mul]
    rw [sub_zero,Int.toNat_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ H)]
  have hr₀ : 0 < R := by linarith
  have hh₀ : 0 < H := by linarith
  have hd₀ : 0 < (D:ℝ) := by positivity
  have hs₀ : H^2 ≤ 8*R*((D:ℝ)*(3*H)*f t) := by
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sum_fiberwise_of_maps_to hmap]
    refine (norm_sum_le _ _).trans ?_
    trans ∑ u ∈ B, f u
    · refine sum_le_sum fun u _ => ?_
      have he : (∑ w ∈ s with group D w = u, g (group D w)*phase (p.eval w.1 w.2)) =
          g u * planeSum p (tile s D u) := by
        rw [planeSum,mul_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [(mem_filter.mp hw).2]
      rw [he,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg _)
    · apply (sum_le_card_nsmul B f (f t) hmax).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h₁ : 4*H / D / R^3 ≤ f t := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hd₀]
    have h₂ : 4*H ≤ f t*(96*R)*(D:ℝ) := by
      apply le_of_mul_le_mul_left _ hh₀
      linarith only [hs₀]
    have h₃ : 96*R ≤ R^3 := by
      have h := mul_nonneg hr₀.le (show 0 ≤ R^2-96 by nlinarith)
      linarith
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ f t from norm_nonneg _)) hd₀.le)
  refine ⟨t,?_,h₁⟩
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero (norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity : 0 < 4*H / D / R^3) h₁))
  exact ⟨a,ha⟩

theorem prog_eval (p : Coeff) (t : Pair) (D : ℕ) (A : ℤ) (i : ℕ) :
    let w := prog t D A i
    p.eval w.1 w.2 =
      ((D:ℝ)^2*p.a)*((A:ℝ)+i)^2 +
      ((D:ℝ)*(2*p.a*t.1+p.c*t.2+p.l))*((A:ℝ)+i) + p.eval t.1 t.2 := by
  simp only [prog,Coeff.eval]
  push_cast
  ring

theorem prog_phase {H : ℝ} {D : ℕ} (hd : 0 < D) (hsz : (D:ℝ) ≤ H)
    {s : Finset Pair} (hs : InSquare H s) (hsec : Slices s) (p : Coeff)
    {t : Pair} (ht : (tile s D t).Nonempty) :
    ∃ (A : ℤ) (L : ℕ) (y c : ℝ), (L:ℝ) ≤ 4*H/D ∧
    planeSum p (tile s D t) =
      ∑ i ∈ range L, phase (((D:ℝ)^2*p.a)*((A:ℝ)+i)^2+y*((A:ℝ)+i)+c) := by
  obtain ⟨A,L,hp,hmem,hsur⟩ := tile_interval hsec hd ht
  refine ⟨A,L,(D:ℝ)*(2*p.a*t.1+p.c*t.2+p.l),p.eval t.1 t.2,?_,?_⟩
  · have h₁ := (abs_le.mp (hs _ (mem_filter.mp (hmem 0 (mem_range.mpr hp))).1).1).1
    have h₂ := (abs_le.mp (hs _ (mem_filter.mp (hmem (L-1)
      (mem_range.mpr (by omega)))).1).1).2
    simp only [prog,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_zero,
      Nat.cast_sub hp,Nat.cast_one,Int.cast_sub,Int.cast_one,Int.cast_zero] at h₁ h₂
    rw [le_div_iff₀ (by positivity)]
    linarith
  · symm
    refine sum_bij (fun i _ => prog t D A i) hmem ?_ ?_ ?_
    · intro i _ j _ h
      have he := congrArg Prod.fst h
      simp only [prog] at he
      have h₀ := mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0) (add_left_cancel he)
      omega
    · intro w hw
      obtain ⟨i,hi,he⟩ := hsur w hw
      exact ⟨i,hi,he⟩
    · exact fun i _ => congrArg phase (prog_eval p t D A i).symm

theorem large_weighted {H R : ℝ} {D : ℕ} (hr : 100 ≤ R) (hd : 0 < D)
    (hh : R^30*D ≤ H) (hlog : 1 + Real.log (8*H) ≤ R^3)
    {s : Finset Pair} (hs : InSquare H s) (hsec : Slices s) (p : Coeff) (g : Pair → ℂ)
    (hg : ∀ t, ‖g t‖ ≤ 1)
    (hl : H^2 ≤ 8*R*‖∑ w ∈ s, g (group D w)*phase (p.eval w.1 w.2)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^10 ∧
      NearZ (((q:ℝ)*D^2)*p.a) (R^9*D^2/H^2) := by
  have hr₀ : 0 < R := by linarith
  have hd₀ : 0 < (D:ℝ) := by positivity
  have hd₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hh₁ : (D:ℝ) ≤ H := (le_mul_of_one_le_left hd₀.le
    (one_le_pow₀ (show 1 ≤ R by linarith))).trans hh
  have hh₀ := hd₀.trans_le hh₁
  obtain ⟨t,ht,hg'⟩ := tile_large (hd₁.trans hh₁) hr hd hs p g hg hl
  obtain ⟨A,L,y,c,hL,he⟩ := prog_phase hd hh₁ hs hsec p ht
  rw [he] at hg'
  have hv : 1000 ≤ R^3 := le_trans (by norm_num : (1000:ℝ) ≤ 100^3)
    (pow_le_pow_left₀ (by positivity) hr _)
  have h₁ : (R^3)^10 ≤ 4*H/D := by
    rw [← pow_mul,show (3:ℕ)*10 = 30 by decide,le_div_iff₀ hd₀]
    linarith only [hh,hh₀]
  have h₂ : 1 + Real.log (2*(4*H/D)) ≤ R^3 := by
    refine le_trans (add_le_add le_rfl (Real.log_le_log (by positivity) ?_)) hlog
    have h₃ := div_le_self (by positivity : 0 ≤ 4*H) hd₁
    linarith only [h₃]
  obtain ⟨q,hq,hq',he'⟩ := B5 hv h₁ h₂ hL hg'
  refine ⟨q,hq,?_,?_⟩
  · rw [← pow_mul,show (3:ℕ)*3 = 9 by decide] at hq'
    rw [show (10:ℕ) = 9+1 by decide,pow_succ]
    refine hq'.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ R by linarith) (by positivity)
  · rw [mul_assoc]
    refine ⟨_,he'.trans ?_⟩
    rw [← pow_mul,show (3:ℕ)*3 = 9 by decide]
    field_simp
    norm_num

end IndependentPowerAudit.Model

end

end

/-! ## ModelRadial -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Extract one denominator per dense set of slopes.  A horizontal
   family alone suffices because only the radial coefficient is needed. -/
theorem common_q {K R H : ℝ} {D : ℕ} (hr : 100 ≤ R)
    {s : Finset Pair} (hs : DenseBox s K (R^5))
    (f : Pair → ℝ) (h : ∀ z ∈ s, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^10 ∧
      NearZ (((q:ℝ)*D^2)*f z) (R^9*D^2/H^2)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^10 ∧ ∃ t : Finset Pair, DenseBox t K (R^15) ∧
      ∀ z ∈ t, NearZ (((q:ℝ)*D^2)*f z) (R^9*D^2/H^2) := by
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  let Q (z : Pair) : ℕ := if hz : z ∈ s then (h z hz).choose else 1
  have hf (z : Pair) (hz : z ∈ s) :
      0 < Q z ∧ (Q z:ℝ) ≤ R^10 ∧ NearZ (((Q z:ℝ)*D^2)*f z) (R^9*D^2/H^2) := by
    unfold Q
    rw [dite_eq_left hz]
    exact (h z hz).choose_spec
  let u := Icc 1 ⌊R^10⌋₊
  have hmap : Set.MapsTo Q ↑s ↑u :=
    fun z hz => mem_Icc.mpr ⟨(hf z hz).1,Nat.le_floor (hf z hz).2.1⟩
  have hne : u.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor
    (by rw [Nat.cast_one];exact one_le_pow₀ hr1)⟩⟩
  let v (q : ℕ) := s.filter (fun z => Q z = q)
  obtain ⟨q,hq,hmax⟩ := exists_max_image u (fun q => (v q).card) hne
  have hq' := mem_Icc.mp hq
  refine ⟨q,hq'.1,(Nat.le_floor_iff (by positivity)).mp hq'.2,v q,?_,?_⟩
  · refine ⟨hs.1.trans ?_,fun z hz => hs.2 z (mem_filter.mp hz).1⟩
    have hc : s.card ≤ u.card*(v q).card := by
      rw [card_eq_sum_card_fiberwise hmap]
      apply (sum_le_card_nsmul u _ (v q).card hmax).trans
      rw [smul_eq_mul]
    have hu : (u.card:ℝ) ≤ R^10 := by simpa [u,Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ R^10)
    calc
      _ ≤ R^5*((u.card:ℝ)*(v q).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ R^5*(R^10*(v q).card) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
      _ = _ := by ring
  · intro z hz
    obtain ⟨hs',he⟩ := mem_filter.mp hz
    rw [← he]
    exact (hf z hs').2.2

def lineAvg (n D : ℕ) (p : Pair → Coeff) (s : Pair → Finset Pair) (g : Pair → Pair → ℂ) :=
  (∑ z ∈ slopes n, ∑ w ∈ s z, g z (group D w) * phase ((p z).eval w.1 w.2)) / ((sample n).card:ℂ)

theorem over_slopes {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {R : ℝ}
    (hr : 100 ≤ R) (hc : Cap n R) {D : ℕ} (hd : 0 < D)
    (hh : R^30*D ≤ 2*radius n) (hlog : 1 + Real.log (8*(2*radius n)) ≤ R^3)
    (p : Pair → Coeff) (T : Pair → Finset Pair) (g : Pair → Pair → ℂ)
    (hT : ∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z))
    (hg : ∀ z ∈ slopes n, ∀ t, ‖g z t‖ ≤ 1)
    (hlarge : R⁻¹ < ‖lineAvg n D p T g‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^10 ∧ ∃ t : Finset Pair, DenseBox t (K n) (R^15) ∧
      ∀ z ∈ t, NearZ (((q:ℝ)*D^2)*(p z).a) (R^9*D^2/(2*radius n)^2) := by
  let f (z : Pair) := ∑ w ∈ T z, g z (group D w) * phase ((p z).eval w.1 w.2)
  have hf (z : Pair) (hz : z ∈ slopes n) : ‖f z‖ ≤ ((lifts n).card:ℝ) := by
    apply (norm_sum_le _ _).trans
    trans ∑ _ ∈ T z, (1:ℝ)
    · apply sum_le_sum
      intro w _
      rw [norm_mul,phase_norm,mul_one]
      exact hg z hz _
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (hT z hz).1
  have hr0 : 0 < R := by linarith
  have hp := sample_positive hn hk hr0.le hc
  rw [lineAvg,norm_div,Complex.norm_natCast,lt_div_iff₀ hp,← div_eq_inv_mul,
    div_lt_iff₀ hr0,mul_comm _ R] at hlarge
  have hmass : ((sample n).card:ℝ) ≤ R*(∑ z ∈ slopes n, ‖f z‖) :=
    hlarge.le.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr0.le)
  have hr1 : 1 ≤ radius n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n),show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have h0 : (2*radius n)^2 ≤ 4*((lifts n).card:ℝ) := by
    nlinarith [many_lifts n]
  have hpos : 0 < ((lifts n).card:ℝ) := by nlinarith
  rw [sample,card_map,card_product,Nat.cast_mul] at hmass
  let s := (slopes n).filter (fun z => (2*radius n)^2 ≤ 8*R*‖f z‖)
  have hcount : ((slopes n).card:ℝ) ≤ 2*R*(s.card:ℝ) :=
    dense_large_rows hpos hr0 h0 f hf hmass
  refine common_q hr (s:=s) ⟨?_,?_⟩ (fun z => (p z).a) ?_
  · apply (slopes_lower n hn hk hr0.le hc).trans
    apply (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 4*R)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h3 : 8 ≤ R^3 := le_trans (by norm_num : (8:ℝ) ≤ 100^3)
      (pow_le_pow_left₀ (by positivity) hr 3)
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg R)]
  · intro z hz
    have h := (slope_bounds (mem_filter.mp hz).1).2.2
    rw [modulus_real,lengthSq] at h
    constructor
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.2:ℝ)]
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.1:ℝ)]
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact large_weighted hr hd hh hlog (sublift_square (hT z hz).1) (hT z hz).2
      (p z) (g z) (hg z hz) he


/- The horizontal leading coefficient may have a slope-dependent perturbation,
   including all real angular rotations of the two slow phases. -/
set_option maxRecDepth 4096 in
theorem remove_slow {A B H R : ℝ} (hr : 100 ≤ R) {q D : ℕ}
    (hq : (q:ℝ) ≤ R^10) (hd : (D:ℝ) ≤ R^800)
    (hAB : |A-B| ≤ R^100/H^2)
    (h : NearZ (((q:ℝ)*D^2)*A) (R^9*D^2/H^2)) :
    NearZ (((q:ℝ)*D^2)*B) (R^1712/H^2) := by
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  have hD : (D:ℝ)^2 ≤ R^1600 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hd 2
  have hqD : (q:ℝ) * D^2 ≤ R^1610 := by
    simpa only [← pow_add] using mul_le_mul hq hD (by positivity) (by positivity)
  apply (abs_sub_le _ ((q:ℝ)*D^2*A) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*D^2),abs_sub_comm B]
  refine (add_le_add (mul_le_mul hqD hAB (abs_nonneg _) (by positivity)) ha).trans ?_
  rw [← mul_div_assoc,← add_div,← pow_add]
  apply div_le_div_of_nonneg_right _ (sq_nonneg H)
  have h₁ : R^9*D^2 ≤ R^1710 := by
    apply (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ R^9)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  have h₂ : (2:ℝ) ≤ R^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ R^1710)
  rw [← pow_add] at h₃
  change R^1710+R^9*D^2 ≤ R^1712
  rw [mul_two] at h₃
  exact (add_le_add le_rfl h₁).trans h₃

set_option maxRecDepth 4096 in
theorem radial_extract {n K H R ξ : ℝ} (hn : 0 < n) (hk : 1000*R^15 ≤ K)
    (hr : 100 ≤ R) (hkn : n ≤ K*H) (ht : K^8*(R^1712/H^2) ≤ 1)
    {q D : ℕ} (hq : 0 < q) (hd : 0 < D)
    (hq' : (q:ℝ) ≤ R^10) (hd' : (D:ℝ) ≤ R^800)
    {s : Finset Pair} (hs : DenseBox s K (R^15))
    (h : ∀ z ∈ s, NearZ (((q:ℝ)*D^2)*(ξ*lengthSq z)) (R^1712/H^2)) :
    Accurate ξ (R^2000) (R^2000/n^2) := by
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hu : 100000000 ≤ R^15 :=
    le_trans (by norm_num : (100000000:ℝ) ≤ 100^15) (pow_le_pow_left₀ (by positivity) hr 15)
  let m : ℕ := q*D^2
  have hm : 0 < m := by unfold m; positivity
  have hm' : (m:ℝ) ≤ R^1610 := by
    unfold m
    push_cast
    apply (mul_le_mul hq' (pow_le_pow_left₀ (by positivity) hd' 2)
      (by positivity) (by positivity)).trans
    rw [← pow_mul,← pow_add]
  let a := (m:ℝ)*ξ
  have h₀ (z : Pair) (hz : z ∈ s) :
      NearZ (a*z.1^2+(0:ℝ)*z.1*z.2+a*z.2^2) (R^1712/H^2) := by
    convert h z hz using 1
    simp only [a,m,lengthSq]
    push_cast
    ring
  have hc := ((three_directions hu hk (by positivity) ht hs h₀).1).unscale hm
  refine hc.mono ?_ ?_
  · apply (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (R^15)^4)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  · rw [← mul_div_assoc,div_div,mul_comm (H^2),← mul_pow,← pow_mul,← pow_add]
    exact div_le_div₀ (by positivity) (pow_le_pow_right₀ hr1 (by decide)) (by positivity)
      (pow_le_pow_left₀ hn.le hkn 2)


def gain (n : ℕ) := Rscale n^110

set_option maxRecDepth 4096 in
theorem gain_scales : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ 100 ≤ gain n ∧ Cap n (gain n) ∧ 8 ≤ K n ∧
    1000*(gain n)^15 ≤ K n ∧ (gain n)^830 ≤ 2*radius n ∧
    1 + Real.log (8*(2*radius n)) ≤ (gain n)^3 ∧
    K n^8*((gain n)^1712/(2*radius n)^2) ≤ 1 := by
  have hcmp : ∀ᶠ n : ℕ in atTop, (gain n)^1712 ≤ K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold gain Rscale K
    rw [← pow_mul,← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  filter_upwards [detection_scales,hcmp,eventually_ge_atTop 1] with n h hcmp hn
  obtain ⟨hr,hk,hc,_,hlog,_,hscale⟩ := h
  have hr₀ : 1 ≤ Rscale n := by linarith
  have hm : Rscale n ≤ gain n := le_self_pow₀ hr₀ (by decide)
  have hr₁ : 1 ≤ gain n := hr₀.trans hm
  have hk₁ : 1 ≤ K n := by linarith
  have hh : 0 < 2 * radius n := by unfold radius; positivity
  rw [← mul_div_assoc,div_le_iff₀ hh,one_mul] at hscale
  have hh₀ : K n^10 ≤ 2*radius n :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr₀)).trans hscale
  have hh₁ : 1 ≤ 2*radius n := (one_le_pow₀ hk₁).trans hh₀
  refine ⟨hn,hr.trans hm,fun m hp hl => (hc m hp hl).trans hm,hk,?_,?_,?_,?_⟩
  · have ht : (1000:ℝ) ≤ (gain n)^2 := by nlinarith only [hr.trans hm]
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (gain n)^15)).trans
    rw [← pow_add]
    exact (pow_le_pow_right₀ hr₁ (by decide)).trans hcmp
  · exact ((pow_le_pow_right₀ hr₁ (by decide)).trans hcmp).trans
      ((le_self_pow₀ hk₁ (by decide)).trans hh₀)
  · exact hlog.trans (pow_le_pow_left₀ (by linarith) hm 3)
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ K n^8)).trans
    rw [← pow_succ]
    exact ((pow_le_pow_right₀ hk₁ (by decide)).trans hh₀).trans (le_self_pow₀ hh₁ (by decide))

def close (n : ℕ) (ξ : ℝ) :=
  Accurate ξ (Rscale n^220000) (Rscale n^220000/(n:ℝ)^2)

set_option maxRecDepth 4096 in
theorem separated : ∀ᶠ n : ℕ in atTop, ∀ (D : ℕ) (ξ : ℝ)
    (p : Pair → Coeff) (T : Pair → Finset Pair) (g : Pair → Pair → ℂ),
    0 < D → (D:ℝ) ≤ Rscale n^80100 →
    (∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z)) →
    (∀ z ∈ slopes n, ∀ t, ‖g z t‖ ≤ 1) →
    (∀ z : Pair, |(z.1:ℝ)| ≤ 2*K n → |(z.2:ℝ)| ≤ 2*K n →
      |(p z).a-ξ*lengthSq z| ≤ Rscale n^11000/(2*radius n)^2) →
    ¬ close n ξ → ‖lineAvg n D p T g‖ ≤ (Rscale n^110)⁻¹ := by
  filter_upwards [gain_scales,detection_scales] with n hs h'
  obtain ⟨hn,hr,hc,hk,hu,hh,hlog,ht⟩ := hs
  have hr₀ : 1 ≤ Rscale n := by linarith only [h'.1]
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn : (n:ℝ) ≤ K n * (2*radius n) := by linarith only [scale_product n hn,hn₀]
  intro D ξ p T g hd hD hT hg hp hξ
  by_contra! hlarge
  apply hξ
  have hb : (D:ℝ) ≤ (gain n)^800 := by
    unfold gain
    rw [← pow_mul]
    exact hD.trans (pow_le_pow_right₀ hr₀ (by decide))
  have hb' : (gain n)^30*D ≤ 2*radius n := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (gain n)^30)).trans
    rw [← pow_add]
    exact hh
  obtain ⟨q,hq,hq',s,hbox,hgrid⟩ := over_slopes hn hk hr hc hd hb' hlog p T g hT hg hlarge
  unfold close
  have hx : (gain n)^2000 = Rscale n^220000 := by unfold gain; rw [← pow_mul]
  rw [← hx]
  refine radial_extract hn₀ hu hr hkn ht hq hd hq' hb hbox ?_
  intro z hz
  have h := hp z (hbox.2 z hz).1 (hbox.2 z hz).2
  refine remove_slow hr hq' hb ?_ (hgrid z hz)
  unfold gain
  rw [← pow_mul]
  exact h

end IndependentPowerAudit.Model

end

end

/-! ## ModelOsc -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- A single plane test and its associated functions on the sample. -/
abbrev Test := Label → ℂ

structure Atom where
  p : Coeff
  region : Set RealPair
  convex : Convex ℝ region

open Classical in
def Atom.eval (A : Atom) (x y : ℝ) : ℂ :=
  if (x,y) ∈ A.region then phase (A.p.eval x y) else 0

def Atom.input (A : Atom) : Test := fun s => A.eval s.x s.y
def Atom.output (A : Atom) : Test := fun s => A.eval s.u s.v

def Atom.slow (A : Atom) (n : ℕ) (ξ : ℝ) :=
  let E := Rscale n^10500/(n:ℝ)^2
  |A.p.a-ξ| ≤ E ∧ |A.p.b-ξ| ≤ E ∧ |A.p.c| ≤ E

def Atom.neg (A : Atom) : Atom :=
  ⟨⟨-A.p.a,-A.p.b,-A.p.c,-A.p.l,-A.p.m⟩,A.region,A.convex⟩

def zeroP : Coeff := ⟨0,0,0,0,0⟩
def unit : Atom := ⟨zeroP,Set.univ,convex_univ⟩

theorem eval_unit (x y : ℝ) : unit.eval x y = 1 := by
  simp [unit,Atom.eval,Coeff.eval,zeroP,phase]

theorem eval_neg (A : Atom) (x y : ℝ) : A.neg.eval x y = conj (A.eval x y) := by
  have he : A.neg.p.eval x y = -(A.p.eval x y) := by
    simp only [Atom.neg,Coeff.eval]
    ring
  unfold Atom.eval
  rw [he]
  by_cases h : (x,y) ∈ A.region
  · rw [ite_eq_left (show (x,y) ∈ A.neg.region from h),ite_eq_left h,phase_neg]
  · rw [ite_eq_right (show (x,y) ∉ A.neg.region from h),ite_eq_right h,map_zero]

theorem eval_norm (A : Atom) (x y : ℝ) : ‖A.eval x y‖ ≤ 1 := by
  unfold Atom.eval
  split <;> simp [phase_norm]

def E (n : ℕ) (u : Test) := (∑ s ∈ sample n, u s) / ((sample n).card:ℂ)

theorem E_product (n : ℕ) (u : Test) :
    E n u = (∑ z ∈ slopes n, ∑ w ∈ lifts n, u (label z w)) / ((sample n).card:ℂ) := by
  unfold E
  unfold sample
  rw [sum_map,sum_product]
  rfl

def corr (n : ℕ) (u v : Test) := E n (fun s => u s * conj (v s))

theorem corr_eq (n : ℕ) (A B : Atom) :
    corr n A.input B.output = clippedSum n A.p B.p A.region B.region := by
  classical
  rw [corr,E_product,clippedSum,crossSum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [clip,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  simp only [Atom.input,Atom.output,Atom.eval,imageZ_label,imageW_label,sub_eq_add_neg,phase_add,
    phase_neg]
  split_ifs <;> simp_all

def mulcorr (n : ℕ) (u v G : Test) := E n (fun s => G s * (u s * conj (v s)))

def weighted (n : ℕ) (G : Test) : Prop :=
  ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ Rscale n^80100 ∧
    ∃ g : Pair → Pair → ℂ, (∀ z ∈ slopes n, ∀ t, ‖g z t‖ ≤ 1) ∧
    ∀ z ∈ slopes n, ∀ w ∈ lifts n, G (label z w) = g z (group D w)

def diff (p r : Coeff) : Coeff := ⟨p.a-r.a,p.b-r.b,p.c-r.c,p.l-r.l,p.m-r.m⟩

theorem diff_eval (p r : Coeff) (x y : ℝ) :
    (diff p r).eval x y = p.eval x y - r.eval x y := by
  simp only [diff,Coeff.eval]
  ring

theorem mulcorr_eq {n D : ℕ} {G : Test} {g : Pair → Pair → ℂ}
    (hG : ∀ z ∈ slopes n, ∀ w ∈ lifts n, G (label z w) = g z (group D w))
    (A B : Atom) :
    mulcorr n A.input B.input G =
      lineAvg n D (differ (diff A.p B.p) zeroP) (clip n (A.region ∩ B.region) Set.univ) g := by
  classical
  rw [mulcorr,E_product,lineAvg]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [clip,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hz0 (x y : ℝ) : zeroP.eval x y = 0 := by simp [zeroP,Coeff.eval]
  simp only [Atom.input,Atom.eval,imageZ_label,Set.mem_univ,Set.mem_inter_iff,and_true,
    hG z hz w hw,differ_eval,hz0,sub_zero,diff_eval]
  simp only [sub_eq_add_neg,phase_add,phase_neg]
  split_ifs <;> simp_all


theorem delta_pair {x y a b T : ℝ} (hx : |x-a| ≤ T) (hy : |y-b| ≤ T) :
    |(x-y)-(a-b)| ≤ 2*T := by
  rw [show x-y-(a-b) = x-a-(y-b) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem delta_bound {x y z k j K T : ℝ}
    (hx : |x| ≤ 2*T) (hy : |y| ≤ 2*T) (hz : |z| ≤ 2*T)
    (hk : |k| ≤ 2*K) (hj : |j| ≤ 2*K) :
    |x*k^2 + y*j^2 - z*k*j| ≤ 24*T*K^2 := by
  have ht : 0 ≤ T := by linarith only [(abs_nonneg x).trans hx]
  have hK : 0 ≤ K := by linarith only [(abs_nonneg k).trans hk]
  have hl {a b : ℝ} (ha : |a| ≤ 2*T) (hb : |b| ≤ 2*K) : |a * b^2| ≤ 2*T*(2*K)^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity) (by positivity)
  have hm : |z*k*j| ≤ 2*T*(2*K)^2 := by
    rw [mul_assoc,abs_mul,abs_mul,sq]
    exact mul_le_mul hz (mul_le_mul hk hj (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hl hx hk) (hl hy hj))) hm).trans ?_)
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
theorem slow_difference {n : ℕ} (hn : 0 < n) (hR : 100 ≤ Rscale n)
    {ξ ψ : ℝ} {A B : Atom} (hA : A.slow n ξ) (hB : B.slow n ψ)
    (z : Pair) (hk : |(z.1:ℝ)| ≤ 2*K n) (hj : |(z.2:ℝ)| ≤ 2*K n) :
    |(differ (diff A.p B.p) zeroP z).a - (ξ-ψ)*lengthSq z| ≤
      Rscale n^11000/(2*radius n)^2 := by
  let U := Rscale n^10500/(n:ℝ)^2
  have hx := delta_pair hA.1 hB.1
  have hy := delta_pair hA.2.1 hB.2.1
  have hz : |A.p.c-B.p.c| ≤ 2*U := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hA.2.2 hB.2.2)
  have hb := delta_bound hx hy hz hk hj
  have he : (differ (diff A.p B.p) zeroP z).a - (ξ-ψ)*lengthSq z =
      (A.p.a-B.p.a-(ξ-ψ))*z.1^2 + (A.p.b-B.p.b-(ξ-ψ))*z.2^2 -
        (A.p.c-B.p.c)*z.1*z.2 := by
    simp only [differ,diff,zeroP,lengthSq]
    ring
  rw [he]
  refine hb.trans ?_
  have hr : 0 < radius n := by unfold radius; positivity
  have hK : 0 < K n := by unfold K; positivity
  have h₀ : 1 ≤ Rscale n := by linarith
  have hl : (96:ℝ) ≤ Rscale n^500 :=
    le_trans (by linarith : 96 ≤ Rscale n) (le_self_pow₀ h₀ (by decide))
  change 24*U*K n^2 ≤ _
  unfold U
  have he' : 24*(Rscale n^10500/(n:ℝ)^2)*K n^2 =
      Rscale n^10500*96/(2*radius n)^2 := by
    rw [← scale_product n hn]
    field_simp
    ring
  rw [he']
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ Rscale n^10500)).trans ?_
  rw [← pow_add]

def Profiles (n : ℕ) (ξ : ℝ) : Set Test :=
  {u | ∃ A : Atom, A.slow n ξ ∧ u = A.input}

theorem osc : ∀ᶠ n : ℕ in atTop, ∀ ξ ψ : ℝ, ¬ close n (ξ-ψ) →
    ∀ u ∈ Profiles n ξ, ∀ v ∈ Profiles n ψ, ∀ G : Test, weighted n G →
    ‖mulcorr n u v G‖ ≤ (Rscale n^110)⁻¹ := by
  filter_upwards [separated,detection_scales,eventually_ge_atTop 1] with n h h' hn
  rintro ξ ψ hξ _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ G ⟨D,hD,hD',g,hg,hG⟩
  rw [mulcorr_eq hG]
  exact h D (ξ-ψ) _ _ _ hD hD'
    (fun _ _ => clip_slices (A.convex.inter B.convex) convex_univ _ _)
    hg (slow_difference hn h'.1 hA hB) hξ

end IndependentPowerAudit.Model

end

end

/-! ## ModelMix -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Separate angular averaging and the residue tail. The number of angles
   never occurs in any of these estimates. -/
def IsProfile (n : ℕ) (ξ : ℝ) (u : Test) : Prop :=
  u ∈ closedConvexHull ℝ (Profiles n ξ)

theorem hull_norm {S : Set Test} {C : ℝ} {u : Test} (hu : u ∈ closedConvexHull ℝ S)
    (f : Test → ℂ) (hf : Continuous f)
    (hlin : ∀ x y : Test, ∀ a b : ℝ,
      f (a • x + b • y) = (a:ℂ)*f x+(b:ℂ)*f y)
    (h : ∀ x ∈ S, ‖f x‖ ≤ C) : ‖f u‖ ≤ C := by
  let B := {x | ‖f x‖ ≤ C}
  have hc : Convex ℝ B := by
    intro x hx y hy a b ha hb he
    change ‖f x‖ ≤ C at hx
    change ‖f y‖ ≤ C at hy
    change ‖f (a • x + b • y)‖ ≤ C
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans ?_
    rw [← add_mul,he,one_mul]
  have hcl : IsClosed B := isClosed_le hf.norm continuous_const
  exact closedConvexHull_min (fun x hx => h x hx) hc hcl hu

theorem profile_norm {n : ℕ} {ξ : ℝ} {u : Test} (h : IsProfile n ξ u)
    (s : Label) : ‖u s‖ ≤ 1 := by
  refine hull_norm h (fun v => v s) (by fun_prop) ?_ ?_
  · intro x y a b
    simp [Complex.real_smul]
  · rintro _ ⟨A,_,rfl⟩
    exact eval_norm _ _ _

theorem E_lin (n : ℕ) (a b : ℂ) (u v : Test) :
    E n (fun s => a*u s+b*v s) = a*E n u + b*E n v := by
  simp only [E,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem mulcorr_lin₁ (n : ℕ) (v G : Test) (x y : Test) (a b : ℝ) :
    mulcorr n (a • x + b • y) v G = (a:ℂ)*mulcorr n x v G+(b:ℂ)*mulcorr n y v G := by
  unfold mulcorr
  rw [← E_lin]
  congr 1
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  ring

theorem mulcorr_lin₂ (n : ℕ) (u G : Test) (x y : Test) (a b : ℝ) :
    mulcorr n u (a • x + b • y) G = (a:ℂ)*mulcorr n u x G+(b:ℂ)*mulcorr n u y G := by
  unfold mulcorr
  rw [← E_lin]
  congr 1
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,map_add,map_mul,Complex.conj_ofReal]
  ring

theorem osc_profiles : ∀ᶠ n : ℕ in atTop, ∀ ξ ψ : ℝ, ¬ close n (ξ-ψ) →
    ∀ u v : Test, IsProfile n ξ u → IsProfile n ψ v → ∀ G : Test, weighted n G →
    ‖mulcorr n u v G‖ ≤ (Rscale n^110)⁻¹ := by
  filter_upwards [osc] with n hn
  intro ξ ψ hξ u v hu hv G hG
  refine hull_norm hu (fun x => mulcorr n x v G) (by unfold mulcorr E; fun_prop)
    (mulcorr_lin₁ n v G) ?_
  intro x hx
  refine hull_norm hv (fun y => mulcorr n x y G) (by unfold mulcorr E; fun_prop)
    (mulcorr_lin₂ n x G) ?_
  exact fun y hy => hn ξ ψ hξ x hx y hy G hG


theorem E_norm (n : ℕ) (G : Test) :
    ‖E n G‖ ≤ average (sample n) (fun s => ‖G s‖) := by
  rw [E,average,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem E_bound (n : ℕ) (G : Test) (hG : ∀ s, ‖G s‖ ≤ 1) : ‖E n G‖ ≤ 1 := by
  refine (E_norm n G).trans ?_
  unfold average
  have hs := sum_le_sum (s := sample n) (fun s _ => hG s)
  rw [sum_const,nsmul_eq_mul,mul_one] at hs
  exact div_le_one_of_le₀ hs (by positivity)

theorem mulcorr_sum (n : ℕ) (u v : Test) (G : ℕ → Test) (m : ℕ) :
    mulcorr n u v (fun s => ∑ i ∈ range m, G i s) =
      ∑ i ∈ range m, mulcorr n u v (G i) := by
  simp only [mulcorr,E,sum_mul,← sum_div]
  rw [sum_comm]

theorem mulcorr_tail {n : ℕ} {u v : Test} (hu : ∀ s, ‖u s‖ ≤ 1)
    (hv : ∀ s, ‖v s‖ ≤ 1) (G H : Test) :
    ‖mulcorr n u v G - mulcorr n u v H‖ ≤ average (sample n) (fun s => ‖G s-H s‖) := by
  have he : mulcorr n u v G - mulcorr n u v H = mulcorr n u v (fun s => G s - H s) := by
    simp only [mulcorr,E,sub_mul,sum_sub_distrib,sub_div]
  rw [he,mulcorr]
  refine (E_norm _ _).trans ?_
  unfold average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro s _
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left
    (norm_nonneg _) (hu _)).trans (hv _))

def Split (n : ℕ) (G : Test) : Prop :=
  ∃ m : ℕ, (m:ℝ) ≤ Rscale n^100 ∧ ∃ H : ℕ → Test,
    (∀ i ∈ range m, weighted n (H i)) ∧
    average (sample n) (fun s => ‖G s - ∑ i ∈ range m, H i s‖) ≤ (Rscale n)⁻¹

structure Image (n : ℕ) (ξ : ℝ) where
  U : Test
  V : Test
  prof : IsProfile n ξ U
  norm : ∀ s, ‖V s‖ ≤ 1

def Image.eval {n : ℕ} {ξ : ℝ} (A : Image n ξ) : Test := fun s => A.V s * A.U s

theorem Image.bound {n : ℕ} {ξ : ℝ} (A : Image n ξ) (s : Label) : ‖A.eval s‖ ≤ 1 := by
  rw [Image.eval,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (A.norm _)).trans (profile_norm A.prof _)

theorem Image.factor {n : ℕ} {ξ ψ : ℝ} (A : Image n ξ) (B : Image n ψ) :
    corr n A.eval B.eval = mulcorr n A.U B.U (fun s => A.V s * conj (B.V s)) := by
  unfold corr mulcorr
  congr 1
  funext s
  simp only [Image.eval,map_mul]
  ring

set_option maxRecDepth 4096 in
theorem separated_images : ∀ᶠ n : ℕ in atTop,
    ∀ (ξ ψ : ℝ), ¬ close n (ξ-ψ) → ∀ (A : Image n ξ) (B : Image n ψ),
    Split n (fun s => A.V s * conj (B.V s)) →
    ‖corr n A.eval B.eval‖ ≤ 2*(Rscale n)⁻¹ := by
  filter_upwards [osc_profiles,detection_scales] with n h h'
  intro ξ ψ hξ A B hsp
  let G : Test := fun s => A.V s * conj (B.V s)
  obtain ⟨m,hm,H,hH,ht⟩ := hsp
  have hr : 1 ≤ Rscale n := by linarith only [h'.1]
  have hr0 : 0 < Rscale n := by linarith
  have hn (i : ℕ) (hi : i ∈ range m) : ‖mulcorr n A.U B.U (H i)‖ ≤ (Rscale n^110)⁻¹ :=
    h ξ ψ hξ A.U B.U A.prof B.prof (H i) (hH i hi)
  let L : Test := fun s => ∑ i ∈ range m, H i s
  have h₁ : ‖mulcorr n A.U B.U G - mulcorr n A.U B.U L‖ ≤ (Rscale n)⁻¹ :=
    (mulcorr_tail (profile_norm A.prof) (profile_norm B.prof) G L).trans ht
  have h₂ : ‖mulcorr n A.U B.U L‖ ≤ (Rscale n)⁻¹ := by
    unfold L
    rw [mulcorr_sum]
    refine ((norm_sum_le _ _).trans (sum_le_sum hn)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (Rscale n^110)⁻¹)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hr0,
      ← pow_succ]
    exact pow_le_pow_right₀ hr (by decide)
  rw [Image.factor,two_mul]
  exact (norm_le_norm_sub_add (mulcorr n A.U B.U G) (mulcorr n A.U B.U L)).trans
    (add_le_add h₁ h₂)

end IndependentPowerAudit.Model

end

end

/-! ## ModelAtom -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Only rectangular supports and diagonal quadratic forms are required for
   real tensor atoms.  The anchored mixtures themselves allow all convex cuts. -/

def window (n : ℕ) : Set RealPair := Set.Icc ((1:ℝ),(1:ℝ)) ((n:ℝ),(n:ℝ))

theorem convex_window (n : ℕ) : Convex ℝ (window n) := convex_Icc _ _

def admissible (n : ℕ) (A : Atom) :=
  A.p.c = 0 ∧ (A.region = window n ∨ A.region = Set.univ)

def internal (n : ℕ) (A : Atom) :=
  InternalTests A.p (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2) (Rscale n^10000/n)

theorem unit_admissible (n : ℕ) : admissible n unit := ⟨rfl,.inr rfl⟩

theorem negate_allowed {n : ℕ} {A : Atom} (h : admissible n A) : admissible n A.neg :=
  ⟨by simp [Atom.neg,h.1],h.2⟩

theorem negate_internal {n : ℕ} {A : Atom} (h : internal n A) : internal n A.neg := by
  obtain ⟨ha,hc,hl,hm⟩ := h
  refine ⟨?_,hc.neg,hl.neg,hm.neg⟩
  simp only [Atom.neg]
  convert ha.neg using 1
  ring

theorem atom_double_neg (A : Atom) : A.neg.neg = A := by
  cases A
  simp [Atom.neg]

theorem neg_iff {n : ℕ} (A : Atom) : internal n A.neg ↔ internal n A := by
  constructor
  · intro h
    simpa only [atom_double_neg] using negate_internal h
  · exact negate_internal

theorem unit_internal {n : ℕ} (h : 1 ≤ Rscale n) : internal n unit := by
  have he (u : ℝ) (hu : 0 ≤ u) : Accurate 0 (Rscale n^10000) u := by
    refine ⟨1,by decide,by rw [Int.cast_one];exact one_le_pow₀ h,0,?_⟩
    simpa using hu
  simp only [internal,unit,zeroP,InternalTests,sub_zero]
  exact ⟨he _ (by positivity),he _ (by positivity),he _ (by positivity),he _ (by positivity)⟩

structure LocalData (n : ℕ) where
  proj : ∀ A : Atom, Image n A.p.a
  one : ∀ s, (proj unit).eval s = 1
  neg : ∀ A, admissible n A → internal n A → ∀ s, (proj A.neg).eval s = conj ((proj A).eval s)
  residue : ∀ A B, admissible n A → internal n A → admissible n B → internal n B →
    Split n (fun s => (proj A).V s * conj ((proj B).V s))
  transfer : ∀ A B, admissible n A → internal n A → admissible n B → internal n B →
    close n (A.p.a - B.p.a) →
    ‖corr n A.input B.output - corr n (proj A).eval (proj B).eval‖ ≤ (Rscale n)⁻¹

open Classical in
def chosen {n : ℕ} (M : LocalData n) (A : Atom) : Test :=
  if internal n A then (M.proj A).eval else 0

theorem chosen_neg {n : ℕ} (M : LocalData n) {A : Atom} (hA : admissible n A) (s : Label) :
    chosen M A.neg s = conj (chosen M A s) := by
  classical
  simp only [chosen,neg_iff]
  split
  · exact M.neg A hA (by assumption) s
  · simp

theorem chosen_norm {n : ℕ} (M : LocalData n) (A : Atom) (s : Label) :
    ‖chosen M A s‖ ≤ 1 := by
  classical
  unfold chosen
  split
  · exact Image.bound _ _
  · simp

theorem chosen_unit {n : ℕ} (h : 1 ≤ Rscale n) (M : LocalData n) (s : Label) :
    chosen M unit s = 1 := by
  classical
  rw [chosen,ite_eq_left (unit_internal h),M.one]

theorem cross_detect : ∀ᶠ n : ℕ in atTop, ∀ A B : Atom,
    (Rscale n)⁻¹ < ‖corr n A.input B.output‖ →
      internal n A ∧ internal n B ∧ close n (A.p.a-B.p.a) := by
  filter_upwards [B4,detection_scales] with n h h'
  intro A B hlarge
  rw [corr_eq] at hlarge
  obtain ⟨hA,hB,hξ⟩ := h _ _ _ _ A.convex B.convex hlarge
  have hr : 1 ≤ Rscale n := by linarith only [h'.1]
  have hb : Rscale n^10000 ≤ Rscale n^220000 := pow_le_pow_right₀ hr (by decide)
  exact ⟨hA,hB,hξ.mono hb (div_le_div_of_nonneg_right hb (sq_nonneg _))⟩

structure PairModel (n : ℕ) where
  proj : Atom → Test
  norm : ∀ A s, ‖proj A s‖ ≤ 1
  one : ∀ s, proj unit s = 1
  neg : ∀ A, admissible n A → ∀ s, proj A.neg s = conj (proj A s)
  pair : ∀ A B, admissible n A → admissible n B →
    ‖corr n A.input B.output - corr n (proj A) (proj B)‖ ≤ 3*(Rscale n)⁻¹

theorem discarded {n : ℕ} (M : LocalData n) {A B : Atom}
    (h : ¬ (internal n A ∧ internal n B)) :
    corr n (chosen M A) (chosen M B) = 0 := by
  classical
  by_cases ha : internal n A
  · have hb : ¬ internal n B := fun hb => h ⟨ha,hb⟩
    simp [chosen,hb,corr,E]
  · simp [chosen,ha,corr,E]

theorem compare_pairs : ∀ᶠ n : ℕ in atTop, ∀ M : LocalData n,
    ∀ A B : Atom, admissible n A → admissible n B →
      ‖corr n A.input B.output - corr n (chosen M A) (chosen M B)‖ ≤ 3*(Rscale n)⁻¹ := by
  classical
  filter_upwards [cross_detect,separated_images,detection_scales] with n hdet hsep hscale
  intro M A B ha hb
  have h₀ : 0 ≤ (Rscale n)⁻¹ := by have := hscale.1; positivity
  have h₁ : (Rscale n)⁻¹ ≤ 3*(Rscale n)⁻¹ := by linarith only [h₀]
  by_cases h : internal n A ∧ internal n B
  · simp only [chosen,ite_eq_left h.1,ite_eq_left h.2]
    by_cases hξ : close n (A.p.a-B.p.a)
    · exact (M.transfer A B ha h.1 hb h.2 hξ).trans h₁
    · have h₂ : ‖corr n A.input B.output‖ ≤ (Rscale n)⁻¹ :=
        le_of_not_gt fun h' => hξ (hdet A B h').2.2
      have h₃ := hsep _ _ hξ (M.proj A) (M.proj B) (M.residue A B ha h.1 hb h.2)
      refine (norm_sub_le _ _).trans ?_
      linarith only [h₂,h₃]
  · rw [discarded M h,sub_zero]
    refine le_trans (le_of_not_gt ?_) h₁
    intro h'
    exact h ⟨(hdet A B h').1,(hdet A B h').2.1⟩

theorem pair_model : ∀ᶠ n : ℕ in atTop, Nonempty (LocalData n) → Nonempty (PairModel n) := by
  filter_upwards [compare_pairs,detection_scales] with n h h'
  rintro ⟨M⟩
  exact ⟨⟨chosen M,chosen_norm M,chosen_unit (by linarith only [h'.1]) M,
    fun _ ha => chosen_neg M ha,h M⟩⟩


end IndependentPowerAudit.Model

end

end

/-! ## ModelCos -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Passing from pairwise complex correlations to real tests.  The second
   comparison uses the negative atom, projected by the very same assignment. -/

structure RealAtom (n : ℕ) where
  a : Atom
  ha : admissible n a
  t : ℂ
  ht : ‖t‖ ≤ 1

namespace RealAtom

variable {n : ℕ}

def run (A : RealAtom n) (v : Test) := fun s => (A.t * v s).re
def input (A : RealAtom n) := A.run A.a.input
def output (A : RealAtom n) := A.run A.a.output
def project (M : PairModel n) (A : RealAtom n) := A.run (M.proj A.a)

theorem abs_mul_re {t z : ℂ} (ht : ‖t‖ ≤ 1) : |(t*z).re| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg z)

theorem abs_input (A : RealAtom n) (s : Label) : |A.input s| ≤ 1 :=
  (abs_mul_re A.ht).trans (eval_norm _ _ _)

theorem abs_project (M : PairModel n) (A : RealAtom n) (s : Label) : |project M A s| ≤ 1 :=
  (abs_mul_re A.ht).trans (M.norm _ _)

theorem real_product (u v z t : ℂ) :
    (z*u).re * (t*v).re = 1/2 * (((z*conj t)*(u*conj v)).re +
      ((z*t)*(u*conj (conj v))).re) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem real_corr (n : ℕ) (z : ℂ) (u v : Test) :
    average (sample n) (fun s => (z*(u s*conj (v s))).re) =
      (z * corr n u v).re := by
  rw [corr,E,← mul_div_assoc,mul_sum,Complex.div_natCast_re,Complex.re_sum]
  rfl

theorem expand (A B : RealAtom n) (u v v' : Test) (h : ∀ s, v' s = conj (v s)) :
    average (sample n) (fun s => A.run u s * B.run v s) =
      1/2 * (((A.t*conj B.t)*corr n u v).re + ((A.t*B.t)*corr n u v').re) := by
  have hv : v' = fun s => conj (v s) := funext h
  rw [hv]
  simp only [run,real_product,avg_mul,avg_add]
  rw [real_corr n _ u v,real_corr n _ u (fun s => conj (v s))]

theorem pair (M : PairModel n) (A B : RealAtom n) :
    |average (sample n) (fun s => A.input s * B.output s) -
      average (sample n) (fun s => project M A s * project M B s)| ≤ 3*(Rscale n)⁻¹ := by
  rw [input,output,project,project,expand A B A.a.input B.a.output B.a.neg.output (fun s => eval_neg _ _ _),
    expand A B _ _ _ (M.neg _ B.ha)]
  have h₁ : ‖A.t*conj B.t‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul A.ht B.ht (norm_nonneg _) zero_le_one
  have h₂ : ‖A.t*B.t‖ ≤ 1 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul A.ht B.ht (norm_nonneg _) zero_le_one
  have d₁ := (abs_mul_re h₁).trans (M.pair _ _ A.ha B.ha)
  have d₂ := (abs_mul_re h₂).trans (M.pair _ _ A.ha (negate_allowed B.ha))
  rw [mul_sub,Complex.sub_re] at d₁ d₂
  rw [abs_le] at d₁ d₂ ⊢
  constructor <;> linarith only [d₁,d₂]

def one (n : ℕ) : RealAtom n := ⟨unit,unit_admissible n,1,by simp⟩

theorem output_one (n : ℕ) (s : Label) : (one n).output s = 1 := by
  simp [one,output,run,Atom.output,eval_unit]

theorem project_one (M : PairModel n) (s : Label) : project M (one n) s = 1 := by
  simp [one,project,run,M.one]

theorem mean (M : PairModel n) (A : RealAtom n) :
    |average (sample n) A.input - average (sample n) (project M A)| ≤ 3*(Rscale n)⁻¹ := by
  simpa only [output_one,project_one,mul_one] using pair M A (one n)

end RealAtom


end IndependentPowerAudit.Model

end

end

/-! ## ModelWindow -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The real window has to encode precisely the zero extension of value.
   All real constants of the phases appear in scalars of modulus one. -/

theorem mem_window {n : ℕ} {x y : ℤ} :
    ((x:ℝ),(y:ℝ)) ∈ window n ↔ (x > 0 ∧ x ≤ (n:ℤ)) ∧ (y > 0 ∧ y ≤ (n:ℤ)) := by
  change (((1:ℝ) ≤ x ∧ (1:ℝ) ≤ y) ∧ ((x:ℝ) ≤ n ∧ (y:ℝ) ≤ n)) ↔ _
  norm_cast
  omega

theorem wave_value {n : ℕ} (a b c : ℝ) (x : ℤ) (hx : x > 0 ∧ x ≤ (n:ℤ)) :
    value (wave n a b c) x = Real.cos (a*(x:ℝ)^2+b*x+c) := by
  have he : (((x.toNat-1:ℕ):ℝ)+1) = x := by
    exact_mod_cast (show ((x.toNat-1:ℕ):ℤ)+1 = x by omega)
  simp only [value,dite_eq_left hx,wave,PiLp.toLp_apply,he]

theorem phase_re (x : ℝ) : (phase (x/(2*Real.pi))).re = Real.cos x := by
  rw [phase,← Complex.exp_ofReal_mul_I_re,← mul_assoc,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp : (2:ℂ)*Real.pi ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [div_mul_cancel₀ _ hp]

namespace RealAtom

def onWindow (n : ℕ) (a b c d e : ℝ) : RealAtom n :=
  ⟨⟨⟨a/(2*Real.pi),d/(2*Real.pi),0,b/(2*Real.pi),e/(2*Real.pi)⟩,window n,convex_window n⟩,
    ⟨rfl,.inl rfl⟩,phase (c/(2*Real.pi)),le_of_eq (phase_norm _)⟩

def xy {n : ℕ} (A : RealAtom n) (x y : ℤ) := (A.t * A.a.eval x y).re

theorem onWindow_xy {n : ℕ} (a b c d e : ℝ) (x y : ℤ) :
    (onWindow n a b c d e).xy x y =
      if (x > 0 ∧ x ≤ (n:ℤ)) ∧ (y > 0 ∧ y ≤ (n:ℤ)) then
        Real.cos (a*(x:ℝ)^2+b*x+d*(y:ℝ)^2+e*y+c)
      else 0 := by
  classical
  simp only [xy,onWindow,Atom.eval,mem_window]
  split
  · rw [← phase_add,← phase_re]
    congr 2
    simp only [Coeff.eval]
    ring
  · simp

theorem cos_product (a b : ℝ) :
    Real.cos a * Real.cos b = 1/2 * (Real.cos (a+b) + Real.cos (a-b)) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem wave_product (n : ℕ) (a b c d e f : ℝ) (x y : ℤ) :
    value (wave n a b c) x * value (wave n d e f) y =
      1/2 * ((onWindow n a b (c+f) d e).xy x y +
        (onWindow n a b (c-f) (-d) (-e)).xy x y) := by
  rw [onWindow_xy,onWindow_xy]
  split
  · next h =>
      rw [wave_value _ _ _ _ h.1,wave_value _ _ _ _ h.2,cos_product]
      congr 3 <;> ring
  · next h =>
      by_cases hx : x > 0 ∧ x ≤ (n:ℤ)
      · have hy : ¬ (y > 0 ∧ y ≤ (n:ℤ)) := fun hy => h ⟨hx,hy⟩
        simp [value,hy]
      · simp [value,hx]

def empty (n : ℕ) : RealAtom n := ⟨unit,unit_admissible n,0,by simp⟩

theorem generators_xy {n : ℕ} {X Y : ℝ} {u v : Vec n}
    (hu : u ∈ generators n X) (hv : v ∈ generators n Y) :
    ∃ A B : RealAtom n, ∀ x y : ℤ, value u x * value v y =
      X*Y * (1/2 * (A.xy x y + B.xy x y)) := by
  rcases hu with hu|⟨a,b,c,rfl⟩
  · rw [Set.mem_singleton_iff] at hu
    subst u
    refine ⟨empty n,empty n,fun x y => ?_⟩
    simp [value,empty,xy]
  rcases hv with hv|⟨d,e,f,rfl⟩
  · rw [Set.mem_singleton_iff] at hv
    subst v
    refine ⟨empty n,empty n,fun x y => ?_⟩
    simp [value,empty,xy]
  refine ⟨onWindow n a b (c+f) d e,onWindow n a b (c-f) (-d) (-e),fun x y => ?_⟩
  rw [value_smul,value_smul,← wave_product]
  ring

end RealAtom


end IndependentPowerAudit.Model

end

end

/-! ## ModelReal -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Choosing one representation of each tensor is legitimate even if several
   pairs of generators agree on the sampled labels. -/

def blend (L : ℝ) (f g : Label → ℝ) := fun s => L * (1/2 * (f s + g s))

theorem avg_blend (S : Finset Label) (L : ℝ) (f g : Label → ℝ) :
    average S (blend L f g) = L * (1/2 * (average S f + average S g)) := by
  unfold blend
  rw [avg_mul,avg_mul,avg_add]

theorem avg_blend_pair (S : Finset Label) (L : ℝ) (f g u v : Label → ℝ) :
    average S (fun s => blend L f g s * blend L u v s) =
      L^2 * (1/4 * (average S (fun s => f s * u s) + average S (fun s => f s * v s) +
        average S (fun s => g s * u s) + average S (fun s => g s * v s))) := by
  have he (s : Label) : blend L f g s * blend L u v s =
      L^2 * (1/4 * (f s * u s + f s * v s + g s * u s + g s * v s)) := by
    unfold blend
    ring
  simp only [he,avg_mul,avg_add]

theorem avg_abs_one {f : Label → ℝ} (S : Finset Label)
    (hf : ∀ s, |f s| ≤ 1) : |average S f| ≤ 1 := by
  rw [average,abs_div,Nat.abs_cast]
  by_cases h : S.card = 0
  · simp [h]
  have hc : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ hc,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=S) (fun s _ => hf s)

theorem avg_abs_blend {f g : Label → ℝ} (S : Finset Label)
    (hf : ∀ s, |f s| ≤ 1) (hg : ∀ s, |g s| ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) : |average S (blend L f g)| ≤ L := by
  rw [avg_blend,abs_mul,abs_of_nonneg hL]
  refine mul_le_of_le_one_right hL ?_
  have h₁ := abs_le.mp (avg_abs_one S hf)
  have h₂ := abs_le.mp (avg_abs_one S hg)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem compare_blend {n : ℕ} (M : PairModel n) (A B : RealAtom n) {L : ℝ} (hL : 0 ≤ L) :
    |average (sample n) (blend L A.input B.input) -
      average (sample n) (blend L (A.project M) (B.project M))| ≤ 3*(Rscale n)⁻¹ * L := by
  rw [avg_blend,avg_blend,← mul_sub,abs_mul,abs_of_nonneg hL,mul_comm _ L]
  refine mul_le_mul_of_nonneg_left ?_ hL
  have h₁ := abs_le.mp (A.mean M)
  have h₂ := abs_le.mp (B.mean M)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem compare_blend_pair {n : ℕ} (M : PairModel n) (A B C D : RealAtom n) (L : ℝ) :
    |average (sample n) (fun s => blend L A.input B.input s * blend L C.output D.output s) -
      average (sample n) (fun s => blend L (A.project M) (B.project M) s *
        blend L (C.project M) (D.project M) s)| ≤ 3*(Rscale n)⁻¹ * L^2 := by
  rw [avg_blend_pair,avg_blend_pair,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg L),mul_comm _ (L^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
  have h₁ := abs_le.mp (A.pair M C)
  have h₂ := abs_le.mp (A.pair M D)
  have h₃ := abs_le.mp (B.pair M C)
  have h₄ := abs_le.mp (B.pair M D)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem represent {n : ℕ} {X Y : ℝ} {p : Plane} (hp : p ∈ tensors n X Y) :
    ∃ P : RealAtom n × RealAtom n, p.1 = blend (X*Y) P.1.input P.2.input ∧
      p.2 = blend (X*Y) P.1.output P.2.output := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hp
  obtain ⟨A,B,h⟩ := RealAtom.generators_xy hu hv
  exact ⟨(A,B),funext (fun s => h s.x s.y),funext (fun s => h s.u s.v)⟩

theorem model_of_pair (h : ∀ᶠ n : ℕ in atTop, Nonempty (PairModel n)) : ModelGoal := by
  classical
  refine ⟨3,by norm_num,?_⟩
  filter_upwards [h] with n hn
  intro X Y hX hY
  obtain ⟨M⟩ := hn
  have hL : 0 ≤ X*Y := by positivity
  let P (p : Plane) := if hp : p ∈ tensors n X Y then (represent hp).choose
    else (RealAtom.empty n,RealAtom.empty n)
  have hP (p : Plane) (hp : p ∈ tensors n X Y) :
      p.1 = blend (X*Y) (P p).1.input (P p).2.input ∧
      p.2 = blend (X*Y) (P p).1.output (P p).2.output := by
    simp only [P,dite_eq_left hp]
    exact (represent hp).choose_spec
  refine ⟨fun p => blend (X*Y) ((P p).1.project M) ((P p).2.project M),?_⟩
  intro p hp
  rw [(hP _ hp).1, Real.rpow_neg (Nat.cast_nonneg n)]
  refine ⟨avg_abs_blend _ (RealAtom.abs_input _) (RealAtom.abs_input _) hL,
    avg_abs_blend _ (RealAtom.abs_project M _) (RealAtom.abs_project M _) hL,
    compare_blend M _ _ hL,?_⟩
  intro q hq
  rw [(hP _ hq).2]
  exact compare_blend_pair M _ _ _ _ _

theorem model_of_local (h : ∀ᶠ n : ℕ in atTop, Nonempty (LocalData n)) : ModelGoal := by
  apply model_of_pair
  filter_upwards [h,pair_model] with n h₁ h₂ using h₂ h₁


end IndependentPowerAudit.Model

end

end

/-! ## ModelRational -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Choose one denominator and one numerator for each coefficient, respecting
   sign changes exactly. No uniqueness of best approximations is required. -/

structure Fraction where
  a : ℤ
  d : ℕ
  pos : 0 < d

namespace Fraction

def val (f : Fraction) := (f.a:ℝ)/f.d
def zero : Fraction := ⟨0,1,by decide⟩
def neg (f : Fraction) : Fraction := ⟨-f.a,f.d,f.pos⟩

@[simp] theorem val_zero : zero.val = 0 := by simp [val,zero]
@[simp] theorem val_neg (f : Fraction) : f.neg.val = -f.val := by simp [val,neg,neg_div]
@[simp] theorem d_neg (f : Fraction) : f.neg.d = f.d := rfl
@[simp] theorem neg_zero : zero.neg = zero := by simp [neg,zero]
@[simp] theorem neg_neg (f : Fraction) : f.neg.neg = f := by simp [neg]

def Good (x M E : ℝ) (f : Fraction) := (f.d:ℝ) ≤ M ∧ |x-f.val| ≤ E

theorem exists_good {x M E : ℝ} (h : Accurate x M E) : ∃ f, Good x M E f := by
  obtain ⟨d,hd,hdM,a,ha⟩ := h
  have he : ((d.toNat:ℕ):ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
  refine ⟨⟨a,d.toNat,by omega⟩,he.le.trans hdM,?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (0:ℝ) < d := by linarith only [hd']
  simp only [val,he]
  rw [sub_div' hz.ne',abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_comm x]
  exact ha.trans (le_mul_of_one_le_right ((abs_nonneg _).trans ha) hd')

open Classical in
def pick (x M E : ℝ) : Fraction := if h : Accurate x M E then
  (exists_good h).choose else zero

def select (x M E : ℝ) : Fraction := if 0 < x then pick x M E else
  if x < 0 then (pick (-x) M E).neg else zero

@[simp] theorem select_zero (M E : ℝ) : select 0 M E = zero := by simp [select]

@[simp] theorem select_neg (x M E : ℝ) : select (-x) M E = (select x M E).neg := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp [select,hx,hx.not_gt]
  · simp
  · simp [select,hx,hx.not_gt]

theorem pick_good {x M E : ℝ} (h : Accurate x M E) : Good x M E (pick x M E) := by
  unfold pick
  rw [dite_eq_left h]
  exact (exists_good h).choose_spec

theorem select_good {x M E : ℝ} (h : Accurate x M E) : Good x M E (select x M E) := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hp := pick_good h.neg
    rw [select,ite_eq_right hx.not_gt,ite_eq_left hx]
    refine ⟨hp.1,?_⟩
    rw [val_neg,sub_neg_eq_add,← abs_neg,neg_add]
    exact hp.2
  · rw [select_zero]
    obtain ⟨d,hd,hdM,a,ha⟩ := h
    simp only [Good,val_zero,sub_zero,abs_zero]
    exact ⟨by simpa [zero] using le_trans (show (1:ℝ) ≤ d by exact_mod_cast hd) hdM,
      (abs_nonneg _).trans ha⟩
  · rw [select,ite_eq_left hx]
    exact pick_good h

theorem mod_eq (f : Fraction) {x y : ℤ} (h : x ≡ y [ZMOD (f.d:ℤ)]) :
    phase (f.val*x) = phase (f.val*y) := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  have hz : (f.d:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have he : f.val*y = f.val*x + ((f.a*t:ℤ):ℝ) := by
    have ht' : (y:ℝ) = (f.d:ℝ)*t + x := by exact_mod_cast sub_eq_iff_eq_add.mp ht
    rw [ht',val]
    push_cast
    field_simp
    ring
  rw [he,phase_add,show phase ((f.a*t:ℤ):ℝ) = 1 by
    unfold phase
    rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I],mul_one]

end Fraction


end IndependentPowerAudit.Model

end

end

/-! ## ModelFactor -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Split each retained atom once, before choosing any partner. The only
   nonradial quadratic coefficient in a tensor is b-a. -/

def period (d : ℕ) (f : Pair → ℂ) := ∀ x x' y y' : ℤ,
  x ≡ x' [ZMOD (d:ℤ)] → y ≡ y' [ZMOD (d:ℤ)] → f (x,y) = f (x',y')

structure Residue where
  q : Fraction
  l : Fraction
  m : Fraction

namespace Residue

def d (r : Residue) := r.q.d * r.l.d * r.m.d
def neg (r : Residue) : Residue := ⟨r.q.neg,r.l.neg,r.m.neg⟩
def zero : Residue := ⟨Fraction.zero,Fraction.zero,Fraction.zero⟩

def eval (r : Residue) (z : Pair) :=
  phase (r.q.val*(z.2:ℝ)^2 + r.l.val*z.1 + r.m.val*z.2)

theorem pos (r : Residue) : 0 < r.d :=
  Nat.mul_pos (Nat.mul_pos r.q.pos r.l.pos) r.m.pos

theorem d_neg (r : Residue) : r.neg.d = r.d := rfl

theorem eval_neg (r : Residue) (z : Pair) : r.neg.eval z = conj (r.eval z) := by
  rw [eval,eval,← phase_neg]
  simp only [neg,Fraction.val_neg]
  congr 1
  ring

theorem eval_zero (z : Pair) : zero.eval z = 1 := by simp [zero,eval,phase]

theorem eval_norm (r : Residue) (z : Pair) : ‖r.eval z‖ = 1 := phase_norm _

theorem periodic (r : Residue) : period r.d r.eval := by
  intro x x' y y' hx hy
  have hq : (r.q.d:ℤ) ∣ (r.d:ℤ) := by simp [d,mul_assoc]
  have hl : (r.l.d:ℤ) ∣ (r.d:ℤ) := by
    simp only [d,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hm : (r.m.d:ℤ) ∣ (r.d:ℤ) := by simp [d]
  have h := r.q.mod_eq (Int.ModEq.pow 2 (Int.ModEq.of_dvd hq hy))
  push_cast at h
  simp only [eval,phase_add,h,r.l.mod_eq (Int.ModEq.of_dvd hl hx),
    r.m.mod_eq (Int.ModEq.of_dvd hm hy)]

end Residue

def fracQuad (n : ℕ) (x : ℝ) :=
  Fraction.select x (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2)
def fracLin (n : ℕ) (x : ℝ) :=
  Fraction.select x (Rscale n^10000) (Rscale n^10000/n)

def modular (n : ℕ) (A : Atom) : Residue :=
  ⟨fracQuad n (A.p.b-A.p.a),fracLin n A.p.l,fracLin n A.p.m⟩

def remainder (n : ℕ) (A : Atom) : Atom :=
  let r := modular n A
  ⟨⟨0,A.p.b-A.p.a-r.q.val,0,A.p.l-r.l.val,A.p.m-r.m.val⟩,A.region,A.convex⟩

def small (n : ℕ) (A : Atom) :=
  admissible n A ∧ A.p.a = 0 ∧ |A.p.b| ≤ Rscale n^10000/(n:ℝ)^2 ∧
    |A.p.l| ≤ Rscale n^10000/n ∧ |A.p.m| ≤ Rscale n^10000/n

theorem modular_neg (n : ℕ) (A : Atom) : modular n A.neg = (modular n A).neg := by
  simp only [modular,Atom.neg,fracQuad,fracLin,Residue.neg,
    show -A.p.b - -A.p.a = -(A.p.b-A.p.a) by ring,Fraction.select_neg]

theorem modular_unit (n : ℕ) : modular n unit = Residue.zero := by
  simp [modular,fracQuad,fracLin,unit,zeroP,Residue.zero]

theorem remainder_neg (n : ℕ) (A : Atom) : remainder n A.neg = (remainder n A).neg := by
  simp only [remainder,modular_neg,Residue.neg,Fraction.val_neg]
  simp only [Atom.neg]
  congr 2 <;> ring

theorem remainder_unit (n : ℕ) : remainder n unit = unit := by
  simp only [remainder,modular_unit]
  simp [unit,zeroP,Residue.zero]

theorem modular_bounds {n : ℕ} {A : Atom} (hA : admissible n A) (hi : internal n A) :
    ((modular n A).d:ℝ) ≤ Rscale n^30000 ∧ small n (remainder n A) := by
  obtain ⟨hq,_,hl,hm⟩ := hi
  have hq' := Fraction.select_good hq.neg
  rw [neg_sub] at hq'
  have hl' := Fraction.select_good hl
  have hm' := Fraction.select_good hm
  refine ⟨?_,⟨rfl,hA.2⟩,rfl,hq'.2,hl'.2,hm'.2⟩
  simp only [modular,Residue.d,Nat.cast_mul]
  calc
    _ ≤ Rscale n^10000 * Rscale n^10000 * Rscale n^10000 := by
      refine mul_le_mul (mul_le_mul hq'.1 hl'.1 (by positivity) (by positivity))
        hm'.1 (by positivity) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add]

theorem decompose {n : ℕ} {A : Atom} (hA : admissible n A) (x y : ℤ) :
    A.eval x y = phase (A.p.a*((x:ℝ)^2+(y:ℝ)^2)) *
      (remainder n A).eval x y * (modular n A).eval (x,y) := by
  classical
  unfold Atom.eval
  by_cases h : ((x:ℝ),(y:ℝ)) ∈ A.region
  · rw [ite_eq_left h,ite_eq_left (show ((x:ℝ),(y:ℝ)) ∈ (remainder n A).region from h),
      Residue.eval,← phase_add,← phase_add]
    congr 1
    simp only [remainder,Coeff.eval,hA.1]
    ring
  · rw [ite_eq_right h,ite_eq_right (show ((x:ℝ),(y:ℝ)) ∉ (remainder n A).region from h),
      mul_zero,zero_mul]


end IndependentPowerAudit.Model

end

end

/-! ## ModelTurn -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Rotating only the remainder keeps all quadratic coefficients near the
   original radial frequency. The same finite average will serve every atom. -/

structure Turn where
  c : ℝ
  s : ℝ
  unit : c^2+s^2 = 1

namespace Turn

def linear (t : Turn) : RealPair →ₗ[ℝ] RealPair :=
  { toFun := fun z => (t.c*z.1-t.s*z.2,t.s*z.1+t.c*z.2)
    map_add' := by intro u v; apply Prod.ext <;> simp <;> ring
    map_smul' := by intro a u; apply Prod.ext <;> simp <;> ring }

def act (t : Turn) (ξ : ℝ) (A : Atom) : Atom :=
  ⟨⟨ξ+A.p.b*t.s^2,ξ+A.p.b*t.c^2,A.p.b*(2*t.c*t.s),
      A.p.l*t.c+A.p.m*t.s,A.p.m*t.c-A.p.l*t.s⟩,
    t.linear ⁻¹' A.region,A.convex.linear_preimage t.linear⟩

theorem act_eval {n : ℕ} (t : Turn) (ξ : ℝ) {A : Atom} (h : small n A) (x y : ℝ) :
    (t.act ξ A).eval x y = phase (ξ*(x^2+y^2)) *
      A.eval (t.c*x-t.s*y) (t.s*x+t.c*y) := by
  classical
  have he : (t.act ξ A).p.eval x y =
      ξ*(x^2+y^2) + A.p.eval (t.c*x-t.s*y) (t.s*x+t.c*y) := by
    simp only [act,Coeff.eval,h.1.1,h.2.1]
    ring
  unfold Atom.eval
  rw [he,phase_add]
  simp only [act,Set.mem_preimage,linear,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp

theorem act_slow {n : ℕ} (hr : 100 ≤ Rscale n) (t : Turn) (ξ : ℝ)
    {A : Atom} (h : small n A) : (t.act ξ A).slow n ξ := by
  have h₁ := h.2.2.1
  have h₂ : 2 ≤ Rscale n^500 := by
    exact (show 2 ≤ Rscale n by linarith only [hr]).trans
      (le_self_pow₀ (by linarith only [hr]) (by decide))
  have hb (u : ℝ) (hu : |u| ≤ 2) : |A.p.b*u| ≤ Rscale n^10500/(n:ℝ)^2 := by
    rw [abs_mul]
    refine (mul_le_mul h₁ (hu.trans h₂) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div,← pow_add]
  simp only [Atom.slow,act,add_sub_cancel_left]
  refine ⟨hb _ ?_,hb _ ?_,hb _ ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [t.unit,sq_nonneg t.c]
  · rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [t.unit,sq_nonneg t.s]
  · rw [abs_le]
    constructor <;> linarith only [t.unit,sq_nonneg (t.c-t.s),sq_nonneg (t.c+t.s)]

end Turn

def radial (s : Label) := (s.x:ℝ)^2 + (s.y:ℝ)^2

theorem radial_output (s : Label) : (s.u:ℝ)^2 + (s.v:ℝ)^2 = radial s := by
  unfold radial Label.x Label.y Label.u Label.v
  push_cast
  ring

structure Angles where
  count : ℕ
  turn : ℕ → Turn
  w : ℕ → ℝ
  nonneg : ∀ i ∈ range count, 0 ≤ w i
  total : ∑ i ∈ range count, w i = 1

namespace Angles

def project (L : Angles) (A : Atom) : Test :=
  fun s => ∑ i ∈ range L.count, (L.w i:ℂ) *
    A.eval ((L.turn i).c*s.x-(L.turn i).s*s.y) ((L.turn i).s*s.x+(L.turn i).c*s.y)

def anchored (L : Angles) (A : Atom) (ξ : ℝ) : Test :=
  fun s => phase (ξ*radial s) * L.project A s

theorem prof {n : ℕ} (hr : 100 ≤ Rscale n) (L : Angles) {A : Atom} (h : small n A) (ξ : ℝ) :
    IsProfile n ξ (L.anchored A ξ) := by
  have he : L.anchored A ξ = ∑ i ∈ range L.count, L.w i • ((L.turn i).act ξ A).input := by
    funext s
    rw [Finset.sum_apply]
    simp only [anchored,project,mul_sum,Pi.smul_apply,Atom.input,Turn.act_eval _ _ h,
      radial,Complex.real_smul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  apply convex_closedConvexHull.sum_mem L.nonneg L.total
  intro i _
  exact subset_closedConvexHull ⟨_,Turn.act_slow hr (L.turn i) ξ h,rfl⟩

theorem project_unit (L : Angles) (s : Label) : L.project unit s = 1 := by
  simp only [project,eval_unit,mul_one,← Complex.ofReal_sum,L.total,Complex.ofReal_one]

theorem project_neg (L : Angles) (A : Atom) (s : Label) :
    L.project A.neg s = conj (L.project A s) := by
  simp [project,eval_neg,map_sum]

theorem project_norm (L : Angles) (A : Atom) (s : Label) : ‖L.project A s‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s := range L.count) (g := L.w) ?_).trans_eq L.total
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L.nonneg i hi)]
  exact mul_le_of_le_one_right (L.nonneg i hi) (eval_norm _ _ _)

end Angles


end IndependentPowerAudit.Model

end

end

/-! ## ModelStrata -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Isolate the arithmetic requirement using only finite residue tests.
   The index i represents one tuple of exact split-prime norm valuations.
   Its common modulus can be chosen independently of the radial twist q. -/

def equivalent (d : ℕ) (s t : Label) :=
  s.k ≡ t.k [ZMOD (d:ℤ)] ∧ s.j ≡ t.j [ZMOD (d:ℤ)] ∧
  s.h ≡ t.h [ZMOD (d:ℤ)] ∧ s.b ≡ t.b [ZMOD (d:ℤ)]

def finiteTest (d : ℕ) (F : Test) :=
  (∀ s, ‖F s‖ ≤ 1) ∧ ∀ s t, equivalent d s t → F s = F t

theorem equivalent.shrink {d e : ℕ} {s t : Label} (h : equivalent d s t) (he : e ∣ d) :
    equivalent e s t := by
  have h' : (e:ℤ) ∣ (d:ℤ) := by exact_mod_cast he
  exact ⟨h.1.of_dvd h',h.2.1.of_dvd h',h.2.2.1.of_dvd h',h.2.2.2.of_dvd h'⟩

theorem equivalent.xy {d : ℕ} {s t : Label} (h : equivalent d s t) :
    s.x ≡ t.x [ZMOD (d:ℤ)] ∧ s.y ≡ t.y [ZMOD (d:ℤ)] :=
  ⟨(h.1.mul h.2.2.1).add (h.2.1.mul h.2.2.2),
   (h.1.mul h.2.2.2).sub (h.2.1.mul h.2.2.1)⟩

theorem equivalent.uv {d : ℕ} {s t : Label} (h : equivalent d s t) :
    s.u ≡ t.u [ZMOD (d:ℤ)] ∧ s.v ≡ t.v [ZMOD (d:ℤ)] :=
  ⟨(h.1.mul h.2.2.1).sub (h.2.1.mul h.2.2.2),
   (h.1.mul h.2.2.2).add (h.2.1.mul h.2.2.1)⟩

theorem finiteTest.weight {n d : ℕ} {F : Test} (hf : finiteTest d F) (hd : 0 < d)
    (hd' : (d:ℝ) ≤ Rscale n^80100) : weighted n F := by
  refine ⟨d,hd,hd',fun z w => F (label z w),fun z _ w => hf.1 _,?_⟩
  intro z _ w _
  apply hf.2
  exact ⟨.refl _,.refl _,by simp [label,group,Int.ModEq],.refl _⟩

def twist (q : Fraction) (F : Test) : Test := fun s => phase (q.val*radial s)*F s

theorem finiteTest.twist {d : ℕ} {F : Test} (hf : finiteTest d F) (q : Fraction) :
    finiteTest (q.d*d) (twist q F) := by
  constructor
  · intro s
    rw [Model.twist,norm_mul,phase_norm,one_mul]
    exact hf.1 _
  intro s t h
  obtain ⟨hx,hy⟩ := (h.shrink (dvd_mul_right _ _)).xy
  have he := q.mod_eq ((hx.pow 2).add (hy.pow 2))
  push_cast at he
  rw [Model.twist,Model.twist,hf.2 _ _ (h.shrink (dvd_mul_left _ _)),radial,radial,he]

def tiny (n : ℕ) := (Rscale n^200)⁻¹

def tailBudget (n : ℕ) := (Rscale n^3)⁻¹

def approx (n : ℕ) (G : Test) (m : ℕ) (H : ℕ → Test) :=
  average (sample n) (fun s => ‖G s - ∑ i ∈ range m, H i s‖) ≤ tailBudget n

def orig (r t : Residue) : Test := fun s => r.eval (s.x,s.y) * conj (t.eval (s.u,s.v))

structure FiniteProjection where
  P : Residue → Pair → ℂ
  one : ∀ z, P Residue.zero z = 1
  neg : ∀ r z, P r.neg z = conj (P r z)
  bound : ∀ r z, ‖P r z‖ ≤ 1

def FiniteProjection.out (W : FiniteProjection) (r t : Residue) : Test :=
  fun s => W.P r (s.x,s.y) * conj (W.P t (s.x,s.y))

structure Strata (n : ℕ) (W : FiniteProjection) (r t : Residue) where
  m : ℕ
  card : (m:ℝ) ≤ Rscale n^100
  H : ℕ → Test
  J : ℕ → Test
  tailH : approx n (orig r t) m H
  tailJ : approx n (W.out r t) m J
  step : ∀ i ∈ range m, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ Rscale n^80100 ∧
    finiteTest d (H i) ∧ finiteTest d (J i) ∧
    ∀ q : Fraction, (q.d:ℝ) ≤ Rscale n^220000 →
      ‖E n (twist q (H i)) - E n (twist q (J i))‖ ≤ tiny n

def Arithmetic (n : ℕ) (W : FiniteProjection) :=
  ∀ r t : Residue, (r.d:ℝ) ≤ Rscale n^30000 → (t.d:ℝ) ≤ Rscale n^30000 →
    Nonempty (Strata n W r t)

theorem tail_le {n : ℕ} (hr : 100 ≤ Rscale n) : tailBudget n ≤ (Rscale n)⁻¹ :=
  inv_anti₀ (by linarith only [hr] : 0 < Rscale n)
    (le_self_pow₀ (by linarith only [hr]) (by decide))

theorem Strata.split {n : ℕ} {W : FiniteProjection} {r t : Residue}
    (S : Strata n W r t) (hr : 100 ≤ Rscale n) : Split n (W.out r t) := by
  refine ⟨S.m,S.card,S.J,?_,S.tailJ.trans (tail_le hr)⟩
  intro i hi
  obtain ⟨d,hd,hd',_,hJ,_⟩ := S.step i hi
  exact hJ.weight hd hd'


end IndependentPowerAudit.Model

end

end

/-! ## ModelTransfer -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The close-anchor comparison separates into a real angular assertion,
   decorrelation from bounded residue tests, and an arithmetic identity. -/

def shake (δ : ℝ) (U V : Test) : Test :=
  fun s => phase (δ*radial s) * (U s * conj (V s))

def raw (δ : ℝ) (A B : Atom) := shake δ A.input B.output
def image (L : Angles) (δ : ℝ) (A B : Atom) := shake δ (L.project A) (L.project B)

def decorrelated (n : ℕ) (U : Test) :=
  ∀ (d : ℕ), 0 < d → (d:ℝ) ≤ Rscale n^300100 →
  ∀ F : Test, finiteTest d F → ‖E n (F*U) - E n F * E n U‖ ≤ tiny n

def Angular (n : ℕ) (L : Angles) :=
  ∀ A B : Atom, small n A → small n B → ∀ δ : ℝ, |δ| ≤ Rscale n^220000/(n:ℝ)^2 →
    ‖E n (raw δ A B) - E n (image L δ A B)‖ ≤ tiny n ∧
    decorrelated n (raw δ A B) ∧ decorrelated n (image L δ A B)

theorem shake_bound {U V : Test} (hu : ∀ s, ‖U s‖ ≤ 1)
    (hv : ∀ s, ‖V s‖ ≤ 1) (δ : ℝ) (s : Label) : ‖shake δ U V s‖ ≤ 1 := by
  rw [shake,norm_mul,phase_norm,one_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu s)).trans (hv s)

theorem raw_bound (δ : ℝ) (A B : Atom) (s : Label) : ‖raw δ A B s‖ ≤ 1 :=
  shake_bound (fun _ => eval_norm _ _ _) (fun _ => eval_norm _ _ _) _ s

theorem image_bound (L : Angles) (δ : ℝ) (A B : Atom) (s : Label) :
    ‖image L δ A B s‖ ≤ 1 :=
  shake_bound (L.project_norm A) (L.project_norm B) _ s

theorem by_two {x y z : ℂ} {a b : ℝ} (h : ‖x-y‖ ≤ a) (h' : ‖y-z‖ ≤ b) :
    ‖x-z‖ ≤ a+b := by
  rw [show x-z = x-y+(y-z) by ring]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem step_compare {n : ℕ} {U V F G : Test}
    (hU : ∀ s, ‖U s‖ ≤ 1) (hG : ∀ s, ‖G s‖ ≤ 1)
    (h : ‖E n U - E n V‖ ≤ tiny n) (h' : ‖E n F - E n G‖ ≤ tiny n)
    (h₁ : ‖E n (F*U) - E n F * E n U‖ ≤ tiny n)
    (h₂ : ‖E n (G*V) - E n G * E n V‖ ≤ tiny n) :
    ‖E n (F*U) - E n (G*V)‖ ≤ 4 * tiny n := by
  have hf : ‖E n F * E n U - E n G * E n U‖ ≤ tiny n := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (E_bound _ _ hU)).trans h'
  have hg : ‖E n G * E n U - E n G * E n V‖ ≤ tiny n := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (E_bound _ _ hG)).trans h
  rw [norm_sub_rev] at h₂
  exact (by_two (by_two h₁ hf) (by_two hg h₂)).trans_eq (by ring)

theorem approx_error {n m : ℕ} {F : Test} {H : ℕ → Test} (h : approx n F m H)
    (q : Fraction) {U : Test} (hu : ∀ s, ‖U s‖ ≤ 1) :
    ‖E n (twist q F * U) - ∑ i ∈ range m, E n (twist q (H i) * U)‖ ≤ tailBudget n := by
  have he : E n (twist q F * U) - ∑ i ∈ range m, E n (twist q (H i) * U) =
      E n (fun s => phase (q.val*radial s) * (F s - ∑ i ∈ range m, H i s) * U s) := by
    simp only [E,Pi.mul_apply,twist,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
      sum_sub_distrib,sub_div,← sum_div]
    rw [sum_comm (s := sample n) (t := range m)]
  rw [he]
  refine (E_norm _ _).trans (le_trans ?_ h)
  unfold average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro s _
  rw [norm_mul,norm_mul,phase_norm,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu s)

theorem close_budget {n m : ℕ} (hr : 100 ≤ Rscale n) (hm : (m:ℝ) ≤ Rscale n^100) :
    tailBudget n + (m:ℝ)*(4*tiny n) + tailBudget n ≤ (Rscale n)⁻¹ := by
  have h₀ : 0 < Rscale n := by linarith
  have h₁ : 1 ≤ Rscale n := by linarith
  have hp : (m:ℝ)*tiny n ≤ tailBudget n := by
    unfold tiny tailBudget
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hp' : 6*tailBudget n ≤ (Rscale n)⁻¹ := by
    unfold tailBudget
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ h₀]
    have h₂ := le_self_pow₀ h₁ (show 2 ≠ 0 by decide)
    calc
      _ ≤ Rscale n^2 * Rscale n :=
        mul_le_mul_of_nonneg_right (by linarith only [hr,h₂]) h₀.le
      _ = _ := by ring
  linarith only [hp,hp']

theorem Strata.compare {n : ℕ} {W : FiniteProjection} {r t : Residue}
    (S : Strata n W r t) (hr : 100 ≤ Rscale n) {L : Angles} (hL : Angular n L)
    {A B : Atom} (ha : small n A) (hb : small n B)
    {q : Fraction} (hq : (q.d:ℝ) ≤ Rscale n^220000)
    {δ : ℝ} (hδ : |δ| ≤ Rscale n^220000/(n:ℝ)^2) :
    ‖E n (twist q (orig r t) * raw δ A B) -
      E n (twist q (W.out r t) * image L δ A B)‖ ≤ (Rscale n)⁻¹ := by
  have h₁ := approx_error S.tailH q (raw_bound δ A B)
  have h₂ := approx_error S.tailJ q (image_bound L δ A B)
  rw [norm_sub_rev] at h₂
  obtain ⟨he,hu,hv⟩ := hL A B ha hb δ hδ
  refine le_trans (by_two (by_two h₁ ?_) h₂) (close_budget hr S.card)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  suffices hs : ∀ i ∈ range S.m, ‖E n (twist q (S.H i) * raw δ A B) -
      E n (twist q (S.J i) * image L δ A B)‖ ≤ 4*tiny n by
    exact (sum_le_sum hs).trans_eq (by simp)
  intro i hi
  obtain ⟨d,hd,hd',hH,hJ,hE⟩ := S.step i hi
  have hpos := Nat.mul_pos q.pos hd
  have hbound : ((q.d*d:ℕ):ℝ) ≤ Rscale n^300100 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hq hd' (by positivity) (by positivity)).trans_eq (by rw [← pow_add])
  exact step_compare (raw_bound δ A B) (hJ.twist q).1 he (hE q hq)
    (hu _ hpos hbound _ (hH.twist q)) (hv _ hpos hbound _ (hJ.twist q))


end IndependentPowerAudit.Model

end

end

/-! ## ModelLocal -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- One assignment combines the two independent local laws. Neither the
   rational approximants nor the angular mixtures depend on the second atom. -/

open Classical in
def safe (n : ℕ) (A : Atom) :=
  if admissible n A ∧ internal n A then remainder n A else unit

theorem safe_eq {n : ℕ} {A : Atom} (ha : admissible n A) (hi : internal n A) :
    safe n A = remainder n A := ite_eq_left ⟨ha,hi⟩

theorem safe_small (n : ℕ) (A : Atom) : small n (safe n A) := by
  unfold safe
  split
  · next h => exact (modular_bounds h.1 h.2).2
  · refine ⟨unit_admissible n,rfl,?_,?_,?_⟩ <;> simp [unit,zeroP] <;> positivity

def assign {n : ℕ} (hr : 100 ≤ Rscale n) (L : Angles) (W : FiniteProjection)
    (A : Atom) : Image n A.p.a :=
  ⟨L.anchored (safe n A) A.p.a,fun s => W.P (modular n A) (s.x,s.y),
    L.prof hr (safe_small n A) _,fun _ => W.bound _ _⟩

theorem assign_eval {n : ℕ} {hr : 100 ≤ Rscale n} {L : Angles} {W : FiniteProjection}
    {A : Atom} (ha : admissible n A) (hi : internal n A) (s : Label) :
    (assign hr L W A).eval s = phase (A.p.a*radial s) *
      L.project (remainder n A) s * W.P (modular n A) (s.x,s.y) := by
  simp only [Image.eval,assign,Angles.anchored,safe_eq ha hi]
  ring

theorem assign_unit {n : ℕ} (hr : 100 ≤ Rscale n) (L : Angles) (W : FiniteProjection) (s : Label) :
    (assign hr L W unit).eval s = 1 := by
  rw [assign_eval (unit_admissible n) (unit_internal (by linarith only [hr])),
    remainder_unit,modular_unit,W.one,L.project_unit]
  simp [phase,unit,zeroP]

theorem assign_neg {n : ℕ} (hr : 100 ≤ Rscale n) (L : Angles) (W : FiniteProjection)
    (A : Atom) (ha : admissible n A) (hi : internal n A) (s : Label) :
    (assign hr L W A.neg).eval s = conj ((assign hr L W A).eval s) := by
  rw [assign_eval (negate_allowed ha) (negate_internal hi),assign_eval ha hi,
    remainder_neg,modular_neg,W.neg,L.project_neg]
  simp only [Atom.neg,neg_mul,phase_neg,map_mul]

theorem combine (a b x y : ℝ) (u v z w : ℂ) :
    (phase (a*x) * u * z) * conj (phase (b*x) * v * w) =
      (phase (y*x) * (z*conj w)) * (phase ((a-b-y)*x) * (u*conj v)) := by
  have h : phase (a*x) * conj (phase (b*x)) = phase (y*x)*phase ((a-b-y)*x) := by
    rw [← phase_neg,← phase_add,← phase_add]
    congr 1
    ring
  rw [map_mul,map_mul]
  calc
    _ = phase (a*x) * conj (phase (b*x)) * (z*conj w) * (u*conj v) := by ring
    _ = _ := by rw [h]; ring

theorem original_pair {n : ℕ} {A B : Atom} (ha : admissible n A) (hb : admissible n B)
    (q : Fraction) :
    corr n A.input B.output =
      E n (twist q (orig (modular n A) (modular n B)) *
        raw (A.p.a-B.p.a-q.val) (remainder n A) (remainder n B)) := by
  unfold corr
  congr 1
  funext s
  rw [Atom.input,Atom.output,decompose ha,decompose hb,radial_output]
  exact combine _ _ _ _ _ _ _ _

theorem assigned_pair {n : ℕ} (hr : 100 ≤ Rscale n) (L : Angles) (W : FiniteProjection)
    {A B : Atom} (ha : admissible n A) (ia : internal n A) (hb : admissible n B)
    (ib : internal n B) (q : Fraction) :
    corr n (assign hr L W A).eval (assign hr L W B).eval =
      E n (twist q (W.out (modular n A) (modular n B)) *
        image L (A.p.a-B.p.a-q.val) (remainder n A) (remainder n B)) := by
  unfold corr
  congr 1
  funext s
  rw [assign_eval ha ia,assign_eval hb ib]
  exact combine _ _ _ _ _ _ _ _

def buildLocal {n : ℕ} (hr : 100 ≤ Rscale n)
    (L : Angles) (W : FiniteProjection) (hL : Angular n L) (hW : Arithmetic n W) :
    LocalData n where
  proj := assign hr L W
  one := assign_unit hr L W
  neg := assign_neg hr L W
  residue := by
    intro A B ha ia hb ib
    obtain ⟨S⟩ := hW _ _ (modular_bounds ha ia).1 (modular_bounds hb ib).1
    exact S.split hr
  transfer := by
    intro A B ha ia hb ib h
    obtain ⟨dma,sa⟩ := modular_bounds ha ia
    obtain ⟨dmb,sb⟩ := modular_bounds hb ib
    obtain ⟨S⟩ := hW _ _ dma dmb
    obtain ⟨q,hq,hδ⟩ := Fraction.exists_good h
    rw [original_pair ha hb q,assigned_pair hr L W ha ia hb ib q]
    exact S.compare hr hL sa sb hq hδ

theorem model_of_laws
    (realLaw : ∀ᶠ n : ℕ in atTop, ∃ L : Angles, Angular n L)
    (finiteLaw : ∀ᶠ n : ℕ in atTop, ∃ W : FiniteProjection, Arithmetic n W) : ModelGoal := by
  apply model_of_local
  filter_upwards [realLaw,finiteLaw,detection_scales] with n h₁ h₂ hr
  obtain ⟨L,hL⟩ := h₁
  obtain ⟨W,hW⟩ := h₂
  exact ⟨buildLocal hr.1 L W hL hW⟩


end IndependentPowerAudit.Model

end

end

/-! ## ModelResidues -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The finite arithmetic expectation for mixed equidistribution. -/

def modSquare (d : ℕ) : Finset Pair :=
  Ico (0:ℤ) (d:ℤ) ×ˢ Ico (0:ℤ) (d:ℤ)

def modSlopes (d : ℕ) : Finset Pair :=
  (modSquare d).filter fun z => (Int.gcd z.1 z.2).Coprime d

def modSample (d : ℕ) : Finset Label := ((modSlopes d) ×ˢ (modSquare d)).map makeLabel

def modMean (d : ℕ) (G : Test) := (∑ s ∈ modSample d, G s) / ((modSample d).card:ℂ)

theorem modMean_product (d : ℕ) (G : Test) :
    modMean d G = (∑ z ∈ modSlopes d, ∑ w ∈ modSquare d, G (label z w)) /
      (((modSlopes d).card:ℂ) * (modSquare d).card) := by
  unfold modMean modSample
  rw [sum_map,sum_product,card_map,card_product,Nat.cast_mul]
  rfl

def residueLaw (n : ℕ) :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Rscale n^300100 →
    ∀ G : Test, finiteTest d G → ‖E n G - modMean d G‖ ≤ (Rscale n^210)⁻¹

end IndependentPowerAudit.Model

end

end

/-! ## ModelCircle -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The empirical norm tail can be bounded directly on the integer sample.
   Extend the tag argument to unrestricted lift coordinates. -/

def content (w : Pair) := Int.gcd w.1 w.2
def primitivePart (w : Pair) := (w.1 / (content w:ℤ), w.2 / (content w:ℤ))
def scalePair (d : ℕ) (w : Pair) := (w.1*(d:ℤ),w.2*(d:ℤ))

theorem rebuild (w : Pair) : scalePair (content w) (primitivePart w) = w := by
  exact Prod.ext (Int.ediv_mul_cancel (Int.gcd_dvd_left ..))
    (Int.ediv_mul_cancel (Int.gcd_dvd_right ..))

theorem norm_factor (w : Pair) :
    modulus w = modulus (primitivePart w) * content w ^ 2 := by
  have hf (d : ℕ) (z : Pair) : modulus (scalePair d z) = modulus z * d^2 := by
    apply Int.ofNat_inj.mp
    rw [modulus_int,Int.natCast_mul,Int.natCast_pow,modulus_int]
    simp only [scalePair]
    ring
  simpa only [rebuild] using hf (content w) (primitivePart w)

theorem content_pos {w : Pair} (hw : 0 < modulus w) : 0 < content w := by
  by_contra! h
  rw [norm_factor,show content w = 0 by omega] at hw
  simp at hw

theorem content_dvd (w : Pair) : content w ∣ modulus w := by
  rw [norm_factor,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem primitive_coprime {w : Pair} (hw : 0 < modulus w) :
    IsCoprime (primitivePart w).1 (primitivePart w).2 :=
  Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd (content_pos hw))

theorem tag_dvd {m : ℕ} {w a b : Pair} (hc : IsCoprime w.1 w.2) (hm : modulus w = m)
    (ha : modulus a = m) (hb : modulus b = m) (ht : tag m w a = tag m w b) :
    (m:ℤ) ∣ 2*det a b := by
  have hx : IsCoprime (m:ℤ) w.1 := by
    rw [← hm,modulus_int,add_comm,sq w.1]
    exact (hc.pow_right.add_mul_left_right w.1).symm
  have hy : IsCoprime (m:ℤ) w.2 := by
    rw [← hm,modulus_int,sq w.2]
    exact (hc.symm.pow_right.add_mul_left_right w.2).symm
  apply (hx.mul_right hy).dvd_of_dvd_mul_left
  convert dvd_sub (cross_divides hm hb ht) (cross_divides hm ha ht.symm) using 1
  unfold det
  ring

theorem primitive_card {m : ℕ} (hm : 0 < m) {w : Pair} (hc : IsCoprime w.1 w.2)
    (hw : modulus w = m) (s : Finset Pair) (hs : ∀ z ∈ s, modulus z = m) :
    s.card ≤ 10*m.divisors.card := by
  have hmap : Set.MapsTo (tag m w) (s: Set Pair) (m.divisors : Set ℕ) := by
    intro z _
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..),hm.ne'⟩
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ m.divisors, 10 := by
      refine sum_le_sum fun d _ => tag_card hm _ ?_ ?_
      · exact fun z hz => hs z (mem_filter.mp hz).1
      · intro a ha b hb
        obtain ⟨has,hta⟩ := mem_filter.mp ha
        obtain ⟨hbs,htb⟩ := mem_filter.mp hb
        exact tag_dvd hc hw (hs a has) (hs b hbs) (hta.trans htb.symm)
    _ = _ := by simp [mul_comm]

theorem content_card {m d : ℕ} (hm : 0 < m) (s : Finset Pair)
    (hs : ∀ z ∈ s, modulus z = m) (hd : ∀ z ∈ s, content z = d) :
    s.card ≤ 10*m.divisors.card := by
  by_cases hne : s.Nonempty
  · obtain ⟨w,hw⟩ := hne
    have hw' := (hs w hw).symm.trans (norm_factor w)
    have hp : 0 < modulus w := (hs _ hw).symm ▸ hm
    have h₀ : 0 < modulus (primitivePart w) := by
      by_contra! h
      rw [show modulus (primitivePart w) = 0 by omega,zero_mul] at hw'
      omega
    have hsub : (modulus (primitivePart w)).divisors ⊆ m.divisors :=
      Nat.divisors_subset_of_dvd hm.ne' ⟨_,hw'⟩
    have hi : Set.InjOn primitivePart (s : Set Pair) := by
      intro a ha b hb he
      exact (rebuild a).symm.trans (by rw [he,hd _ ha,← hd _ hb,rebuild])
    rw [← card_image_of_injOn hi]
    refine le_trans (primitive_card h₀ (primitive_coprime hp) rfl _ ?_)
      (Nat.mul_le_mul_left _ (card_le_card hsub))
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have he := (norm_factor z).symm.trans ((hs z hz).trans hw')
    rw [hd z hz,← hd w hw] at he
    exact mul_right_cancel₀ (pow_ne_zero 2 (content_pos hp).ne') he
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem circle_card {m : ℕ} (hm : 0 < m) (s : Finset Pair)
    (hs : ∀ z ∈ s, modulus z = m) : s.card ≤ 10 * m.divisors.card ^ 2 := by
  have hmap : Set.MapsTo content (s: Set Pair) (m.divisors : Set ℕ) := by
    intro z hz
    exact Nat.mem_divisors.mpr ⟨(hs z hz) ▸ content_dvd z,hm.ne'⟩
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ m.divisors, 10*m.divisors.card := by
      refine sum_le_sum fun d _ => content_card (d := d) hm _ ?_ ?_
      · exact fun z hz => hs z (mem_filter.mp hz).1
      · exact fun z hz => (mem_filter.mp hz).2
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring


end IndependentPowerAudit.Model

end

end

/-! ## ModelMultiplicity -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Each positive norm has at most 100 times its divisor count to the fifth
   power in the four integer coordinates. This estimate needs no primitivity. -/

def slope (s : Label) : Pair := (s.k,s.j)
def lift (s : Label) : Pair := (s.h,s.b)
def number (s : Label) := modulus (slope s) * modulus (lift s)

theorem number_input (s : Label) : number s = modulus (s.x,s.y) := by
  apply Int.ofNat_inj.mp
  rw [number,Int.natCast_mul,modulus_int,modulus_int,modulus_int]
  simp only [slope,lift,Label.x,Label.y]
  ring

theorem number_upper {n : ℕ} (hn : 0 < n) {s : Label} (hs : s ∈ sample n) :
    number s ≤ 16*n^2 := by
  classical
  obtain ⟨hz,hw⟩ := (sample_iff _).mp hs
  have h₁ := (slope_bounds hz).2.2.le
  have h₂ : (modulus (lift s):ℝ) ≤ (2*radius n)^2 := by
    rw [modulus_real]
    exact (mem_filter.mp hw).2
  have h₃ : (number s:ℝ) ≤ 16*(n:ℝ)^2 := by
    rw [number,Nat.cast_mul]
    refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
    rw [← scale_product n hn]
    ring
  exact_mod_cast h₃

theorem two_norms {m d : ℕ} (hm : 0 < m) (S : Finset Label)
    (hs : ∀ s ∈ S, number s = m) (hd : ∀ s ∈ S, modulus (slope s) = d) :
    S.card ≤ 100 * m.divisors.card ^ 4 := by
  by_cases hne : S.Nonempty
  · obtain ⟨w,hw⟩ := hne
    let e := modulus (lift w)
    have he (s : Label) (h : s ∈ S) : d * modulus (lift s) = m := by
      rw [← hd _ h]
      exact hs s h
    have hde : d*e = m := he _ hw
    have hp : 0 < d := Nat.pos_of_dvd_of_pos ⟨e,hde.symm⟩ hm
    have hp' : 0 < e := Nat.pos_of_dvd_of_pos ⟨d,(mul_comm _ _).trans hde |>.symm⟩ hm
    have hA : (S.image slope).card ≤ 10 * m.divisors.card^2 := by
      refine (circle_card hp _ ?_).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hm.ne' ⟨_,hde.symm⟩)) _))
      intro z hz
      obtain ⟨s,h,rfl⟩ := mem_image.mp hz
      exact hd _ h
    have hB : (S.image lift).card ≤ 10 * m.divisors.card^2 := by
      have he' : e ∣ m := ⟨d,hde.symm.trans (mul_comm _ _)⟩
      refine (circle_card hp' _ ?_).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hm.ne' he')) _))
      intro z hz
      obtain ⟨s,h,rfl⟩ := mem_image.mp hz
      exact mul_left_cancel₀ hp.ne' ((he _ h).trans hde.symm)
    calc
      _ ≤ ((S.image slope) ×ˢ (S.image lift)).card := by
        refine card_le_card_of_injOn (fun s => (slope s,lift s)) ?_ ?_
        · intro s h
          exact mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
        · intro a _ b _ he
          exact congrArg makeLabel he
      _ ≤ _ := by
        rw [card_product]
        exact (Nat.mul_le_mul hA hB).trans_eq (by ring)
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem number_card {m : ℕ} (hm : 0 < m) (S : Finset Label)
    (hs : ∀ s ∈ S, number s = m) : S.card ≤ 100 * m.divisors.card ^ 5 := by
  have hmap : Set.MapsTo (fun s => modulus (slope s)) (S: Set Label) (m.divisors : Set ℕ) := by
    intro s h
    exact Nat.mem_divisors.mpr ⟨⟨_,(hs _ h).symm⟩,hm.ne'⟩
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ m.divisors, 100 * m.divisors.card ^ 4 := by
      refine sum_le_sum fun d _ => two_norms (d := d) hm _ ?_ ?_
      · exact fun s h => hs s (mem_filter.mp h).1
      · exact fun s h => (mem_filter.mp h).2
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

theorem big_cap' {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Cap (8*n^2) ((n:ℝ)^e) := by
  obtain ⟨C,hC,h⟩ := divisor_growth (show 0 < e/4 by positivity)
  filter_upwards [absorb (C*(16:ℝ)^(e/4)) (show e/2 < e by linarith)] with n hh
  intro m hm hmn
  have hl : (m:ℝ) ≤ 16*(n:ℝ)^2 := by exact_mod_cast (show m ≤ 16*n^2 by omega)
  calc
    _ ≤ C*((16*(n:ℝ)^2)^(e/4)) := (h m hm).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by positivity)) (by linarith))
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
        ← Real.rpow_natCast_mul (by positivity)]
      push_cast
      rw [show 2*(e/4) = e/2 by ring]
      exact hh

theorem big_cap : ∀ᶠ n : ℕ in atTop, Cap (8*n^2) (Rscale n) := big_cap' (by positivity)

theorem set_bound {n : ℕ} (hc : Cap (8*n^2) (Rscale n)) (hn : 0 < n)
    (B : Finset ℕ) (S : Finset Label) (hS : S ⊆ sample n)
    (hp : ∀ s ∈ S, 0 < number s) (hm : ∀ s ∈ S, number s ∈ B) :
    (S.card:ℝ) ≤ B.card * (100*Rscale n^5) := by
  have hmap : Set.MapsTo number (S : Set Label) (B : Set ℕ) := fun s h => hm s h
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => 100 * Rscale n^5) ?_).trans_eq (by simp)
  intro m _
  by_cases hne : (S.filter fun s => number s = m).Nonempty
  · obtain ⟨s,hs⟩ := hne
    obtain ⟨hs',rfl⟩ := mem_filter.mp hs
    have h := number_card (hp _ hs') (S.filter fun t => number t = number s)
      (fun t ht => (mem_filter.mp ht).2)
    have h' := hc _ (hp _ hs') (by have := number_upper hn (hS hs'); omega)
    refine (Nat.cast_le.mpr h).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 5) (by positivity)
  · simp [not_nonempty_iff_eq_empty.mp hne,Rscale]
    positivity


end IndependentPowerAudit.Model

end

end

/-! ## ModelSmooth -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- For every large divisor whose primes are in d, write u=a*t². Then
   a divides d, and R^50 < a*t. Summing over t costs just one harmonic sum. -/

def mults (M u : ℕ) : Finset ℕ := (range M.succ).filter fun k => k ≠ 0 ∧ u ∣ k

open Classical in
def withCore (M a : ℕ) (R : ℝ) := (Icc 1 M).biUnion fun t =>
  if R^50 < (a:ℝ)*t then mults M (a*t^2) else ∅

def sparse (M d : ℕ) (R : ℝ) := d.divisors.biUnion fun a => withCore M a R

def exceptional (d m : ℕ) (R : ℝ) :=
  ∃ u : ℕ, u ∣ m ∧ u.primeFactors ⊆ d.primeFactors ∧ R^100 < (u:ℝ)

set_option maxRecDepth 4096 in
theorem exceptional_mem {M d m : ℕ} {R : ℝ} (hd : 0 < d) (hm : 0 < m) (hh : m ≤ M)
    (hx : exceptional d m R) : m ∈ sparse M d R := by
  classical
  obtain ⟨u,hu,hp,hr⟩ := hx
  obtain ⟨t,a,he',hfree⟩ := exists_sq_mul_squarefree u
  have he := he'.symm
  have hu' := Nat.pos_of_dvd_of_pos hu hm
  have ha : a ∣ u := ⟨t^2,he.trans (mul_comm _ _)⟩
  have ht : t ∣ u := by rw [he,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ha' : 0 < a := Nat.pos_of_dvd_of_pos ha hu'
  have ht' : 0 < t := Nat.pos_of_dvd_of_pos ht hu'
  have hdiv : a ∣ d := by
    have hs := (Nat.primeFactors_mono ha hu'.ne').trans hp
    have h := (Nat.prod_primeFactors_dvd_iff hd.ne').mpr hs
    rwa [Nat.prod_primeFactors_of_squarefree hfree] at h
  have hbound : R^50 < (a:ℝ)*t := by
    by_contra! h
    have hh' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,← pow_mul] at hh'
    have ha'' : (a:ℝ) ≤ (a:ℝ)^2 :=
      le_self_pow₀ (by exact_mod_cast ha') (by decide)
    have hright : (u:ℝ) ≤ (a:ℝ)^2*(t:ℝ)^2 := by
      rw [he,Nat.cast_mul,Nat.cast_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right ha'' (by positivity)
    exact hr.not_ge (hright.trans hh')
  refine mem_biUnion.mpr ⟨a,Nat.mem_divisors.mpr ⟨hdiv,hd.ne'⟩,?_⟩
  unfold withCore
  refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht',(Nat.le_of_dvd hm (ht.trans hu)).trans hh⟩,?_⟩
  rw [ite_eq_left hbound,mul_comm a,← he]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh),hm.ne',hu⟩

theorem mults_card (M : ℕ) {a t : ℕ} {R : ℝ} (hr : 0 < R)
    (_ha : 0 < a) (ht : 0 < t) (h : R^50 < (a:ℝ)*t) :
    ((mults M (a*t^2)).card:ℝ) ≤ (M:ℝ)/R^50 * (t:ℝ)⁻¹ := by
  unfold mults
  rw [Nat.card_multiples',← div_eq_mul_inv,div_div]
  have hx : ((M/(a*t^2):ℕ):ℝ) * ((a:ℝ)*(t:ℝ)^2) ≤ (M:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M (a*t^2)
  rw [le_div_iff₀' (by positivity)]
  calc
    _ ≤ ((M/(a*t^2):ℕ):ℝ) * ((a:ℝ)*(t:ℝ)^2) := by
      rw [mul_comm,sq (t:ℝ),← mul_assoc (a:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.le (by positivity)) (by positivity)
    _ ≤ _ := hx

theorem core_bound (M : ℕ) {a : ℕ} {R : ℝ} (hr : 0 < R) (ha : 0 < a) :
    ((withCore M a R).card:ℝ) ≤ (M:ℝ)/R^50 * (1 + Real.log M) := by
  classical
  have h := harmonic_le_one_add_log M
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  unfold withCore
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  split
  · next h => exact mults_card M hr ha (mem_Icc.mp ht).1 h
  · simp; positivity

theorem sparse_card (M d : ℕ) {R : ℝ} (hr : 0 < R) :
    ((sparse M d R).card:ℝ) ≤ d.divisors.card * ((M:ℝ)/R^50 * (1 + Real.log M)) := by
  unfold sparse
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun a ha => core_bound M hr (Nat.pos_of_mem_divisors ha))).trans_eq (by simp)


end IndependentPowerAudit.Model

end

end

/-! ## ModelTail -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Empirical tail estimate for every support of primes in a small modulus. -/

theorem log_budget {n : ℕ} (hn : 0 < n)
    (hlog : 1 + Real.log (8*(2*radius n)) ≤ Rscale n^3) :
    1 + Real.log ((16*n^2:ℕ):ℝ) ≤ 3*Rscale n^3 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hr : 0 < radius n := by unfold radius; positivity
  have h₂ := Real.log_nonneg h₁
  have h₃ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  rw [show 8*(2*radius n) = 16*radius n by ring,
    Real.log_mul (by norm_num) hr.ne',radius,Real.log_rpow hp] at hlog
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [hlog,h₂,h₃]

theorem modulus_cost {n d : ℕ} (hn : 0 < n) (hd : (d:ℝ) ≤ Rscale n^80000) :
    d ≤ n := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Rscale at hd
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hd
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁
    (show (1/10^12:ℝ)*(80000:ℕ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₂
  exact_mod_cast hd.trans h₂

theorem bad_count {n d : ℕ} (hn : 0 < n) (hr : 100 ≤ Rscale n)
    (hs : (n:ℝ)^2 ≤ 4*Rscale n*((sample n).card:ℝ))
    (hlog : 1 + Real.log (8*(2*radius n)) ≤ Rscale n^3)
    (hc : Cap (8*n^2) (Rscale n)) (hc' : Cap n (Rscale n))
    (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^80000)
    (S : Finset Label) (hS : S ⊆ sample n) (hp : ∀ s ∈ S, 0 < number s)
    (he : ∀ s ∈ S, exceptional d (number s) (Rscale n)) :
    (S.card:ℝ) * (2*Rscale n^3) ≤ ((sample n).card:ℝ) := by
  have h₀ : 0 < Rscale n := by linarith only [hr]
  let B := sparse (16*n^2) d (Rscale n)
  have hx := set_bound hc hn B S hS hp (fun s h =>
    exceptional_mem hd (hp _ h) (number_upper hn (hS h)) (he _ h))
  have hB : (B.card:ℝ) ≤ Rscale n * ((16*(n:ℝ)^2)/Rscale n^50 * (3*Rscale n^3)) := by
    have hm := hc' d hd (by have := modulus_cost hn hd'; omega)
    have hsparse := sparse_card (16*n^2) d h₀
    have hl := log_budget hn hlog
    push_cast at hsparse hl
    refine hsparse.trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity))
      (by positivity)).trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hbig : 38400 ≤ Rscale n^37 := by
    calc
      _ ≤ (100:ℝ)^3 := by norm_num
      _ ≤ Rscale n^3 := pow_le_pow_left₀ (by norm_num) hr 3
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hr]) (by decide)
  calc
    _ ≤ Rscale n * ((16*(n:ℝ)^2)/Rscale n^50 * (3*Rscale n^3)) *
        (100*Rscale n^5) * (2*Rscale n^3) :=
      mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
        (by positivity)
    _ = (n:ℝ)^2 * (9600/Rscale n^38) := by field_simp; ring
    _ ≤ 4*Rscale n*((sample n).card:ℝ) * (9600/Rscale n^38) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ((sample n).card:ℝ) * (38400/Rscale n^37) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hbig (by positivity))

theorem zero_lift {n : ℕ} {s : Label} (hs : s ∈ sample n) (hz : number s = 0) :
    lift s = (0,0) := by
  obtain ⟨hg,_⟩ := (sample_iff _).mp hs
  have h : modulus (lift s) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (slope_bounds hg).1.ne'
  have he := modulus_int (lift s)
  rw [h,Int.natCast_zero] at he
  apply Prod.ext
  · exact sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg (lift s).2,sq_nonneg (lift s).1])
  · exact sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg (lift s).2,sq_nonneg (lift s).1])

theorem zero_count {n : ℕ} (hr : 100 ≤ Rscale n) (hh : Rscale n^30 ≤ 2*radius n)
    (S : Finset Label) (hS : S ⊆ sample n) (hz : ∀ s ∈ S, number s = 0) :
    (S.card:ℝ) * (2*Rscale n^3) ≤ ((sample n).card:ℝ) := by
  have h₀ : 1 ≤ Rscale n := by linarith only [hr]
  have hc : S.card ≤ (slopes n).card := by
    refine card_le_card_of_injOn slope (fun s h => ((sample_iff _).mp (hS h)).1) ?_
    intro a ha b hb he
    have h := (zero_lift (hS ha) (hz _ ha)).trans (zero_lift (hS hb) (hz _ hb)).symm
    have hpair : (slope a,lift a) = (slope b,lift b) := Prod.ext he h
    exact congrArg makeLabel hpair
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n), show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have h₂ : 2*Rscale n^3 ≤ width n^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) (hh.trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))) 2
    rw [← pow_mul,mul_pow] at h₁
    have h₃ : 8 ≤ Rscale n^57 := (show 8 ≤ Rscale n by linarith only [hr]).trans
      (le_self_pow₀ h₀ (by decide))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ Rscale n^3 by positivity)
    rw [← pow_add] at h₄
    norm_num at h₁ h₄
    linarith only [h₁,h₄]
  rw [sample,card_map,card_product,Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (h₂.trans (many_lifts n)) (by positivity) (by positivity)

def tail (n d : ℕ) (s : Label) := number s = 0 ∨ exceptional d (number s) (Rscale n)

theorem empirical_tail : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Rscale n^80000 →
    ∀ S : Finset Label, S ⊆ sample n → (∀ s ∈ S, tail n d s) →
      (S.card:ℝ) * Rscale n^3 ≤ ((sample n).card:ℝ) := by
  classical
  filter_upwards [detection_scales,big_cap,eventually_ge_atTop 1] with n h hc hn
  obtain ⟨hr,hk,hc',hh,hlog,_⟩ := h
  intro d hd hd' S hS htail
  have hz := zero_count hr hh (S.filter fun s => number s = 0)
    (fun _ h => hS (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hs := sample_lower n hn hk (by linarith only [hr]) hc'
  have he := bad_count hn hr hs hlog hc hc' hd hd' (S.filter fun s => ¬ number s = 0)
    (fun _ h => hS (mem_filter.mp h).1) (fun _ h => Nat.pos_of_ne_zero (mem_filter.mp h).2)
    (fun _ h => (htail _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)
  have hsum := card_filter_add_card_filter_not (s := S) (fun s => number s = 0)
  rw [← hsum,Nat.cast_add]
  linarith only [hz,he]


end IndependentPowerAudit.Model

end

end
