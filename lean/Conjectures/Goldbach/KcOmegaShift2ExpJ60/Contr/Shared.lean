import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Large

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1200000 in
private theorem bins {ι : Type*} (S : Finset ι) (v : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ x ∈ S, v x ∈ Set.Icc 0 B)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, |v x-v y| < 1 → x=y) : (S.card : ℝ) ≤ B+1 := by
  have hc : S.card ≤ ⌊B⌋₊+1 := by
    rw [← Finset.card_range (⌊B⌋₊+1)]
    apply Finset.card_le_card_of_injOn (fun x => ⌊v x⌋₊)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hv x hx).2))
    · intro x hx y hy hxy
      apply hinj x hx y hy
      have h₁ := Nat.floor_le (hv x hx).1
      have h₂ := Nat.floor_le (hv y hy).1
      have h₃ := Nat.lt_floor_add_one (v x)
      have h₄ := Nat.lt_floor_add_one (v y)
      change ⌊v x⌋₊=⌊v y⌋₊ at hxy
      rw [hxy] at h₁ h₃
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (show (S.card:ℝ) ≤ (⌊B⌋₊:ℝ)+1 by exact_mod_cast hc).trans (by linarith [Nat.floor_le hB])

set_option maxHeartbeats 1200000 in
/-- Separated points on one affine line in a square occupy at most one point per
integer bin along the dominant coordinate. -/
private theorem line_bins {ι : Type*} (S : Finset ι) (p q : ι → ℝ) {B a b c : ℝ}
    (hB : 0 ≤ B) (hn : a ≠ 0 ∨ b ≠ 0) (hbox : ∀ x ∈ S, p x ∈ Set.Icc 0 B ∧ q x ∈ Set.Icc 0 B)
    (hline : ∀ x ∈ S, a*p x+b*q x=c)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, |p x-p y| < 1 → |q x-q y| < 1 → x=y) :
    (S.card : ℝ) ≤ B+1 := by
  have hdiff (x) (hx : x ∈ S) (y) (hy : y ∈ S) : |a| * |p x-p y| = |b| * |q x-q y| := by
    rw [← abs_mul, ← abs_mul]
    have he : a*(p x-p y) = -(b*(q x-q y)) := by linear_combination hline x hx - hline y hy
    rw [he, abs_neg]
  by_cases hh : |b| ≤ |a|
  · have ha : 0 < |a| := abs_pos.mpr (fun hz => by
      rw [hz, abs_zero] at hh
      exact hn.elim (· hz) (fun hb => (abs_pos.mpr hb).not_ge hh))
    apply bins S q hB (fun x hx => (hbox x hx).2)
    intro x hx y hy hq
    apply hsep x hx y hy _ hq
    apply lt_of_le_of_lt _ hq
    exact le_of_mul_le_mul_left ((hdiff x hx y hy).le.trans
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) ha
  · have hb : 0 < |b| := (abs_nonneg a).trans_lt (lt_of_not_ge hh)
    apply bins S p hB (fun x hx => (hbox x hx).1)
    intro x hx y hy hp
    apply hsep x hx y hy hp
    apply lt_of_le_of_lt _ hp
    exact le_of_mul_le_mul_left ((hdiff x hx y hy).ge.trans
      (mul_le_mul_of_nonneg_right (le_of_not_ge hh) (abs_nonneg _))) hb

set_option maxHeartbeats 1200000 in
/-- An affine lattice line inside the determinant and tau strips contains at most
`17 Y^(.51)` positions under the strengthened G1 condition. -/
theorem shared_affine_strip {ι : Type*} (S : Finset ι) (k x : ι → ℤ) {Y α : ℝ}
    (hY : 1 ≤ Y) (u v c : ℤ) (hc : c ≠ 0)
    (hline : ∀ t ∈ S, u*x t+v*k t=c)
    (hbox : ∀ t ∈ S, |(k t:ℝ)| ≤ 3*Y ∧
      (x t:ℝ)+(k t:ℝ)*α ∈ Set.Icc (1/16:ℝ) 16)
    (hgood : ∀ l : ℤ, l ≠ 0 → |(l:ℝ)| ≤ Y^(49/100:ℝ) → ∀ n : ℤ,
      Y^(-(51/100):ℝ) < |(l:ℝ)*α-n|)
    (hinj : ∀ t ∈ S, ∀ s ∈ S, k t=k s → x t=x s → t=s) :
    (S.card:ℝ) ≤ 17*Y^(51/100:ℝ) := by
  obtain hS | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · rw [hS]; simp only [card_empty, Nat.cast_zero]; positivity
  let K := Y^(49/100:ℝ)
  let T := Y^(51/100:ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hT : 0 < T := Real.rpow_pos_of_pos (by linarith) _
  have hT1 : 1 ≤ T := Real.one_le_rpow hY (by norm_num)
  have hKT : K*T=Y := by
    rw [← Real.rpow_add (by linarith : 0 < Y)]; norm_num
  let p (t : ι) := (k t:ℝ)/K + 3*T
  let q (t : ι) := ((x t:ℝ)+(k t:ℝ)*α)*T
  let a := ((v:ℝ)-(u:ℝ)*α)*K*T
  let b := (u:ℝ)
  have ha : a ≠ 0 ∨ b ≠ 0 := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => hc (by simpa [hu,hv] using (hline o ho).symm)
      left
      dsimp only [a]; rw [hu]; simp only [Int.cast_zero, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hv) hK.ne') hT.ne'
    · right; dsimp only [b]; exact_mod_cast hu
  have hl (t) (ht : t ∈ S) : a*p t+b*q t=(c:ℝ)*T+a*(3*T) := by
    have h : (u:ℝ)*(x t:ℝ)+(v:ℝ)*(k t:ℝ)=(c:ℝ) := by exact_mod_cast hline t ht
    dsimp only [a,b,p,q]; field_simp [hK.ne']; linear_combination h
  apply (line_bins S p q (B := 16*T) (by positivity) ha _ hl _).trans (by linarith)
  · intro t ht
    obtain ⟨hk, hτ₁,hτ₂⟩ := hbox t ht
    obtain ⟨hl,hr⟩ := abs_le.mp hk
    have hlow : -(3*T) ≤ (k t:ℝ)/K := (le_div_iff₀ hK).mpr (by nlinarith only [hl,hKT])
    have hupp : (k t:ℝ)/K ≤ 3*T := (div_le_iff₀ hK).mpr (by nlinarith only [hr,hKT])
    exact ⟨⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩,
      mul_nonneg (by linarith) hT.le, mul_le_mul_of_nonneg_right hτ₂ hT.le⟩
  · intro t ht s hs hp hq
    have hk : |((k t-k s:ℤ):ℝ)| < K := by
      dsimp only [p] at hp; rw [add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos hK] at hp
      push_cast; simpa only [one_mul] using (div_lt_iff₀ hK).mp hp
    have hx : |((k t-k s:ℤ):ℝ)*α-((x s-x t:ℤ):ℝ)| < 1/T := by
      dsimp only [q] at hq; rw [← sub_mul, abs_mul, abs_of_pos hT] at hq
      apply (lt_div_iff₀ hT).mpr
      have hid : ((k t-k s:ℤ):ℝ)*α-((x s-x t:ℤ):ℝ) =
          ((x t:ℝ)+(k t:ℝ)*α)-((x s:ℝ)+(k s:ℝ)*α) := by push_cast; ring
      rwa [hid]
    have hneg : Y^(-(51/100):ℝ)=1/T := by rw [Real.rpow_neg (by linarith : 0 ≤ Y), one_div]
    have hke : k t=k s := by
      by_contra hn
      have hh := hgood _ (sub_ne_zero.mpr hn) hk.le (x s-x t)
      rw [hneg] at hh
      linarith
    apply hinj t ht s hs hke
    rw [hke,sub_self] at hx; simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg] at hx
    have hle : 1/T ≤ 1 := (div_le_iff₀ hT).mpr (by linarith)
    have hI : |x s-x t| < 1 := by exact_mod_cast (by simpa only [← Int.cast_abs] using hx.trans_le hle : ((|x s-x t|:ℤ):ℝ)<1)
    obtain ⟨_,_⟩ := abs_lt.mp hI
    omega

set_option maxHeartbeats 1200000 in
/-- Per-position C.14 for two actual storage rows with one shared divisor. -/
theorem shared_position (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r))
    (z : Point) (bp : ℕ) (hbp : bp ≠ r.1.1.val.2/r.2.val)
    (hm : ∀ f ∈ S, f.1.1.1.val.1=z ∧ f.1.2.val=r.2.val ∧ f.1.1.1.val.2/f.1.2.val=bp)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y) :
    (S.card:ℝ) ≤ 17*(P.Y:ℝ)^(51/100:ℝ) := by
  obtain hS | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · rw [hS]; simp only [card_empty, Nat.cast_zero]; positivity
  let keep := Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P
  let F := Fork (splitLive P (liveStorage P m keep)) r
  let w := r.1.1.val.1
  let d := r.2.val
  let b := r.1.1.val.2 / d
  let a (f : F) := f.2.val.1.val.2 / d
  let k (f : F) : ℤ := (b:ℤ)-(a f:ℤ)
  let x (f : F) := coord w f.2.val.1.val.1
  let j := coord w z
  let u := -(det w z)/(d:ℤ)
  let α := -(d:ℝ)*rrel P.r w
  have l₀ := (mem_filter.mp o.2.property).2.1
  have hg : r.1.1.val.2.gcd o.2.val.1.val.2 = d := l₀.2
  have hdd : 0 < d := hD.trans (hg ▸ l₀.1.1.2.2.1.2.2.1)
  have hdvd : d ∣ r.1.1.val.2 := hg ▸ Nat.gcd_dvd_left _ _
  have hdiv : r.1.1.val.2 / b = d := Nat.div_div_self hdvd (P.state_props r.1.1.property).2.1
  have hadd := (P.admissible_divisor r.1.1.property l₀.1.1.2.2.1).1
  change r.1.1.val.2/(r.1.1.val.2.gcd o.2.val.1.val.2) ∈ _ at hadd
  rw [show r.1.1.val.2.gcd o.2.val.1.val.2 = d from l₀.2] at hadd
  have hdata (f : F) (hf : f ∈ S) :
      u*x f+(1-j)*k f=(b:ℤ)-(bp:ℤ) ∧ (x f:ℝ)+(k f:ℝ)*α ∈ Set.Icc (1/16:ℝ) 16 := by
    have ⟨hz,hd,hbp'⟩ := hm f hf
    have ⟨_,hxf,_,ht⟩ := fork_frame P m keep r f hH hD hs
    rw [hbp', hz, hd, Nat.gcd_self, Nat.lcm_self, Nat.div_self hdd] at hxf
    rw [hd, Nat.gcd_self, Nat.lcm_self, Nat.div_self hdd] at ht
    simp only [Nat.cast_one, mul_one, one_mul] at hxf ht
    refine ⟨?_, ?_⟩
    · change u*x f=j*(b:ℤ)-(bp:ℤ)+(1-j)*(a f:ℤ) at hxf
      dsimp only [k]; linear_combination hxf
    · dsimp only [k]; push_cast; exact ht
  have hY' : (1:ℝ) ≤ P.Y := by exact_mod_cast hY
  apply shared_affine_strip S k x (α := α) hY' u (1-j) ((b:ℤ)-(bp:ℤ))
    (sub_ne_zero.mpr (by exact_mod_cast hbp.symm)) (fun f hf => (hdata f hf).1)
  · intro f hf
    have hh := (mem_filter.mp f.2.property).2.1
    have h₁ := mem_Icc.mp (mem_filter.mp hh.1.1.2.2.1.1).1
    have h₂ := mem_Icc.mp (mem_filter.mp hh.1.1.2.2.1.2.1).1
    rw [show r.1.1.val.2.gcd f.2.val.1.val.2 = d from hh.2] at h₁ h₂
    have hb : (P.Y:ℝ) ≤ b ∧ (b:ℝ) ≤ 4*P.Y := by exact_mod_cast h₁
    have ha : (P.Y:ℝ) ≤ a f ∧ (a f:ℝ) ≤ 4*P.Y := by exact_mod_cast h₂
    refine ⟨?_,(hdata f hf).2⟩
    dsimp only [k]; push_cast; exact abs_le.mpr ⟨by linarith [hb.1,ha.2],by linarith [ha.1,hb.2]⟩
  · intro l hl hbound n
    have hh := strong_signed_full P r.1 l₀.1.1.1 b hadd l hl hbound n
    simpa only [hdiv, α, mul_assoc] using hh
  · intro f hf t htf heq hxx
    obtain ⟨rf,ff⟩ := (mem_filter.mp f.2.property).2
    obtain ⟨rt,tt⟩ := (mem_filter.mp t.2.property).2
    have ha : a f = a t := by
      change (b:ℤ)-(a f:ℤ)=(b:ℤ)-(a t:ℤ) at heq
      exact_mod_cast sub_right_injective heq
    have hc (n : F) : n.2.val.1.val.2 = a n*d := by
      have hn := (mem_filter.mp n.2.property).2.1
      have hgd : r.1.1.val.2.gcd n.2.val.1.val.2 = d := hn.2
      exact (Nat.div_mul_cancel (hgd ▸ Nat.gcd_dvd_right _ _)).symm
    have hcc : f.2.val.1.val.2=t.2.val.1.val.2 := by rw [hc f, hc t,ha]
    have hh := (raw_det P m keep hD rf.1).trans
      ((congrArg (fun c : ℕ => (c:ℤ)-(r.1.1.val.2:ℤ)) hcc).trans (raw_det P m keep hD rt.1).symm)
    have hv := coord_injective (P.state_props r.1.1.property).1 hxx hh
    have hmem := (terminal_memory P m keep r rf).trans (terminal_memory P m keep r rt).symm
    have hy : f.2.val=t.2.val := Prod.ext (Subtype.ext (Prod.ext hv hcc)) hmem
    have hlabel (n : F) (hn : n ∈ S) : n.1.1.1.val.2 = bp*d := by
      have hd' := (mem_filter.mp n.2.property).2.2
      have hgd : n.1.1.1.val.2.gcd n.2.val.1.val.2 = n.1.2.val := hd'.2
      have h := (Nat.div_mul_cancel (hgd ▸ Nat.gcd_dvd_left n.1.1.1.val.2 n.2.val.1.val.2)).symm
      rw [(hm n hn).2.2, (hm n hn).2.1] at h
      exact h
    have hsrow : f.1.1.1.val=t.1.1.1.val := Prod.ext ((hm f hf).1.trans (hm t htf).1.symm)
      ((hlabel f hf).trans (hlabel t htf).symm)
    have hmatch (n : SplitRow P) (hn : n ∈ ({f.1,t.1} : Finset (SplitRow P))) :
        splitLive P (liveStorage P m keep) n f.2.val := by
      obtain h | h := mem_insert.mp hn
      · exact h ▸ ff
      · rw [mem_singleton.mp h, hy]; exact tt
    have hrow := row_injective_at P m keep f.2.val _ hmatch (x₁ := f.1) (by simp) (x₂ := t.1) (by simp) hsrow
    obtain ⟨q,y⟩ := f
    obtain ⟨q',y'⟩ := t
    change q=q' at hrow
    subst q'
    exact congrArg (Sigma.mk q) (Subtype.ext hy)

set_option maxHeartbeats 1200000 in
/-- C.14 summed over all physical second-row positions in a fixed departing product. -/
theorem shared_divisor_forks (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r))
    (bp : ℕ) (hbp : bp ≠ r.1.1.val.2/r.2.val)
    (hm : ∀ f ∈ S, f.1.2.val=r.2.val ∧ f.1.1.1.val.2/f.1.2.val=bp)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y) :
    (S.card:ℝ) ≤ 2^40*(P.Y:ℝ)^(4/5:ℝ) := by
  obtain hS | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · rw [hS]; simp only [card_empty, Nat.cast_zero]; positivity
  let keep := Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P
  let F := Fork (splitLive P (liveStorage P m keep)) r
  let pos (f : F) := f.1.1.1.val.1
  let Z := S.image pos
  have h₀ := (mem_filter.mp o.2.property).2
  have hd : 0 < r.2.val := hD.trans (h₀.1.2 ▸ h₀.1.1.1.2.2.1.2.2.1)
  have hb' := (mem_Icc.mp (mem_filter.mp h₀.2.1.1.2.2.1.1).1).1
  rw [show o.1.1.1.val.2.gcd o.2.val.1.val.2 = o.1.2.val from h₀.2.2,(hm o ho).2] at hb'
  have hb : 0 < bp := hY.trans hb'
  have hr : (0:ℝ) < P.Y := by exact_mod_cast hY
  have hi := position_count P m keep r S hH hD hs bp r.2.val hb (144*(P.Y:ℝ)) (by positivity) (by
    intro f hf
    refine ⟨(hm f hf).2.symm, by rw [(hm f hf).1, Nat.gcd_self], ?_⟩
    have hu := coordinate_upper P m keep r f hH hD hs
    dsimp only at hu
    simpa only [(hm f hf).1,Nat.gcd_self,Nat.div_self hd,Nat.cast_one,mul_one] using hu)
  have hpos : (Z.card:ℝ) ≤ 27650 := by
    apply hi.trans
    have h : (P.Y:ℝ) ≤ (bp:ℝ) := by exact_mod_cast hb'
    have h' : 192*(144*(P.Y:ℝ))/(bp:ℝ) ≤ 27648 := (div_le_iff₀ (by exact_mod_cast hb)).mpr (by linarith)
    linarith
  have hsum := sum_by_fibers S Z pos (fun _ => 1) (fun _ => 17*(P.Y:ℝ)^(51/100:ℝ))
    (fun f hf => mem_image_of_mem _ hf) (by
      intro z _
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact shared_position P m r _ z bp hbp (fun f hf =>
        ⟨(mem_filter.mp hf).2, hm f (mem_filter.mp hf).1⟩) hH hD hs hY)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY : (1:ℝ) ≤ P.Y)
    (by norm_num : (51/100:ℝ) ≤ 4/5)
  have hn : 0 ≤ (P.Y:ℝ)^(4/5:ℝ) := by positivity
  apply hsum.trans
  have hprod := mul_le_mul_of_nonneg_right hpos (by positivity : 0 ≤ 17*(P.Y:ℝ)^(51/100:ℝ))
  nlinarith only [hprod,hp,hn]

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
