import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Unlinked
import Conjectures.Goldbach.KcTargetThm113Powers.PrimitiveStrip

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- C.25 for the physical positions of actual forks in one (b',g) slice. -/
theorem position_count (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (S : Finset (Fork (splitLive P (liveStorage P m keep)) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (b g : ℕ) (hb : 0 < b)
    (U : ℝ) (hU : 0 < U)
    (hfamily : ∀ f ∈ S, b = f.1.1.1.val.2/f.1.2.val ∧ r.2.val.gcd f.1.2.val = g ∧
      |((framePoint r.1.1.val.1 f.1.1.1.val.1 g).2 : ℝ)| ≤ U) :
    ((S.image fun f => f.1.1.1.val.1).card : ℝ) ≤ 2 + 192 * U / b := by
  let w := r.1.1.val.1
  let positions := S.image (fun f => f.1.1.1.val.1)
  let frame := fun z => framePoint w z g
  let cells := positions.image frame
  let α := -(g:ℝ)*rrel P.r w
  have hw : Int.gcd w.1 w.2 = 1 := (P.state_props r.1.1.property).1
  have hdata (z) (hz : z ∈ positions) :
      (g:ℤ)*(frame z).2 = -det w z ∧ IsCoprime (frame z).1 (frame z).2 ∧
      |((frame z).1 : ℝ) + (frame z).2*α| ≤ 16 ∧ |((frame z).2 : ℝ)| ≤ U := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hg,hub⟩ := hfamily f hf
    have ⟨hu,_,hτ,_⟩ := fork_frame P m keep r f hH hD hs
    rw [hg] at hu hτ
    refine ⟨hu, primitive_frame_point _ _ _ hw (P.state_props f.1.1.1.property).1 hu, ?_, hub⟩
    change (frame _).1.cast + (frame _).2.cast * α ∈ Set.Icc (1/16:ℝ) 16 at hτ
    exact abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  have hinj : Set.InjOn frame (positions : Set Point) := by
    intro z hz z' hz' he
    apply coord_injective hw (congrArg Prod.fst he)
    have hu := (hdata z hz).1
    have hv := (hdata z' hz').1
    rw [he, hv] at hu
    linarith only [hu]
  have hprim (z) (hz : z ∈ cells) : IsCoprime z.1 z.2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (hdata v hv).2.1
  have hstrip (z) (hz : z ∈ cells) : |(z.1:ℝ) + z.2*α| ≤ 16 ∧ |(z.2:ℝ)| ≤ U := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (hdata v hv).2.2
  have hmul (z) (hz : z ∈ cells) (z') (hz' : z' ∈ cells) : (b:ℤ) ∣ z.1*z'.2-z'.1*z.2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hz'
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    obtain ⟨f',hf',rfl⟩ := mem_image.mp hv'
    exact fork_frame_dvd P m keep r f f' hH hD hs b g (hfamily f hf).1 (hfamily f' hf').1
      (hfamily f hf).2.1 (hfamily f' hf').2.1
  have hc := GoldbachStrip.primitive_strip (m := (b:ℤ)) (by exact_mod_cast hb) hU cells hprim hstrip hmul
  simpa only [cells, Finset.card_image_of_injOn hinj, Int.cast_natCast] using hc

theorem strong_signed_full (P : KcThm26.CM.KSC.SMP) (x : P.Space)
    (hsharp : Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P x) (b : ℕ) (hb : b ∈ P.divisors x.1.val.2)
    (u : ℤ) (hu : u ≠ 0) (hbound : |(u:ℝ)| ≤ (P.Y:ℝ)^(49/100:ℝ)) (n : ℤ) :
    (P.Y:ℝ)^(-(51/100):ℝ) < |(u:ℝ)*(-(x.1.val.2/b:ℕ):ℝ)*rrel P.r x.1.val.1 - n| := by
  let ll := u.natAbs
  have hll : (ll:ℝ) = |(u:ℝ)| := by
    dsimp only [ll]
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hllpos : 0 < ll := Int.natAbs_pos.mpr hu
  have him := hsharp b hb ll (Finset.mem_Icc.mpr ⟨hllpos, Nat.le_floor (hll ▸ hbound)⟩)
  let X := (ll:ℝ)*((x.1.val.2/b:ℕ):ℝ)*rrel P.r x.1.val.1
  change _ < distInt X at him
  by_cases hpos : (0:ℝ) ≤ u
  · have hcast : (ll:ℝ) = u := hll.trans (abs_of_nonneg hpos)
    have h := him.trans_le (round_le X (-n))
    have he : (u:ℝ)*(-((x.1.val.2/b:ℕ):ℝ))*rrel P.r x.1.val.1-n = -(X-(-n:ℤ)) := by
      dsimp [X]; push_cast; rw [hcast]; ring
    rwa [he, abs_neg]
  · have hcast : (ll:ℝ) = -u := hll.trans (abs_of_neg (lt_of_not_ge hpos))
    have h := him.trans_le (round_le X n)
    have he : (u:ℝ)*(-((x.1.val.2/b:ℕ):ℝ))*rrel P.r x.1.val.1 = X := by
      dsimp [X]; rw [hcast]; ring
    rwa [he]

private theorem strong_signed (P : KcThm26.CM.KSC.SMP) (x : P.Space)
    (hsharp : Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P x) (b : ℕ) (hb : b ∈ P.divisors x.1.val.2)
    (u : ℤ) (hu : u ≠ 0) (hbound : |(u:ℝ)| ≤ (P.Y:ℝ)^(39/100:ℝ)) (hY : 1 ≤ P.Y) (n : ℤ) :
    (P.Y:ℝ)^(-(51/100):ℝ) < |(u:ℝ)*(-(x.1.val.2/b:ℕ):ℝ)*rrel P.r x.1.val.1 - n| := by
  apply strong_signed_full P x hsharp b hb u hu _ n
  exact hbound.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by norm_num))

private theorem parameters (P : KcThm26.CM.KSC.SMP) (m : ℕ)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y) (g b' : ℕ)
    (hg : r.2.val.gcd f.1.2.val = g) (hb' : b' = f.1.1.1.val.2/f.1.2.val) :
    let d := r.2.val
    let e := d/g
    let b := r.1.1.val.2 / d
    let key := forkKey P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r f
    let A := framePoint r.1.1.val.1 key.1 g
    let α := -(g:ℝ)*rrel P.r r.1.1.val.1
    1 < e → |(A.2:ℝ)| ≤ (P.Y:ℝ)^(39/100:ℝ) →
    key.2.1 ∈ Icc 1 (2*e) ∧ (e:ℝ)/2 < key.2.1 ∧
    (∀ n : ℤ, (P.Y:ℝ)^(-(51/100):ℝ) < |(A.2:ℝ)*((e:ℝ)*α)-n|) ∧
    ∃ τ : ℝ, 1/16 ≤ τ ∧ τ ≤ 16 ∧
      (A.2:ℝ)*τ = (e:ℝ)*b*((A.1:ℝ)+A.2*α)-(key.2.1:ℝ)*b' +
        (1-((A.1:ℝ)+A.2*α))*(e:ℝ)*key.2.1*key.2.2 := by
  intro d e b key A α he hsmall
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  let y := f.2.val
  let ep := key.2.1
  let s := key.2.2
  have hak := fork_arithmetic P m _ r f hH hD
  have hd : d = g*e := by simpa only [hg] using hak.2.2.1
  have hd' : f.1.2.val = g*ep := by
    change _ = g*(f.1.2.val / (r.2.val.gcd f.1.2.val))
    simpa only [hg] using hak.2.2.2.1
  have hd₀ : P.D ≤ d := by change P.D ≤ r.2.val; exact h₁.2 ▸ h₁.1.1.2.2.1.2.2.1
  have hd₁ : d < 2*P.D := by change r.2.val < 2*P.D; exact h₁.2 ▸ h₁.1.1.2.2.1.2.2.2.1
  have hd₂ : P.D ≤ f.1.2.val := h₂.2 ▸ h₂.1.1.2.2.1.2.2.1
  have hd₃ : f.1.2.val < 2*P.D := h₂.2 ▸ h₂.1.1.2.2.1.2.2.2.1
  have hep : ep < 2*e := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [← hd', mul_left_comm, ← hd]; omega
  have he' : e < 2*ep := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [← hd, mul_left_comm, ← hd']; omega
  have eh : (e:ℝ)/2 < ep := by
    have h : (e:ℝ) < 2*ep := by exact_mod_cast he'
    linarith
  have hne := changed_coordinate_ne_zero P m _ r f hH hD hs
  dsimp only at hne
  rw [hg] at hne
  have hsrc := h₁.1.1.1
  have hbmem := (P.admissible_divisor r.1.1.property h₁.1.1.2.2.1).1
  have hbmem' : b ∈ P.divisors r.1.1.val.2 := by
    change r.1.1.val.2/(r.1.1.val.2.gcd y.1.val.2) ∈ _ at hbmem
    rw [show r.1.1.val.2.gcd y.1.val.2 = d from h₁.2] at hbmem
    exact hbmem
  have hbdiv : d ∣ r.1.1.val.2 := by change r.2.val ∣ _; exact h₁.2 ▸ Nat.gcd_dvd_left _ _
  have hquot : r.1.1.val.2 / b = d := Nat.div_div_self hbdiv (P.state_props r.1.1.property).2.1
  have ht (n : ℤ) := strong_signed P r.1 hsrc b hbmem' A.2 (hne he) hsmall hY n
  have hstrong (n : ℤ) : (P.Y:ℝ)^(-(51/100):ℝ) < |(A.2:ℝ)*((e:ℝ)*α)-n| := by
    have h := ht n
    rw [hquot, hd, Nat.cast_mul] at h
    convert h using 2; dsimp [α]; ring
  have ⟨_,hrel,_,hτ⟩ := fork_frame P m _ r f hH hD hs
  rw [hg, ← hb'] at hrel
  rw [hg] at hτ
  have hep' : f.1.2.val/g = ep := by dsimp [ep, key, forkKey]; rw [hg]
  rw [hep'] at hrel hτ
  let x := coord r.1.1.val.1 y.1.val.1
  change A.2*x = A.1*(e:ℤ)*b - (ep:ℤ)*b' + (1-A.1)*(e:ℤ)*ep*s at hrel
  change (x:ℝ) + ((b:ℝ)-(ep:ℝ)*s)*((e:ℝ)*α) ∈ Set.Icc (1/16:ℝ) 16 at hτ
  have hr := congrArg (Int.cast (R := ℝ)) hrel
  push_cast at hr
  exact ⟨Finset.mem_Icc.mpr ⟨by change 1 ≤ ep; omega, hep.le⟩, eh, hstrong,
    _, hτ.1, hτ.2, by change _ = _- (ep:ℝ)*b'+_; linear_combination hr⟩

/-- Equation C.26 for the actual small-coordinate forks with fixed b' and g. -/
theorem small_coordinate_count (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y)
    (hscale : 192 * (P.Y:ℝ)^(39/100:ℝ) < P.Y) (b' g : ℕ) (he : 1 < r.2.val/g)
    (hfamily : ∀ f ∈ S, b' = f.1.1.1.val.2/f.1.2.val ∧ r.2.val.gcd f.1.2.val = g ∧
      |((framePoint r.1.1.val.1 f.1.1.1.val.1 g).2 : ℝ)| ≤ (P.Y:ℝ)^(39/100:ℝ)) :
    (S.card:ℝ) ≤ 4*(r.2.val/g:ℕ) + 128 * (P.Y:ℝ)^(9/10:ℝ) := by
  classical
  obtain heS | ⟨f₀,h₀⟩ := S.eq_empty_or_nonempty
  · simp [heS]; positivity
  let e := r.2.val/g
  let keep := Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P
  let key := forkKey P m keep r
  let pos := fun f => (key f).1
  let positions := S.image pos
  let w := r.1.1.val.1
  let α := -(g:ℝ)*rrel P.r w
  let b := r.1.1.val.2/r.2.val
  let Y : ℝ := P.Y
  have hy : 0 < Y := by dsimp [Y]; exact_mod_cast hY
  have hbp : P.Y ≤ b' := by
    have h := (mem_filter.mp f₀.2.property).2.2
    have ha := (mem_Icc.mp (mem_filter.mp h.1.1.2.2.1.1).1).1
    rw [(hfamily f₀ h₀).1, ← h.2]; exact ha
  have h₂ := position_count P m keep r S hH hD hs b' g (hY.trans hbp)
    (Y^(39/100:ℝ)) (Real.rpow_pos_of_pos hy _) hfamily
  have hpos : (positions.card:ℝ) ≤ 2 := by
    have hyr : Y ≤ b' := by dsimp [Y]; exact_mod_cast hbp
    have hbr : (0:ℝ) < b' := hy.trans_le hyr
    have hsc : 192*Y^(39/100:ℝ)/b' < 1 := (div_lt_one hbr).mpr (hscale.trans_le hyr)
    change (positions.card:ℝ) ≤ _ at h₂
    have hh : (positions.card:ℝ) < 3 := by linarith only [h₂,hsc]
    have hh' : positions.card < 3 := by exact_mod_cast hh
    exact_mod_cast (by omega : positions.card ≤ 2)
  let B := 1+32*Y^(9/10:ℝ)/e
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have param (f) (hf : f ∈ S) := parameters P m r f hH hD hs hY g b'
    (hfamily f hf).2.1 (hfamily f hf).1 he (hfamily f hf).2.2
  have hinj := forkKey_inj P m keep r S hH hD hs b' g he (fun f hf => ⟨(hfamily f hf).2.1, (hfamily f hf).1⟩)
  have hfib (z : Point) (ep : ℕ) :
      ((((S.filter fun f => pos f = z).filter fun f => (key f).2.1 = ep).card : ℝ)) ≤ B := by
    let D := (S.filter fun f => pos f = z).filter fun f => (key f).2.1 = ep
    obtain hD₀ | ⟨t,ht⟩ := D.eq_empty_or_nonempty
    · simpa [D, hD₀] using hB
    let val := fun f => (key f).2.2
    have ht' := Finset.mem_filter.mp ht
    have ht₁ := Finset.mem_filter.mp ht'.1
    have ht₂ := param t ht₁.1
    have inj : Set.InjOn val (D : Set _) := by
      intro a ha b₁ hb hval
      obtain ⟨ha',hae⟩ := mem_filter.mp ha
      obtain ⟨hb',hbe⟩ := mem_filter.mp hb
      obtain ⟨ha₁, hza⟩ := mem_filter.mp ha'
      obtain ⟨hb₁, hzb⟩ := mem_filter.mp hb'
      exact hinj ha₁ hb₁ (Prod.ext (hza.trans hzb.symm) (Prod.ext (hae.trans hbe.symm) hval))
    change (D.card:ℝ) ≤ _
    rw [← Finset.card_image_of_injOn inj]
    let A := framePoint w z g
    have hzsmall := (hfamily t ht₁.1).2.2
    change |((framePoint w (pos t) g).2:ℝ)| ≤ _ at hzsmall
    rw [ht₁.2] at hzsmall
    apply GoldbachStrip.small_coordinate_fiber A.1 A.2 (e:ℤ) ep α Y
      ((e:ℝ)*b*((A.1:ℝ)+A.2*α)) ((ep:ℝ)*b') (D.image val) (by exact_mod_cast Nat.zero_lt_of_lt he)
      (by simpa only [Int.cast_natCast, ← ht'.2] using ht₂.2.1) hy hzsmall
    · rw [Int.cast_natCast]
      simpa only [A, w, ← ht₁.2] using ht₂.2.2.1
    · intro sval hmem
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
      obtain ⟨hh,HE⟩ := mem_filter.mp ha
      obtain ⟨hS,HZ⟩ := mem_filter.mp hh
      obtain ⟨τ,hτ₁,hτ₂,hrel⟩ := (param a hS).2.2.2
      refine ⟨τ,hτ₁,hτ₂,?_⟩
      change ((framePoint w (pos a) g).2:ℝ)*τ = (e:ℝ)*b*((framePoint w (pos a) g).1+
        ((framePoint w (pos a) g).2:ℝ)*α)-((key a).2.1:ℝ)*b'+
        (1-((framePoint w (pos a) g).1+((framePoint w (pos a) g).2:ℝ)*α))*
          (e:ℝ)*(key a).2.1*(key a).2.2 at hrel
      rw [HZ, HE] at hrel
      simpa only [A,val,Int.cast_natCast] using hrel
  have HC (z : Point) : ((S.filter fun f => pos f = z).card : ℝ) ≤ (2*e)*B := by
    have hmap (a) (ha : a ∈ S.filter fun f => pos f = z) := (param a (mem_filter.mp ha).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    refine (Finset.sum_le_sum (fun j _ => hfib z j)).trans_eq ?_
    simp [nsmul_eq_mul, e]
  rw [Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem pos ha), Nat.cast_sum]
  have h := Finset.sum_le_sum (s := positions) (fun z _ => HC z)
  refine h.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hₑ : (0:ℝ) < e := by exact_mod_cast Nat.zero_lt_of_lt he
  calc _ ≤ 2 * ((2*e)*B) := mul_le_mul_of_nonneg_right hpos (by positivity)
       _ = _ := by change _ = 4*(e:ℝ)+128*Y^_; dsimp [B]; field_simp; ring

/-- Equation C.27 for an actual large coordinate. Any positive common divisor
of u and j−1 is allowed, including the gcd used to count the returning residues. -/
theorem large_divisor_ratio (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (f : Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y) (v : ℤ) (hv : 0 < v) :
    let d := r.2.val
    let g := d.gcd f.1.2.val
    let e := d/g
    let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
    v ∣ A.2 → v ∣ A.1-1 → (e:ℝ)*(P.Y:ℝ)^(85/100:ℝ) < |(A.2:ℝ)| →
    (v:ℝ)/|(A.2:ℝ)| ≤ 16 * (P.Y:ℝ)^(-(1/10):ℝ) := by
  intro d g e A hvu hvj hlarge
  let Y : ℝ := P.Y
  let ρ := rrel P.r r.1.1.val.1
  let α := -(g:ℝ)*ρ
  have hy : 1 ≤ Y := by dsimp [Y]; exact_mod_cast hY
  have hyp : 0 < Y := zero_lt_one.trans_le hy
  have hvp : 0 < (v:ℝ) := by exact_mod_cast hv
  have hue : 0 < |(A.2:ℝ)| := lt_of_le_of_lt (by positivity) hlarge
  obtain ⟨l,hl⟩ := hvu
  obtain ⟨j,hj⟩ := hvj
  have huc : (A.2:ℝ) = v*(l:ℝ) := by exact_mod_cast hl
  have hjc : (A.1:ℝ)-1 = v*(j:ℝ) := by exact_mod_cast hj
  have huabs : |(A.2:ℝ)| = v*|(l:ℝ)| := by rw [huc, abs_mul, abs_of_pos hvp]
  have hln : l ≠ 0 := by intro h; rw [h, Int.cast_zero, abs_zero, mul_zero] at huabs; linarith
  by_cases hlbig : Y^(1/10:ℝ) ≤ |(l:ℝ)|
  · rw [Real.rpow_neg hyp.le, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hue (Real.rpow_pos_of_pos hyp _)).mpr
    rw [huabs]
    nlinarith [mul_le_mul_of_nonneg_left hlbig hvp.le,
      mul_nonneg hvp.le (abs_nonneg (l:ℝ))]
  have hlsmall : |(l:ℝ)| ≤ Y^(39/100:ℝ) :=
    (le_of_not_ge hlbig).trans (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))
  have h₁ := (mem_filter.mp f.2.property).2.1
  have ha := h₁.1.1.2.2.1
  have hrec : r.1.1.val.2.gcd f.2.val.1.val.2 = d := h₁.2
  have hddiv : d ∣ r.1.1.val.2 := hrec ▸ Nat.gcd_dvd_left _ _
  let b := r.1.1.val.2/d
  have hb : b ∈ P.divisors r.1.1.val.2 := by
    have h := (P.admissible_divisor r.1.1.property ha).1
    rwa [hrec] at h
  have hdquot : r.1.1.val.2/b = d := Nat.div_div_self hddiv (P.state_props r.1.1.property).2.1
  have hd : d = g*e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hgood := strong_signed P r.1 h₁.1.1.1 b hb l hln hlsmall hY (-(e:ℤ)*j)
  rw [hdquot, hd, Nat.cast_mul] at hgood
  push_cast at hgood
  let E : ℝ := (l:ℝ) * (e*α) + e*j
  have hlow : Y^(-(51/100):ℝ) < |E| := by
    apply hgood.trans_eq
    congr 1
    dsimp [E,α,ρ]; ring
  have hτ := (fork_frame P m _ r f hH hD hs).2.2.1
  change (A.1:ℝ) + (A.2:ℝ)*α ∈ Set.Icc (1/16:ℝ) 16 at hτ
  have heq : (v:ℝ)*E = (e:ℝ)*((A.1:ℝ)+(A.2:ℝ)*α-1) := by
    dsimp [E]; linear_combination -(e:ℝ)*α*huc - (e:ℝ)*hjc
  have heabs := congrArg abs heq
  simp only [abs_mul, abs_of_pos hvp, abs_of_nonneg (Nat.cast_nonneg e : (0:ℝ) ≤ e)] at heabs
  have ha16 : |(A.1:ℝ)+(A.2:ℝ)*α-1| ≤ 16 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have heYa : (v:ℝ)*Y^(-(51/100):ℝ) ≤ 16*e :=
    (mul_le_mul_of_nonneg_left hlow.le hvp.le).trans
      (heabs.le.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha16 (Nat.cast_nonneg e)))
  have hvY : (v:ℝ) ≤ 16*e*Y^(51/100:ℝ) := by
    rw [Real.rpow_neg hyp.le, ← div_eq_mul_inv] at heYa
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hyp _)).mp heYa
  have hfac : Y^(51/100:ℝ)*Y^(1/10:ℝ) ≤ Y^(85/100:ℝ) := by
    rw [← Real.rpow_add hyp]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  change (v:ℝ)/_ ≤ 16*Y^_
  rw [Real.rpow_neg hyp.le, ← div_eq_mul_inv, div_le_div_iff₀ hue (Real.rpow_pos_of_pos hyp _)]
  calc _ ≤ (16*e*Y^(51/100:ℝ))*Y^(1/10:ℝ) := mul_le_mul_of_nonneg_right hvY (by positivity)
       _ = (16*e)*(Y^(51/100:ℝ)*Y^(1/10:ℝ)) := by ring
       _ ≤ (16*e)*Y^(85/100:ℝ) := mul_le_mul_of_nonneg_left hfac (by positivity)
       _ ≤ _ := by linarith only [hlarge]

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
