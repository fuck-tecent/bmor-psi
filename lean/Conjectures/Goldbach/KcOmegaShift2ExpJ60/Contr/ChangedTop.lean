import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.ChangedFork
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Large

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- The largest mark on an active multiplier is at least Y^(3/4), as in
(C.29), since its six smaller marks have product bounded by its cube root. -/
theorem largest_mark_size (P : KcThm26.CM.KSC.SMP) (hJ : P.Jp=range 7)
    (h₀ : 0≤P.logScale 0) (hsep : ∀ j<6, 7*P.logScale j≤P.logScale (j+1))
    {a : ℕ} (ha : a∈P.active) : (P.Y:ℝ)^(3/4:ℝ) ≤ markAt P 6 a := by
  let f j := markAt P j a
  let p := f 6
  obtain ⟨hay,ha'⟩ := mem_filter.mp ha
  have spec := KcThm26.CM.KSC.factors_spec ha'
  have ht j (hj : j<7) : KcThm26.CM.inIntP P.lam P.H j (f j) := spec.1 j (hJ ▸ mem_range.mpr hj)
  have hprod : a=(∏j∈range 6,f j)*p := by
    have hh : a=∏j∈P.Jp,f j := spec.2
    rwa [hJ,prod_range_succ] at hh
  have hsm : (∏j∈range 6,(f j:ℝ))≤(p:ℝ)^(1/3:ℝ) := by
    calc _ ≤ ∏j∈range 6,Real.exp (2*P.logScale j) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            (fun j hj => (ht j (by have := mem_range.mp hj; omega)).2.2.2)
         _ ≤ Real.exp (P.logScale 6/3) := by rw [←Real.exp_sum]; exact Real.exp_le_exp.mpr (six_small_marks P h₀ hsep)
         _ = (Real.exp (P.logScale 6))^(1/3:ℝ) := by rw [←Real.exp_mul]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le (ht 6 (by decide)).2.2.1.le (by norm_num)
  have hY : (P.Y:ℝ)≤(p:ℝ)^(4/3:ℝ) := by
    calc _ ≤ (a:ℝ) := by exact_mod_cast (mem_Icc.mp hay).1
         _ = (∏j∈range 6,(f j:ℝ))*p := by exact_mod_cast hprod
         _ ≤ (p:ℝ)^(1/3:ℝ)*p := mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
         _ = _ := by rw [←Real.rpow_add_one (by exact_mod_cast (ht 6 (by decide)).1.ne_zero : (p:ℝ)≠0)]; norm_num
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg P.Y) hY (by norm_num : 0≤(3/4:ℝ))
  rwa [←Real.rpow_mul (Nat.cast_nonneg p),show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one] at hh

/-- A single change in the largest incoming marking interval forces a large
prime into the common quotient e=d/g. The entire fixed (b',g) class then
satisfies the changed-interval fork bound. -/
theorem changed_top_seven : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ (P : KcThm26.CM.KSC.SMP)
    (m : ℕ) (r : SplitRow P) (S : Finset (Changed.LiveFork P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r))
    (g b' : ℕ), 4≤P.H → 1≤P.D → 0<P.s → Y₀≤(P.Y:ℝ) → P.Jp=range 7 →
    0≤P.logScale 0 → (∀ j<6, 7*P.logScale j≤P.logScale (j+1)) →
    (∀ f∈S, r.2.val.gcd f.1.2.val=g ∧ b'=f.1.1.1.val.2/f.1.2.val) →
    (∃ f∈S, markAt P 6 (f.2.val.1.val.2/r.2.val) ≠ markAt P 6 (f.2.val.1.val.2/f.1.2.val)) →
    (S.card:ℝ)≤K*(P.Y:ℝ)^(199/200:ℝ) := by
  obtain ⟨K,hK,Y₀,hfork⟩ := Changed.fork_count
  refine ⟨K,hK,Y₀,?_⟩
  intro P m r S g b' hH hD hs hY hJ h₀ hsep hfam hchange
  obtain ⟨f,hf,hdiff⟩ := hchange
  obtain ⟨hg,hb⟩ := hfam f hf
  let d := r.2.val
  let e := d/g
  let c := f.2.val.1.val.2
  let a := c/d
  let a' := c/f.1.2.val
  let s := c/d.lcm f.1.2.val
  have h₆ : 6∈P.Jp := hJ ▸ mem_range.mpr (by decide)
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  have hd : r.1.1.val.2.gcd c = d := h₁.2
  have hd' : f.1.1.1.val.2.gcd c=f.1.2.val := h₂.2
  have ha := h₁.1.1.2.2.1.2.1
  have ha' := h₂.1.1.2.2.1.2.1
  have hb' := h₂.1.1.2.2.1.1
  rw [hd] at ha
  rw [hd'] at ha' hb'
  rw [←hb] at hb'
  change a∈P.active at ha
  change a'∈P.active at ha'
  let pe := markAt P 6 a'
  let p' := markAt P 6 b'
  let _ : Fact pe.Prime := ⟨((KcThm26.CM.KSC.factors_spec (mem_filter.mp ha').2).1 6 h₆).1⟩
  let _ : Fact p'.Prime := ⟨((KcThm26.CM.KSC.factors_spec (mem_filter.mp hb').2).1 6 h₆).1⟩
  have hpa : pe∣a' := KcThm26.CM.KSC.factor_dvd (mem_filter.mp ha').2 h₆
  have hpb : p'∣b' := KcThm26.CM.KSC.factor_dvd (mem_filter.mp hb').2 h₆
  have hnot : ¬pe∣a := top_not_dvd P hH h₆ ha' ha hdiff.symm
  obtain ⟨_,_,_,_,_,hsa,hsa',_⟩ := fork_arithmetic P m _ r f hH hD
  rw [hg] at hsa hsa'
  change a=(f.1.2.val/g)*s at hsa
  change a'=e*s at hsa'
  have hpe : pe∣e := ((Fact.out : pe.Prime).dvd_mul.mp (hsa' ▸ hpa)).resolve_right
    (fun hz => hnot (hsa ▸ hz.trans (dvd_mul_left ..)))
  exact hfork P m r S g b' pe p' hH hD hs hY hpe hpb
    (largest_mark_size P hJ h₀ hsep ha') (largest_mark_size P hJ h₀ hsep hb') hfam

/-- Lemma C.4 in the project's seven-interval live-fork model, for a fixed
departing multiplier b' and a fixed quotient e=d/gcd(d,d'). The split on the
largest incoming mark is internal, so this is the form used in C.2. -/
theorem different_shared_forks_seven : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ (P : KcThm26.CM.KSC.SMP)
    (m : ℕ) (r : SplitRow P) (S : Finset (Changed.LiveFork P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r))
    (e b' : ℕ), 4≤P.H → 1≤P.D → 0<P.s → Y₀≤(P.Y:ℝ) → P.Jp=range 7 →
    0≤P.logScale 0 → (∀ j<6, 7*P.logScale j≤P.logScale (j+1)) → 1<e →
    markAt P 6 (r.1.1.val.2/r.2.val)≠markAt P 6 b' →
    (∀ f∈S, r.2.val/(r.2.val.gcd f.1.2.val)=e ∧ b'=f.1.1.1.val.2/f.1.2.val) →
    (S.card:ℝ)≤K*((P.Y:ℝ)^(199/200:ℝ)+P.Y/e) := by
  classical
  obtain ⟨K,hK,Y₀,hchg⟩ := changed_top_seven
  obtain ⟨A,hA⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(61/100:ℝ))) 193
  let C := max K 4000136
  have hC : 0<C := hK.trans_le (le_max_left ..)
  refine ⟨C,hC,max Y₀ (max A 1),?_⟩
  intro P m r S e b' hH hD hs hY₀ hJ h₀ hsep he htop hfamily
  let d := r.2.val
  let g := d/e
  let Y : ℝ := P.Y
  have h1 : 1≤Y := (le_max_right ..).trans ((le_max_right ..).trans hY₀)
  have hYp := zero_lt_one.trans_le h1
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hS]; positivity
  obtain ⟨f₀,h₀S⟩ := hS
  have hG f (hf : f∈S) : d.gcd f.1.2.val=g := by
    have hdiv := Nat.mul_div_cancel' (Nat.gcd_dvd_left d f.1.2.val)
    rw [(hfamily f hf).1] at hdiv
    change _=d/e
    simpa only [Nat.mul_div_cancel _ (by omega : 0<e)] using congrArg (fun n : ℕ => n/e) hdiv
  have hge : d/g=e := (hG f₀ h₀S ▸ (hfamily f₀ h₀S).1)
  have hfg f (hf : f∈S) := And.intro (hG f hf) (hfamily f hf).2
  by_cases hz : ∃ f∈S, markAt P 6 (f.2.val.1.val.2/d) ≠ markAt P 6 (f.2.val.1.val.2/f.1.2.val)
  · have h := hchg P m r S g b' hH hD hs ((le_max_left ..).trans hY₀) hJ h₀ hsep hfg hz
    exact h.trans (mul_le_mul (le_max_left ..) (le_add_of_nonneg_right (by positivity))
      (by positivity) hC.le)
  · push Not at hz
    have hscale : 192*Y^(39/100:ℝ)<Y := by
      have hh := hA Y ((le_max_left ..).trans ((le_max_right ..).trans hY₀))
      calc _ < Y^(61/100:ℝ)*Y^(39/100:ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
           _ = _ := by rw [←Real.rpow_add hYp]; norm_num
    have h := unchanged_top_seven P m r S hH hD hs (by dsimp [Y] at h1; exact_mod_cast h1) hscale b' g hJ h₀ hsep
      (hge ▸ he) htop (fun f hf => ⟨hG f hf,(hfamily f hf).2,hz f hf⟩)
    change (S.card:ℝ)≤4000136*Y^(199/200:ℝ)+8*Y/(d/g:ℕ) at h
    rw [hge] at h
    have h8 : 8≤C := (by norm_num : (8:ℝ)≤4000136).trans (le_max_right ..)
    calc (S.card:ℝ) ≤ 4000136*Y^(199/200:ℝ)+8*(Y/e) := by simpa [mul_div_assoc] using h
         _ ≤ C*Y^(199/200:ℝ)+C*(Y/e) := add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
           (mul_le_mul_of_nonneg_right h8 (by positivity))
         _ = _ := by ring

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
