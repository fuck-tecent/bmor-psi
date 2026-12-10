import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.ForkStrip
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCMixed

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

private theorem counter_coprime (u j x : ℤ) (e ep b bp s : ℕ) (hprim : IsCoprime j u)
    (hee : e.Coprime ep) (heB : e.Coprime bp) (hepB : ep.Coprime b)
    (hrel : u*x = j*(e:ℤ)*b - (ep:ℤ)*bp + (1-j)*(e:ℤ)*ep*s) :
    u.natAbs.Coprime (e*ep) := by
  apply Nat.coprime_of_dvd
  intro p hp hpu hpE
  let : Fact p.Prime := ⟨hp⟩
  have hup : (p:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hpu)
  have hu0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hup
  have hr := congrArg (fun z : ℤ => (z : ZMod p)) hrel
  push_cast at hr
  rw [hu0] at hr
  rcases hp.dvd_mul.mp hpE with hpe|hpep
  · have he0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpe
    rw [he0] at hr
    have heprod : (ep:ZMod p)*(bp:ZMod p) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp heprod with hh|hh
    · exact hp.not_dvd_one (hee.gcd_eq_one ▸ Nat.dvd_gcd hpe ((ZMod.natCast_eq_zero_iff _ _).mp hh))
    · exact hp.not_dvd_one (heB.gcd_eq_one ▸ Nat.dvd_gcd hpe ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  · have he0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpep
    rw [he0] at hr
    have hprod : (j:ZMod p)*e*b = 0 := by linear_combination -hr
    rcases mul_eq_zero.mp hprod with hh|hh
    · rcases mul_eq_zero.mp hh with hj|he
      · have hdj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj
        have hd1 : p ∣ j.gcd u := Nat.dvd_gcd
          (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdj) hpu
        exact hp.not_dvd_one ((Int.isCoprime_iff_gcd_eq_one.mp hprim) ▸ hd1)
      · exact hp.not_dvd_one (hee.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp he) hpep)
    · exact hp.not_dvd_one (hepB.gcd_eq_one ▸ Nat.dvd_gcd hpep ((ZMod.natCast_eq_zero_iff _ _).mp hh))

/-- The congruence and coprimality underlying the two residue classes in C.5. -/
theorem large_position_data (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) :
    let g := r.2.val.gcd f.1.2.val
    let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
    let e := r.2.val/g
    let ep := f.1.2.val/g
    let b := r.1.1.val.2/r.2.val
    let bp := f.1.1.1.val.2/f.1.2.val
    A.2.natAbs.Coprime (e*ep) ∧ (A.2.gcd (A.1-1):ℤ) ∣ (ep:ℤ)*bp-(e:ℤ)*b ∧
      (bp.gcd (A.2.gcd (A.1-1))) ∣ b := by
  intro g A e ep b bp
  let s := f.2.val.1.val.2/r.2.val.lcm f.1.2.val
  let c := f.2.val.1.val.2
  let v := A.2.gcd (A.1-1)
  obtain ⟨hu,hrel,_,_⟩ := fork_frame P m keep r f hH hD hs
  let x := coord r.1.1.val.1 f.2.val.1.val.1
  change A.2*x = A.1*(e:ℤ)*b-(ep:ℤ)*bp+(1-A.1)*(e:ℤ)*ep*s at hrel
  have hpr := primitive_frame_point _ _ _ (P.state_props r.1.1.property).1 (P.state_props f.1.1.1.property).1 hu
  obtain ⟨_,_,_,_,hc,_,_,hbc,hbpc,_,heep,_⟩ := fork_arithmetic P m keep r f hH hD
  change c = g*e*ep*s at hc
  change Nat.Coprime b c at hbc
  change Nat.Coprime bp c at hbpc
  change Nat.Coprime (g*e) ep at heep
  have hec : e ∣ c := hc ▸ (dvd_mul_left e g).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hepc : ep ∣ c := hc ▸ (dvd_mul_left ep (g*e)).trans (dvd_mul_right _ _)
  refine ⟨counter_coprime _ _ _ _ _ _ _ _ hpr (heep.of_dvd_left (dvd_mul_left _ _))
    (hbpc.of_dvd_right hec).symm (hbc.of_dvd_right hepc).symm hrel, ?_⟩
  obtain ⟨U,hU⟩ := Int.gcd_dvd_left A.2 (A.1-1)
  obtain ⟨J,hJ⟩ := Int.gcd_dvd_right A.2 (A.1-1)
  change A.2 = (v:ℤ)*U at hU
  change A.1-1 = (v:ℤ)*J at hJ
  have hm : (v:ℤ) ∣ (ep:ℤ)*bp-(e:ℤ)*b := by
    refine ⟨J*(e:ℤ)*b - J*(e:ℤ)*ep*s - U*x, ?_⟩
    linear_combination hrel + (e:ℤ)*(b-(ep:ℤ)*s)*hJ - x*hU
  refine ⟨hm, ?_⟩
  let t := bp.gcd v
  have htb : t ∣ bp := Nat.gcd_dvd_left _ _
  have htv : t ∣ v := Nat.gcd_dvd_right _ _
  have hdiff := (Int.natCast_dvd_natCast.mpr htv).trans hm
  have hepb : (t:ℤ) ∣ (ep:ℤ)*bp := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr htb) _
  have heb : (t:ℤ) ∣ (e:ℤ)*b := by convert dvd_sub hepb hdiff using 1; ring
  have htE := (hbpc.of_dvd_right hec).of_dvd_left htb
  exact htE.dvd_of_dvd_mul_left (by exact_mod_cast heb)

private theorem residue_nat_card (S : Finset ℕ) (Z : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (_hZ : 0 < Z) (hu : ∀ n ∈ S, (n:ℝ) ≤ U) (hr : ∀ n ∈ S, ∀ t ∈ S, n ≡ t [MOD Z]) :
    (S.card:ℝ) ≤ 1+U/Z := by
  let F := fun n : ℕ => n/Z
  have hm : Set.MapsTo F (S : Set ℕ) (Icc 0 ⌊U/Z⌋₊ : Set ℕ) := by
    intro n hn
    exact mem_Icc.mpr ⟨by omega, Nat.le_floor ((Nat.cast_div_le (α := ℝ)).trans
      (div_le_div_of_nonneg_right (hu n hn) (Nat.cast_nonneg _)))⟩
  have hi : Set.InjOn F (S : Set ℕ) := by
    intro n hn t ht he
    have hmod : (Nat.mod n Z) = (Nat.mod t Z) := hr n hn t ht
    change n % Z = t % Z at hmod
    change n/Z=t/Z at he
    rw [← Nat.mod_add_div n Z, ← Nat.mod_add_div t Z, he, hmod]
  have hc := card_le_card_of_injOn F hm hi
  simp only [Nat.card_Icc, Nat.sub_zero] at hc
  have hc' : (S.card:ℝ) ≤ (⌊U/Z⌋₊:ℝ)+1 := by exact_mod_cast hc
  linarith [Nat.floor_le (div_nonneg hU (Nat.cast_nonneg Z))]

private theorem cancel_branch (u j x y : ℤ) (e ep b bp s t : ℕ) (hu : u ≠ 0)
    (hc : u.natAbs.Coprime (e*ep))
    (h₁ : u*x = j*(e:ℤ)*b-(ep:ℤ)*bp+(1-j)*(e:ℤ)*ep*s)
    (h₂ : u*y = j*(e:ℤ)*b-(ep:ℤ)*bp+(1-j)*(e:ℤ)*ep*t) :
    s ≡ t [MOD u.natAbs/(u.gcd (j-1))] := by
  let U : ℤ := u.natAbs
  have hu' : 0 < U := by dsimp only [U]; exact_mod_cast Int.natAbs_pos.mpr hu
  have hd : U ∣ u := Int.natAbs_dvd_natAbs.mp (by simp [U])
  have hd' : U ∣ (e:ℤ)*ep*((j-1)*(t:ℤ)-(j-1)*s) := by
    convert hd.trans (dvd_mul_right u (x-y)) using 1
    linear_combination h₂-h₁
  have hcop : IsCoprime U ((e:ℤ)*ep) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa only [U, Int.gcd, Int.natAbs_natCast, Int.natAbs_mul] using hc.gcd_eq_one)
  have hmod := (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hd')).cancel_left_div_gcd hu'
  have hid : U.gcd (j-1) = u.gcd (j-1) := by simp only [U,Int.gcd,Int.natAbs_natCast]
  rw [hid] at hmod
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.natCast_ediv, U] using hmod

private theorem change_branch (v bp b e ep ep' : ℕ) (hv : 0 < v)
    (h₁ : (v:ℤ) ∣ (ep:ℤ)*bp-(e:ℤ)*b) (h₂ : (v:ℤ) ∣ (ep':ℤ)*bp-(e:ℤ)*b) :
    ep ≡ ep' [MOD v/(v.gcd bp)] := by
  have hd : (v:ℤ) ∣ (bp:ℤ)*ep'-(bp:ℤ)*ep := by convert dvd_sub h₂ h₁ using 1; ring
  have hh := (Int.modEq_iff_dvd.mpr hd).cancel_left_div_gcd (by exact_mod_cast hv)
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.natCast_ediv, Int.gcd_natCast_natCast] using hh

/-- The four terms in the large-coordinate count for one physical position.
Here the gcd M is taken before the strong approximation saving of C.27. -/
theorem large_position_count (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (S : Finset (Fork (splitLive P (liveStorage P m keep)) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y) (b' g : ℕ) (z : Point)
    (he : 1 < r.2.val/g) (hm : ∀ f ∈ S, r.2.val.gcd f.1.2.val = g ∧
      b' = f.1.1.1.val.2/f.1.2.val ∧ f.1.1.1.val.1 = z) :
    let A := framePoint r.1.1.val.1 z g
    let U := A.2.natAbs
    let M := A.2.gcd (A.1-1)
    let e := r.2.val/g
    let b := r.1.1.val.2/r.2.val
    (S.card:ℝ) ≤ 1 + 2*e + 4*P.Y*M/(e*U:ℝ) + 8*P.Y*(b.gcd b')/(U:ℝ) := by
  intro A U M e b
  obtain hS | ⟨f₀,hf₀⟩ := S.eq_empty_or_nonempty
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have hg (f) (hf : f ∈ S) := (hm f hf).1
  have hb (f) (hf : f ∈ S) := (hm f hf).2.1
  have hz (f) (hf : f ∈ S) := (hm f hf).2.2
  let key := forkKey P m keep r
  let ep := fun f => (key f).2.1
  let s := fun f => (key f).2.2
  let x := fun f : Fork (splitLive P (liveStorage P m keep)) r => coord r.1.1.val.1 f.2.val.1.val.1
  have hid (f) (hf : f ∈ S) : f.1.2.val/g = ep f := by dsimp [ep,key,forkKey]; rw [hg f hf]
  have hrel (f) (hf : f ∈ S) : A.2*x f = A.1*(e:ℤ)*b-(ep f:ℤ)*b' +
      (1-A.1)*(e:ℤ)*ep f*s f := by
    have h := (fork_frame P m keep r f hH hD hs).2.1
    rw [hg f hf, ← hb f hf, hz f hf, hid f hf] at h
    exact h
  have data (f) (hf : f ∈ S) : U.Coprime (e*ep f) ∧ (M:ℤ) ∣ (ep f:ℤ)*b'-(e:ℤ)*b ∧ b'.gcd M ∣ b := by
    have h := large_position_data P m keep r f hH hD hs
    dsimp only at h
    rw [hg f hf, ← hb f hf, hz f hf, hid f hf] at h
    exact h
  have hu := changed_coordinate_ne_zero P m keep r f₀ hH hD hs
  dsimp only at hu
  rw [hg f₀ hf₀, hz f₀ hf₀] at hu
  have hune : A.2 ≠ 0 := hu he
  have hup : 0 < U := Int.natAbs_pos.mpr hune
  have hvpos : 0 < M := Nat.gcd_pos_of_pos_left _ hup
  have hMdiv : M ∣ U := Nat.gcd_dvd_left _ _
  let t := M.gcd b'
  have htpos : 0 < t := Nat.gcd_pos_of_pos_left _ hvpos
  have htdiv : t ∣ M := Nat.gcd_dvd_left _ _
  have htM : t ≤ M := Nat.le_of_dvd hvpos htdiv
  have htB : t ≤ b.gcd b' := by
    have hd := (data f₀ hf₀).2.2
    rw [Nat.gcd_comm] at hd
    have hbpos : 0 < b := by
      have hl := (mem_filter.mp f₀.2.property).2.1
      have hh := (mem_Icc.mp (mem_filter.mp hl.1.1.2.2.1.1).1).1
      change 0 < r.1.1.val.2/r.2.val
      rw [← hl.2]; exact hY.trans hh
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hbpos) (Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _))
  have hUdiv : 0 < U/M := Nat.div_pos (Nat.le_of_dvd hup hMdiv) hvpos
  have hMquot : 0 < M/t := Nat.div_pos htM htpos
  have hrange (f) (hf : f ∈ S) : ep f ≤ 2*e ∧ e*s f ≤ 4*P.Y := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
    obtain ⟨_,_,hd,hd',_,_,ha,_,_,_,_,_⟩ := fork_arithmetic P m keep r f hH hD
    rw [hg f hf] at hd hd' ha
    rw [hid f hf] at hd'
    have hlow : P.D ≤ r.2.val := h₁.2 ▸ h₁.1.1.2.2.1.2.2.1
    have hhigh : f.1.2.val < 2*P.D := h₂.2 ▸ h₂.1.1.2.2.1.2.2.2.1
    have hya := (mem_Icc.mp (mem_filter.mp h₂.1.1.2.2.1.2.1).1).2
    change f.2.val.1.val.2 / (f.1.1.1.val.2.gcd f.2.val.1.val.2) ≤ _ at hya
    rw [show f.1.1.1.val.2.gcd f.2.val.1.val.2 = _ from h₂.2, ha] at hya
    refine ⟨(Nat.lt_of_mul_lt_mul_left (a := g) ?_).le, hya⟩
    change g*ep f < g*(2*(r.2.val/g))
    rw [← hd', mul_left_comm, ← hd]; omega
  have hep : ((S.image ep).card : ℝ) ≤ 1+2*e/(M/t:ℕ) := by
    apply residue_nat_card _ _ _ (by positivity) hMquot
    · intro n hn; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn; exact_mod_cast (hrange f hf).1
    · intro n hn d hd; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn; obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      exact change_branch _ _ _ _ _ _ hvpos (data f hf).2.1 (data k hk).2.1
  have hinj := forkKey_inj P m keep r S hH hD hs b' g he (fun f hf => ⟨hg f hf,hb f hf⟩)
  have hepos : 0 < (e:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt he
  have hfiber (p : ℕ) : ((S.filter fun f => ep f = p).card:ℝ) ≤ 1+(4*P.Y/e)/(U/M:ℕ) := by
    let T := S.filter fun f => ep f = p
    have hi : Set.InjOn s (T : Set _) := by
      intro f hf k hk hsk
      obtain ⟨hf',epf⟩ := mem_filter.mp hf; obtain ⟨hk',epk⟩ := mem_filter.mp hk
      exact hinj hf' hk' (Prod.ext ((hz f hf').trans (hz k hk').symm) (Prod.ext (epf.trans epk.symm) hsk))
    change (T.card:ℝ) ≤ _
    rw [← Finset.card_image_of_injOn hi]
    apply residue_nat_card _ _ _ (by positivity) hUdiv
    · intro n hn; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
      apply (le_div_iff₀ hepos).mpr
      rw [mul_comm]; exact_mod_cast (hrange f (mem_filter.mp hf).1).2
    · intro n hn d hd; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn; obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      obtain ⟨hf',hpf⟩ := mem_filter.mp hf; obtain ⟨hk',hpk⟩ := mem_filter.mp hk
      have h₁ := hrel f hf'; have h₂ := hrel k hk'; have hh := (data f hf').1
      rw [hpf] at h₁ hh
      rw [hpk] at h₂
      exact cancel_branch _ _ _ _ _ _ _ _ _ _ hune hh h₁ h₂
  rw [Finset.card_eq_sum_card_fiberwise (fun f hf => mem_image_of_mem ep hf), Nat.cast_sum]
  refine (Finset.sum_le_sum (fun p _ => hfiber p)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hep (by positivity)).trans
  rw [Nat.cast_div htdiv (by exact_mod_cast htpos.ne' : (t:ℝ) ≠ 0),
    Nat.cast_div hMdiv (by exact_mod_cast hvpos.ne' : (M:ℝ) ≠ 0)]
  have hUr : 0 < (U:ℝ) := by exact_mod_cast hup
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hvpos
  have htr : 0 < (t:ℝ) := by exact_mod_cast htpos
  have hB : (t:ℝ) ≤ b.gcd b' := by exact_mod_cast htB
  have htm : (t:ℝ) ≤ M := by exact_mod_cast htM
  calc _ = 1 + 2*e*((t:ℝ)/M) + 4*P.Y*M/(e*U:ℝ) + 8*P.Y*(t:ℝ)/U := by field_simp; ring
       _ ≤ _ := by
         have h₁ : 2*(e:ℝ)*((t:ℝ)/M) ≤ 2*e := by
           simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one hMr).mpr htm)
             (by positivity : 0 ≤ 2*(e:ℝ))
         exact add_le_add (add_le_add (add_le_add le_rfl h₁) le_rfl)
           (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) hUr.le)

private theorem edge_det_bound (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (y : P.Space) (h : splitLive P (liveStorage P m keep) r y) (_hD : 1 ≤ P.D)
    (hdet : det r.1.1.val.1 y.1.val.1 = (y.1.val.2:ℤ)-r.1.1.val.2) :
    |(det r.1.1.val.1 y.1.val.1 : ℝ)| ≤ 3*(P.Y:ℝ)*r.2.val := by
  let a := y.1.val.2/r.2.val
  let b := r.1.1.val.2/r.2.val
  have hd : r.1.1.val.2.gcd y.1.val.2 = r.2.val := h.2
  have h₁ := mem_Icc.mp (mem_filter.mp h.1.1.2.2.1.1).1
  have h₂ := mem_Icc.mp (mem_filter.mp h.1.1.2.2.1.2.1).1
  rw [hd] at h₁ h₂
  have ha : (P.Y:ℝ) ≤ a ∧ (a:ℝ) ≤ 4*P.Y := by exact_mod_cast h₂
  have hb : (P.Y:ℝ) ≤ b ∧ (b:ℝ) ≤ 4*P.Y := by exact_mod_cast h₁
  have hac : y.1.val.2 = a*r.2.val := (Nat.div_mul_cancel (hd ▸ Nat.gcd_dvd_right _ _)).symm
  have hbc : r.1.1.val.2 = b*r.2.val := (Nat.div_mul_cancel (hd ▸ Nat.gcd_dvd_left _ _)).symm
  have hacR : (y.1.val.2 : ℝ) = (a:ℝ) * r.2.val := by exact_mod_cast hac
  have hbcR : (r.1.1.val.2 : ℝ) = (b:ℝ) * r.2.val := by exact_mod_cast hbc
  rw [hdet]
  push_cast
  rw [hacR,hbcR]
  rw [← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.2.val : (0:ℝ) ≤ r.2.val)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩)
    (Nat.cast_nonneg _)

/-- C.22, with constant 144 and the paper's orientation. -/
theorem coordinate_upper (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) :
    let g := r.2.val.gcd f.1.2.val
    let e := r.2.val/g
    let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
    |(A.2:ℝ)| ≤ 144*(e:ℝ)*P.Y := by
  intro g e A
  let w := r.1.1.val.1
  let z := f.1.1.1.val.1
  let v := f.2.val.1.val.1
  let T := fun a => P.s * tau P.r a
  have box (x : P.Space) : T x.1.val.1 ∈ Set.Icc (1:ℝ) 16 :=
    P.wtau _ (P.state_props x.1.property).2.2.1
  have ht (x : P.Space) : |T x.1.val.1| ≤ 16 := abs_le.mpr ⟨by linarith [(box x).1], (box x).2⟩
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  have hh := fork_arithmetic P m keep r f hH hD
  have hwv := edge_det_bound P m keep r f.2.val h₁ hD hh.1
  have hzv := edge_det_bound P m keep f.1 f.2.val h₂ hD hh.2.1
  have hident : (det w z:ℝ)*T v = (det w v:ℝ)*T z-(det z v:ℝ)*T w := by
    unfold T tau det; push_cast; ring
  have hwi : |(det w z:ℝ)| ≤ 48*(P.Y:ℝ)*r.2.val+48*(P.Y:ℝ)*f.1.2.val := by
    calc _ ≤ |(det w z:ℝ)| * |T v| := by
           apply le_mul_of_one_le_right (abs_nonneg _)
           exact (box f.2.val).1.trans (le_abs_self _)
         _ = |(det w z:ℝ)*T v| := (abs_mul _ _).symm
         _ ≤ |(det w v:ℝ)*T z| + |(det z v:ℝ)*T w| := by rw [hident]; exact abs_sub _ _
         _ ≤ (3*(P.Y:ℝ)*r.2.val)*16+(3*(P.Y:ℝ)*f.1.2.val)*16 := by
           simp only [abs_mul]; apply add_le_add
           · exact mul_le_mul hwv (ht f.1.1) (abs_nonneg _) (by positivity)
           · exact mul_le_mul hzv (ht r.1) (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have hd₀ : P.D ≤ r.2.val := h₁.2 ▸ h₁.1.1.2.2.1.2.2.1
  have hd₂ : f.1.2.val < 2*P.D := h₂.2 ▸ h₂.1.1.2.2.1.2.2.2.1
  have hd₂r : (f.1.2.val:ℝ) ≤ 2*(r.2.val:ℝ) := by exact_mod_cast (by omega : f.1.2.val ≤ 2*r.2.val)
  have hd : r.2.val = g*e := hh.2.2.1
  have hu := congrArg (fun n:ℤ => (n:ℝ)) (fork_frame P m keep r f hH hD hs).1
  push_cast at hu
  change (g:ℝ)*A.2 = -(det w z:ℝ) at hu
  have hgr : 0 < (g:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (hD.trans hd₀)
  apply le_of_mul_le_mul_left (a := (g:ℝ)) _ hgr
  rw [← abs_of_pos hgr, ← abs_mul, hu, abs_neg, abs_of_pos hgr]
  have hbig := mul_le_mul_of_nonneg_left hd₂r (by positivity : 0 ≤ 48*(P.Y:ℝ))
  have h := hwi.trans (add_le_add le_rfl hbig)
  rw [hd, Nat.cast_mul] at h
  linarith only [h]

private theorem cut_sum {ι : Type*} (Z : Finset ι) (q : ι → Prop) (f : ι → ℝ)
    {A B C D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hn : ((Z.filter q).card:ℝ) ≤ A) (hz : (Z.card:ℝ) ≤ C)
    (h₁ : ∀ z ∈ Z, q z → f z ≤ B) (h₂ : ∀ z ∈ Z, ¬q z → f z ≤ D) :
    ∑ z ∈ Z, f z ≤ A*B + C*D := by
  rw [← Finset.sum_filter_add_sum_filter_not Z q f]
  apply add_le_add
  · calc _ ≤ ∑ _ ∈ Z.filter q, B := sum_le_sum fun z hz' => h₁ z (mem_filter.mp hz').1 (mem_filter.mp hz').2
         _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hn hB
  · calc _ ≤ ∑ _ ∈ Z.filter (fun z => ¬q z), D :=
           sum_le_sum fun z hz' => h₂ z (mem_filter.mp hz').1 (mem_filter.mp hz').2
         _ ≤ _ := by
           rw [sum_const,nsmul_eq_mul]
           apply mul_le_mul_of_nonneg_right _ hD
           exact (show ((Z.filter (fun z => ¬q z)).card:ℝ) ≤ Z.card by exact_mod_cast card_le_card (filter_subset _ _)).trans hz

/-- Sum the large-position bounds with cuts at Y and e·Y^0.85. The cut at Y
avoids a logarithmic loss and suffices at exponent 199/200. -/
private theorem unchanged_large_sum {ι : Type*} (Z : Finset ι) (U M : ι → ℝ)
    (e Y a : ℝ) (he : 1 ≤ e) (hY : 1 ≤ Y) (ha : 0 ≤ a)
    (hes : e ≤ 2*Y^(1/3:ℝ)) (has : a ≤ 2*Y^(1/3:ℝ))
    (hsizes : ∀ z ∈ Z, Y^(39/100:ℝ) < U z ∧ U z ≤ 144*e*Y ∧ 0 ≤ M z ∧ M z ≤ U z)
    (hpos : ∀ t : ℝ, 0 < t → ((Z.filter fun z => U z ≤ t).card:ℝ) ≤ 2+192*t/Y)
    (hratio : ∀ z ∈ Z, e*Y^(85/100:ℝ) < U z → M z/U z ≤ 16*Y^(-(1/10):ℝ)) :
    ∑ z ∈ Z, (1+2*e+4*Y*M z/(e*U z)+8*Y*a/U z) ≤
      4000000*Y^(199/200:ℝ)+8*Y/e := by
  have hy : 0<Y := zero_lt_one.trans_le hY
  have hep : 0<e := zero_lt_one.trans_le he
  have hu z (hz : z ∈ Z) : 0 < U z := (Real.rpow_pos_of_pos hy _).trans (hsizes z hz).1
  have hn : (Z.card:ℝ) ≤ 27650*e := by
    have h := hpos (144*e*Y) (by positivity)
    rw [Finset.filter_true_of_mem (fun z hz => (hsizes z hz).2.1)] at h
    have heq : 192*(144*e*Y)/Y = 27648*e := by field_simp; ring
    linarith [h,heq]
  let H := Y^(199/200:ℝ)
  have hsmall (p : ℝ) (hp : p ≤ 199/200) : Y^p ≤ H := Real.rpow_le_rpow_of_exponent_le hY hp
  have hee : e^2 ≤ 4*Y^(2/3:ℝ) := by
    calc _ ≤ (2*Y^(1/3:ℝ))^2 := pow_le_pow_left₀ hep.le hes _
         _ = _ := by rw [mul_pow, sq (Y^(1/3:ℝ)), ← Real.rpow_add hy]; norm_num
  have hconst : (∑ _z ∈ Z, (1+2*e)) ≤ 331800*H := by
    simp only [sum_const, nsmul_eq_mul]
    have h := mul_le_mul hn (by linarith : 1+2*e ≤ 3*e) (by positivity) (by positivity)
    nlinarith only [h,hee,hsmall (2/3) (by norm_num)]
  have hA : (∑ z ∈ Z, 4*Y*M z/(e*U z)) ≤ 8*Y/e+1770368*H := by
    have hsplit := cut_sum Z (fun z => U z ≤ e*Y^(85/100:ℝ)) (fun z => 4*Y*M z/(e*U z))
      (B := 4*Y/e) (D := 64*Y^(9/10:ℝ)/e) (by positivity) (by positivity)
      (hpos _ (by positivity)) hn
    have hbase z (hz : z ∈ Z) (_h : U z ≤ e*Y^(85/100:ℝ)) : 4*Y*M z/(e*U z) ≤ 4*Y/e := by
      rw [div_le_div_iff₀ (mul_pos hep (hu z hz)) hep]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*Y) hep.le) (sub_nonneg.mpr (hsizes z hz).2.2.2)]
    have htail z (hz : z ∈ Z) (hh : ¬U z ≤ e*Y^(85/100:ℝ)) :
        4*Y*M z/(e*U z) ≤ 64*Y^(9/10:ℝ)/e := by
      have h := mul_le_mul_of_nonneg_left (hratio z hz (lt_of_not_ge hh)) (by positivity : 0 ≤ 4*Y)
      have heq : Y^(9/10:ℝ) = Y*Y^(-(1/10):ℝ) := by
        calc _ = Y^(1 + -(1/10):ℝ) := by norm_num
             _ = _ := by rw [Real.rpow_add hy,Real.rpow_one]
      rw [heq]
      calc _ = (4*Y*(M z/U z))/e := by ring
           _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h]) hep.le
    apply (hsplit hbase htail).trans
    have heq : (2+192*(e*Y^(85/100:ℝ))/Y)*(4*Y/e)+27650*e*(64*Y^(9/10:ℝ)/e) =
        8*Y/e + 768*Y^(85/100:ℝ) + 1769600*Y^(9/10:ℝ) := by field_simp; ring
    rw [heq]
    linarith only [hsmall (85/100) (by norm_num),hsmall (9/10) (by norm_num)]
  have hB : (∑ z ∈ Z, 8*Y*a/U z) ≤ 888000*H := by
    have hf := hpos Y hy
    have hcard : ((Z.filter fun z => U z ≤ Y).card:ℝ) ≤ 194 := by
      convert hf using 1; field_simp; ring
    have hsplit := cut_sum Z (fun z => U z ≤ Y) (fun z => 8*Y*a/U z)
      (B := 16*Y^(1 + 1/3 - 39/100:ℝ)) (D := 8*a) (by positivity) (by positivity) hcard hn
    have hbase z (hz : z ∈ Z) (_h : U z ≤ Y) : 8*Y*a/U z ≤ 16*Y^(1+1/3-39/100:ℝ) := by
      calc _ ≤ 8*Y*(2*Y^(1/3:ℝ))/Y^(39/100:ℝ) := div_le_div₀ (by positivity)
             (mul_le_mul_of_nonneg_left has (by positivity))
             (Real.rpow_pos_of_pos hy _) (hsizes z hz).1.le
           _ = _ := by rw [Real.rpow_sub hy,Real.rpow_add hy,Real.rpow_one]; ring
    have htail z (hz : z ∈ Z) (hh : ¬U z ≤ Y) : 8*Y*a/U z ≤ 8*a := by
      rw [div_le_iff₀ (hu z hz)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 8*a) (sub_nonneg.mpr (lt_of_not_ge hh).le)]
    apply (hsplit hbase htail).trans
    have hea := mul_le_mul hes has ha (by positivity : 0 ≤ 2*Y^(1/3:ℝ))
    have hpow : Y^(1/3:ℝ)*Y^(1/3:ℝ) = Y^(2/3:ℝ) := by rw [← Real.rpow_add hy]; norm_num
    nlinarith only [hea,hpow,hsmall (2/3) (by norm_num),hsmall (1+1/3-39/100) (by norm_num)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at hconst
  change _ ≤ 4000000*H+8*Y/e
  have hnon : 0 ≤ H := by dsimp [H]; positivity
  linarith only [hconst,hA,hB, hnon]

/-- Unchanged-largest-interval case of Lemma C.4, on the actual transfer states.
The two size assumptions are precisely the consequences of interval separation in C.24. -/
theorem unchanged_top_forks (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y)
    (hscale : 192*(P.Y:ℝ)^(39/100:ℝ) < P.Y) (b' g : ℕ) :
    let e := r.2.val/g
    let b := r.1.1.val.2/r.2.val
    1 < e → (e:ℝ) ≤ 2*(P.Y:ℝ)^(1/3:ℝ) → (b.gcd b':ℝ) ≤ 2*(P.Y:ℝ)^(1/3:ℝ) →
    (∀ f ∈ S, r.2.val.gcd f.1.2.val = g ∧ b' = f.1.1.1.val.2/f.1.2.val) →
    (S.card:ℝ) ≤ 4000136*(P.Y:ℝ)^(199/200:ℝ)+8*P.Y/e := by
  intro e b he hes has hfam
  let keep := Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P
  let pos := fun f : Fork (splitLive P (liveStorage P m keep)) r => f.1.1.1.val.1
  let A := fun z => framePoint r.1.1.val.1 z g
  let U := fun z => ((A z).2.natAbs:ℝ)
  let M := fun z => ((A z).2.gcd ((A z).1-1):ℝ)
  let Y : ℝ := P.Y
  have hy : 1 ≤ Y := by dsimp [Y]; exact_mod_cast hY
  have hypos : 0 < Y := zero_lt_one.trans_le hy
  have heR : 1 ≤ (e:ℝ) := by exact_mod_cast he.le
  have hu (z : Point) : U z = |((A z).2:ℝ)| := by
    dsimp only [U]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  let small := fun f => U (pos f) ≤ Y^(39/100:ℝ)
  let L := S.filter fun f => ¬small f
  let Z := L.image pos
  have ht := small_coordinate_count P m r (S.filter small) hH hD hs hY hscale b' g he (by
    intro f hf
    obtain ⟨hf,hl⟩ := mem_filter.mp hf
    exact ⟨(hfam f hf).2,(hfam f hf).1, (hu _).symm ▸ hl⟩)
  have hl : (L.card:ℝ) ≤ 4000000*Y^(199/200:ℝ) + 8*Y/e := by
    obtain hL | ⟨f₀,h₀⟩ := L.eq_empty_or_nonempty
    · rw [hL,card_empty,Nat.cast_zero]; positivity
    have source (f) (hf : f ∈ L) := (mem_filter.mp hf).1
    have hbY : P.Y ≤ b' := by
      have h := (mem_filter.mp f₀.2.property).2.2
      have h₁ := (mem_Icc.mp (mem_filter.mp h.1.1.2.2.1.1).1).1
      rw [(hfam f₀ (source _ h₀)).2, ← h.2]; exact h₁
    have counts (t : ℝ) (h : 0 < t) : ((Z.filter fun z => U z ≤ t).card:ℝ) ≤ 2+192*t/Y := by
      let T := L.filter fun f => U (pos f) ≤ t
      have hset : Z.filter (fun z => U z ≤ t) = T.image pos := by
        ext z
        constructor
        · intro hz
          obtain ⟨hz,htz⟩ := mem_filter.mp hz
          obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
          exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,htz⟩,rfl⟩
        · intro hz
          obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨mem_image_of_mem pos (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
      rw [hset]
      have hw := position_count P m keep r T hH hD hs b' g (hY.trans hbY) t h (by
        intro f hf
        obtain ⟨hf,hU⟩ := mem_filter.mp hf
        exact ⟨(hfam f (source _ hf)).2, (hfam f (source _ hf)).1, (hu _).symm ▸ hU⟩)
      apply hw.trans
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hypos (by dsimp [Y]; exact_mod_cast hbY))
    have hsize z (hz : z ∈ Z) :
        Y^(39/100:ℝ)<U z ∧ U z ≤ 144*(e:ℝ)*Y ∧ 0≤M z ∧ M z ≤ U z := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      have h := coordinate_upper P m keep r f hH hD hs
      dsimp only at h
      rw [(hfam f (source _ hf)).1] at h
      have hlarge : Y^(39/100:ℝ) < U (pos f) := lt_of_not_ge (mem_filter.mp hf).2
      have hu0 : 0 < U (pos f) := (Real.rpow_pos_of_pos hypos _).trans hlarge
      have hnat : 0 < (A (pos f)).2.natAbs := by dsimp only [U] at hu0; exact_mod_cast hu0
      refine ⟨hlarge,(hu _).trans_le h, Nat.cast_nonneg _, ?_⟩
      dsimp only [M,U,Int.gcd]
      exact_mod_cast Nat.le_of_dvd hnat (Nat.gcd_dvd_left _ _)
    have ratio z (hz : z ∈ Z) (hth : (e:ℝ)*Y^(85/100:ℝ)<U z) :
        M z/U z ≤ 16*Y^(-(1/10):ℝ) := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      let v : ℤ := (A (pos f)).2.gcd ((A (pos f)).1-1)
      have hn : 0 < U (pos f) := (Real.rpow_pos_of_pos hypos _).trans (hsize _ (mem_image_of_mem pos hf)).1
      have htt : 0 < (A (pos f)).2.natAbs := by dsimp only [U] at hn; exact_mod_cast hn
      have hv : 0 < v := by dsimp [v]; exact_mod_cast Nat.gcd_pos_of_pos_left _ htt
      have h := large_divisor_ratio P m r f hH hD hs hY v hv
      dsimp only at h
      rw [(hfam f (source _ hf)).1] at h
      rw [hu] at hth ⊢
      simpa only [v, M, Int.cast_natCast] using h (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hth
    have sum := unchanged_large_sum Z U M (e:ℝ) Y (b.gcd b') heR hy (by positivity) hes has hsize counts ratio
    rw [Finset.card_eq_sum_card_fiberwise (fun f hf => mem_image_of_mem pos hf), Nat.cast_sum]
    apply (sum_le_sum ?_).trans sum
    intro z hz
    exact large_position_count P m keep r _ hH hD hs hY b' g z he (by
      intro f hf
      obtain ⟨hf,hz⟩ := mem_filter.mp hf
      exact ⟨(hfam f (source _ hf)).1, (hfam f (source _ hf)).2, hz⟩)
  have hp₁ := Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1/3:ℝ) ≤ 199/200)
  have hp₂ := Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (9/10:ℝ) ≤ 199/200)
  have hcard : (S.card:ℝ) = ((S.filter small).card:ℝ) + L.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) small).symm
  change ((S.filter small).card:ℝ) ≤ 4*(e:ℝ)+128*Y^(9/10:ℝ) at ht
  change (e:ℝ) ≤ 2*Y^(1/3:ℝ) at hes
  change _ ≤ 4000136*Y^(199/200:ℝ)+8*Y/e
  linarith only [hp₁,hp₂,ht,hl,hcard,hes]

theorem six_small_marks (P : KcThm26.CM.KSC.SMP) (h₀ : 0 ≤ P.logScale 0)
    (hsep : ∀ j < 6, 7*P.logScale j ≤ P.logScale (j+1)) :
    ∑ j ∈ range 6, 2*P.logScale j ≤ P.logScale 6 / 3 := by
  norm_num [Finset.sum_range_succ]
  linarith [hsep 0 (by norm_num),hsep 1 (by norm_num),hsep 2 (by norm_num),
    hsep 3 (by norm_num),hsep 4 (by norm_num),hsep 5 (by norm_num)]

theorem missing_top (P : KcThm26.CM.KSC.SMP) (hJ : P.Jp = range 7)
    (h₀ : 0 ≤ P.logScale 0) (hsep : ∀ j < 6, 7*P.logScale j ≤ P.logScale (j+1))
    {a n : ℕ} (ha : a ∈ P.active) (hn : n ∣ a) (hp : ¬markAt P 6 a ∣ n) :
    (n:ℝ) ≤ 2*(P.Y:ℝ)^(1/3:ℝ) := by
  let f := markAt P
  let t := fun j => f j a
  obtain ⟨hay,ha'⟩ := mem_filter.mp ha
  have h4 := (mem_Icc.mp hay).2
  have spec := KcThm26.CM.KSC.factors_spec ha'
  have ht (j) (hj : j < 7) : KcThm26.CM.inIntP P.lam P.H j (t j) := spec.1 j (hJ ▸ mem_range.mpr hj)
  have hh : a = (∏ j ∈ range 6, t j)*t 6 := by
    have hz : a = ∏ j ∈ P.Jp, t j := spec.2
    rwa [hJ, Finset.prod_range_succ] at hz
  have hpr := (ht 6 (by norm_num)).1
  have hspos : 0 < ∏ j ∈ range 6, t j := prod_pos fun j hj => (ht j (by have := mem_range.mp hj; omega)).1.pos
  have hcop : Nat.Coprime n (t 6) := (hpr.coprime_iff_not_dvd.mpr hp).symm
  have hd : n ∣ ∏ j ∈ range 6, t j := hcop.dvd_of_dvd_mul_right (hh ▸ hn)
  have h₆a : t 6 ≤ a := by
    rw [hh]
    exact Nat.le_mul_of_pos_left _ hspos
  have hex : (∏ j ∈ range 6, (t j:ℝ)) ≤ Real.exp (P.logScale 6 / 3) := by
    calc _ ≤ ∏ j ∈ range 6, Real.exp (2*P.logScale j) :=
           prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j hj => (ht j (by have := mem_range.mp hj; omega)).2.2.2)
         _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (six_small_marks P h₀ hsep)
  have h₆ : Real.exp (P.logScale 6) ≤ 4*(P.Y:ℝ) := (ht 6 (by norm_num)).2.2.1.le.trans
    (by exact_mod_cast h₆a.trans h4)
  calc (n:ℝ) ≤ ((∏ j ∈ range 6, t j : ℕ):ℝ) := by exact_mod_cast Nat.le_of_dvd hspos hd
       _ = ∏ j ∈ range 6, (t j:ℝ) := by push_cast; rfl
       _ ≤ Real.exp (P.logScale 6 / 3) := hex
       _ = (Real.exp (P.logScale 6))^(1/3:ℝ) := by rw [← Real.exp_mul]; congr 1; ring
       _ ≤ (4*(P.Y:ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le h₆ (by norm_num)
       _ ≤ _ := by
         rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         calc (4:ℝ)^(1/3:ℝ) ≤ (8:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = (2:ℝ)^((3:ℝ)*(1/3)) := by rw [Real.rpow_mul (by norm_num)]; norm_num
              _ = _ := by norm_num

theorem top_not_dvd (P : KcThm26.CM.KSC.SMP) (hH : 4 ≤ P.H) (hi : 6 ∈ P.Jp)
    {a b : ℕ} (ha : a ∈ P.active) (hb : b ∈ P.active) (hne : markAt P 6 a ≠ markAt P 6 b) :
    ¬markAt P 6 a ∣ b := by
  let p := markAt P 6 a
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hp := (KcThm26.CM.KSC.factors_spec ha').1 6 hi
  intro h
  have hbn : b ≠ 0 := by
    have h := (KcThm26.CM.KSC.factors_spec hb').2
    rw [h]
    exact ne_of_gt (prod_pos (fun i hj => ((KcThm26.CM.KSC.factors_spec hb').1 i hj).1.pos))
  have hpf : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, h, hbn⟩
  rw [KcThm26.CM.KSC.factors_image hH hb'] at hpf
  obtain ⟨j,hj,he⟩ := mem_image.mp hpf
  by_cases h6 : 6 = j
  · subst j; exact hne he.symm
  · have hjp := (KcThm26.CM.KSC.factors_spec hb').1 j hj
    change KcThm26.CM.inIntP P.lam P.H 6 p at hp
    rw [he] at hjp
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam := P.lam) hH h6 hp.2.2 hjp.2.2

/-- C.4 when the largest prime of the incoming multiplier stays put and the
departing largest primes of the two rows differ. All inputs now refer to actual
states, their shared divisors and the seven marking intervals. -/
theorem unchanged_top_seven (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P))) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y)
    (hscale : 192*(P.Y:ℝ)^(39/100:ℝ) < P.Y) (b' g : ℕ) (hJ : P.Jp = range 7)
    (h₀ : 0 ≤ P.logScale 0) (hsep : ∀ j < 6, 7*P.logScale j ≤ P.logScale (j+1)) :
    let d := r.2.val
    let e := d/g
    let b := r.1.1.val.2/d
    1 < e → markAt P 6 b ≠ markAt P 6 b' →
    (∀ f ∈ S, d.gcd f.1.2.val = g ∧ b' = f.1.1.1.val.2/f.1.2.val ∧
      markAt P 6 (f.2.val.1.val.2/d) = markAt P 6 (f.2.val.1.val.2/f.1.2.val)) →
    (S.card:ℝ) ≤ 4000136*(P.Y:ℝ)^(199/200:ℝ)+8*P.Y/e := by
  intro d e b he hdiff hstable
  obtain hS | ⟨f,hf⟩ := S.eq_empty_or_nonempty
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hg,hb',htop⟩ := hstable f hf
  have h₆ : 6 ∈ P.Jp := hJ ▸ mem_range.mpr (by norm_num)
  let c := f.2.val.1.val.2
  let d' := f.1.2.val
  let a := c/d
  let a' := c/d'
  let ep := d'/g
  let s := c/d.lcm d'
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  have hd₁ : r.1.1.val.2.gcd c = d := h₁.2
  have hd₂ : f.1.1.1.val.2.gcd c = d' := h₂.2
  have ha₁ := h₁.1.1.2.2.1.1
  have ha₂ := h₁.1.1.2.2.1.2.1
  have ha₃ := h₂.1.1.2.2.1.1
  have ha₄ := h₂.1.1.2.2.1.2.1
  rw [hd₁] at ha₁ ha₂
  rw [hd₂, ← hb'] at ha₃
  rw [hd₂] at ha₄
  change b ∈ P.active at ha₁
  change a ∈ P.active at ha₂
  change b' ∈ P.active at ha₃
  change a' ∈ P.active at ha₄
  obtain ⟨_,_,_,_,hc,ha,ha',_,_,_,_,_⟩ := fork_arithmetic P m _ r f hH hD
  rw [hg] at hc ha ha'
  change a = ep*s at ha
  change a' = e*s at ha'
  change c = g*e*ep*s at hc
  have hsq := (KcThm26.CM.prodcard_members hH
    (mem_filter.mp (P.state_props f.2.val.1.property).2.2.2.1).2).1
  change Squarefree c at hsq
  have hecop : e.Coprime a := by
    have heq : c = (g*e)*a := by rw [hc,ha]; ring
    rw [heq] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1.of_dvd_left (dvd_mul_left _ _)
  have hndiv : ¬markAt P 6 a' ∣ e := by
    intro h
    have hd := KcThm26.CM.KSC.factor_dvd (mem_filter.mp ha₂).2 h₆
    have hpr := ((KcThm26.CM.KSC.factors_spec (mem_filter.mp ha₂).2).1 6 h₆).1
    change markAt P 6 a ∣ a at hd
    change markAt P 6 a = markAt P 6 a' at htop
    rw [← htop] at h
    exact hpr.not_dvd_one (hecop.gcd_eq_one ▸ Nat.dvd_gcd h hd)
  have hsize := missing_top P hJ h₀ hsep ha₄ (show e ∣ a' from ha' ▸ dvd_mul_right _ _) hndiv
  have hdiffsize := missing_top P hJ h₀ hsep ha₁ (Nat.gcd_dvd_left b b')
    (fun h => top_not_dvd P hH h₆ ha₁ ha₃ hdiff (h.trans (Nat.gcd_dvd_right _ _)))
  exact unchanged_top_forks P m r S hH hD hs hY hscale b' g he hsize hdiffsize
    (fun f hf => ⟨(hstable f hf).1,(hstable f hf).2.1⟩)

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
