import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Unlinked
import Conjectures.Goldbach.KcTargetThm113Powers.ChangedFrames

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure.Changed

open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical GoldbachRectangle
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev LiveFork (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop) (r : SplitRow P) :=
  Fork (splitLive P (liveStorage P m keep)) r

/-- The three coordinates whose multiplicity is bounded in (C.23). -/
def triple {P : KcThm26.CM.KSC.SMP} {m : ℕ} {keep : P.Space → Prop} {r : SplitRow P}
    (f : LiveFork P m keep r) : ℕ×ℕ×ℤ :=
  let key := forkKey P m keep r f
  (key.2.1,key.2.2,coord r.1.1.val.1 f.2.val.1.val.1)

private lemma taus (P : KcThm26.CM.KSC.SMP) (x : P.Space) :
    P.s * tau P.r x.1.val.1 ∈ Set.Icc (1:ℝ) 16 :=
  P.wtau _ (P.state_props x.1.property).2.2.1

private theorem determinant_bound (P : KcThm26.CM.KSC.SMP) (w z v : P.Space) :
    |(det w.1.val.1 z.1.val.1:ℝ)|≤16*(|(det w.1.val.1 v.1.val.1:ℝ)|+|(det z.1.val.1 v.1.val.1:ℝ)|) := by
  let T (a : P.Space) := P.s*tau P.r a.1.val.1
  have hT a : 1≤T a ∧ T a≤16 := taus P a
  have he : (det w.1.val.1 z.1.val.1:ℝ)*T v =
      (det w.1.val.1 v.1.val.1:ℝ)*T z-(det z.1.val.1 v.1.val.1:ℝ)*T w := by
    simp [T,det,tau]; ring
  calc _ ≤ |(det w.1.val.1 z.1.val.1:ℝ)| * T v := le_mul_of_one_le_right (abs_nonneg _) (hT v).1
       _ = |(det w.1.val.1 v.1.val.1:ℝ)*T z-(det z.1.val.1 v.1.val.1:ℝ)*T w| := by
         rw [←he,abs_mul,abs_of_nonneg (zero_le_one.trans (hT v).1)]
       _ ≤ |(det w.1.val.1 v.1.val.1:ℝ)*T z|+|(det z.1.val.1 v.1.val.1:ℝ)*T w| := abs_sub .. 
       _ ≤ |(det w.1.val.1 v.1.val.1:ℝ)| * 16+|(det z.1.val.1 v.1.val.1:ℝ)| * 16 := by
         rw [abs_mul _ (T z),abs_mul _ (T w),abs_of_nonneg (zero_le_one.trans (hT z).1),abs_of_nonneg (zero_le_one.trans (hT w).1)]
         gcongr <;> apply (hT _).2
       _ = _ := by ring

private structure Metric (P : KcThm26.CM.KSC.SMP) (w z v : P.Space) (e b b' : ℕ)
    (t : Slice.Triple) (A : Point) (α : ℝ) : Prop where
  he : 0<e
  heB : e≤4*P.Y
  hbB : b'≤4*P.Y
  heSq : Squarefree e
  he' : 1≤t.1 ∧ t.1≤2*e
  hs : 0<t.2.1 ∧ (t.2.1:ℝ)≤4*P.Y/e
  hcop : Nat.Coprime e b' ∧ Nat.Coprime e t.2.1 ∧ Nat.Coprime b' t.2.1
  hdet : A.1*e*((b:ℤ)-t.1*t.2.1)-A.2*t.2.2=(t.1:ℤ)*((b':ℤ)-e*t.2.1)
  hprim : IsCoprime t.2.2 (e:ℤ)
  hA : IsCoprime A.1 A.2
  hd : |(b:ℝ)-t.1*t.2.1|≤3*P.Y
  hu : |(A.2:ℝ)|≤144*e*P.Y
  hτv : (1/16:ℝ)≤t.2.2+((b:ℝ)-t.1*t.2.1)*α ∧ t.2.2+((b:ℝ)-t.1*t.2.1)*α≤16
  hτz : ∃ τz : ℝ, |τz|≤16 ∧ e*τz=(e:ℝ)*A.1+A.2*α

private theorem metric (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop) (r : SplitRow P)
    (f : LiveFork P m keep r) (hH : 4≤P.H) (hD : 1≤P.D) (hs : 0<P.s) (hY : 0<P.Y)
    (g b' : ℕ) (hg : r.2.val.gcd f.1.2.val=g) (hb : b'=f.1.1.1.val.2/f.1.2.val) :
    let d := r.2.val
    let e := d/g
    let b := r.1.1.val.2/d
    let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
    let α := -(d:ℝ)*rrel P.r r.1.1.val.1
    Metric P r.1 f.1.1 f.2.val e b b' (triple f) A α := by
  intro d e b A α
  let t := triple f
  let c := f.2.val.1.val.2
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  obtain ⟨hdet₁,hdet₂,hd,hd',hc,ha,ha',_,hbcol,hge,heep,hcopS⟩ := fork_arithmetic P m keep r f hH hD
  rw [hg] at hd hd' hc ha ha' hge heep hcopS
  have hd0 : d=g*e := hd
  have hep0 : f.1.2.val=g*t.1 := by simpa [t,triple,forkKey,hg] using hd'
  have hc0 : c=g*e*t.1*t.2.1 := by simpa [c,t,triple,forkKey,hg] using hc
  have ha0 : c/d=t.1*t.2.1 := by simpa [c,t,triple,forkKey,hg] using ha
  have ha'0 : c/f.1.2.val=e*t.2.1 := ha'
  have hdpos : 0<d := by change 0<r.2.val; exact hD.trans (h₁.2 ▸ h₁.1.1.2.2.1.2.2.1)
  have hdpos' : 0<f.1.2.val := hD.trans (h₂.2 ▸ h₂.1.1.2.2.1.2.2.1)
  have hgpos : 0<g := by rw [←hg]; exact Nat.gcd_pos_of_pos_left _ hdpos
  have hepos : 0<e := Nat.pos_of_mul_pos_left (hd0 ▸ hdpos)
  have hepPos : 0<t.1 := Nat.pos_of_mul_pos_left (hep0 ▸ hdpos')
  have hD1 : f.1.2.val<2*P.D := h₂.2 ▸ h₂.1.1.2.2.1.2.2.2.1
  have hD2 : P.D≤d := by change P.D≤r.2.val; exact h₁.2 ▸ h₁.1.1.2.2.1.2.2.1
  have hepU : t.1≤2*e := by
    apply Nat.le_of_mul_le_mul_left _ hgpos
    rw [←hep0,mul_left_comm,←hd0]; omega
  have haV : c/d∈Icc P.Y (4*P.Y) := by
    change f.2.val.1.val.2/r.2.val∈_; rw [←h₁.2]; exact (mem_filter.mp h₁.1.1.2.2.1.2.1).1
  have haZ : c/f.1.2.val∈Icc P.Y (4*P.Y) := by
    change f.2.val.1.val.2/f.1.2.val∈_; rw [←h₂.2]; exact (mem_filter.mp h₂.1.1.2.2.1.2.1).1
  have hbV : b∈Icc P.Y (4*P.Y) := by
    change r.1.1.val.2/r.2.val∈_; rw [←h₁.2]; exact (mem_filter.mp h₁.1.1.2.2.1.1).1
  have hbZ : b'∈Icc P.Y (4*P.Y) := by rw [hb,←h₂.2]; exact (mem_filter.mp h₂.1.1.2.2.1.1).1
  rw [ha0] at haV
  rw [ha'0] at haZ
  have hsz := mem_Icc.mp haZ
  have hspos : 0<t.2.1 := Nat.pos_of_mul_pos_left (hY.trans_le hsz.1)
  have hehi : e≤4*P.Y := (Nat.le_mul_of_pos_right _ hspos).trans hsz.2
  have hssq := (KcThm26.CM.prodcard_members hH (mem_filter.mp (P.state_props f.2.val.1.property).2.2.2.1).2).1
  have hedvd : e∣c := hc0 ▸ (dvd_mul_left e g).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hsdvd : t.2.1∣c := hc0 ▸ dvd_mul_left _ _
  have heSq := hssq.squarefree_of_dvd hedvd
  have hbc : Nat.Coprime b' c := hb ▸ hbcol
  have hsC : Nat.Coprime (g*e*t.1) t.2.1 := by simpa [t,triple,forkKey,hg] using hcopS
  have hdiff {a b : ℕ} (ha : a∈Icc P.Y (4*P.Y)) (hb : b∈Icc P.Y (4*P.Y)) :
      |(a:ℝ)-b|≤3*P.Y := by
    have ha := mem_Icc.mp ha; have hb := mem_Icc.mp hb
    have ha₁ : (P.Y:ℝ)≤a := by exact_mod_cast ha.1
    have ha₂ : (a:ℝ)≤4*P.Y := by exact_mod_cast ha.2
    have hb₁ : (P.Y:ℝ)≤b := by exact_mod_cast hb.1
    have hb₂ : (b:ℝ)≤4*P.Y := by exact_mod_cast hb.2
    rw [abs_le]; constructor <;> linarith
  have hdif : |(b:ℝ)-t.1*t.2.1|≤3*P.Y := by simpa using hdiff hbV haV
  have hdif' : |(b':ℝ)-e*t.2.1|≤3*P.Y := by simpa using hdiff hbZ haZ
  have hr : r.1.1.val.2=b*d := by
    change _=(_/r.2.val)*r.2.val; exact (Nat.div_mul_cancel (h₁.2 ▸ Nat.gcd_dvd_left _ _)).symm
  have hr' : f.1.1.1.val.2=b'*f.1.2.val := hb ▸ (Nat.div_mul_cancel (h₂.2 ▸ Nat.gcd_dvd_left _ _)).symm
  have hdet1 : det r.1.1.val.1 f.2.val.1.val.1=(g:ℤ)*e*((t.1:ℤ)*t.2.1-b) := by
    change _=(c:ℤ)-_ at hdet₁
    rw [hdet₁,hc0,hr,hd0]; push_cast; ring
  have hdet2 : det f.1.1.1.val.1 f.2.val.1.val.1=(g:ℤ)*t.1*((e:ℤ)*t.2.1-b') := by
    change _=(c:ℤ)-_ at hdet₂
    rw [hdet₂,hc0,hr',hep0]; push_cast; ring
  obtain ⟨hu,hrel,htz,htv⟩ := fork_frame P m keep r f hH hD hs
  rw [hg] at hu hrel htz htv
  rw [←hb] at hrel
  have hτr : α=(e:ℝ)*(-(g:ℝ)*rrel P.r r.1.1.val.1) := by dsimp [α]; rw [hd0]; push_cast; ring
  have htv' : (t.2.2:ℝ)+((b:ℝ)-t.1*t.2.1)*α∈Set.Icc (1/16:ℝ) 16 := by
    simpa only [hτr,t,triple,forkKey,hg] using htv
  have hrel' : A.2*t.2.2=A.1*(e:ℤ)*b-(t.1:ℤ)*b'+(1-A.1)*e*t.1*t.2.1 := by
    simpa only [A,framePoint,t,triple,forkKey,hg] using hrel
  have hA : IsCoprime A.1 A.2 := primitive_frame_point _ _ _ (P.state_props r.1.1.property).1 (P.state_props f.1.1.1.property).1 hu
  have hP1 := primitive_frame_point r.1.1.val.1 f.2.val.1.val.1 1
    (P.state_props r.1.1.property).1 (P.state_props f.2.val.1.property).1 (by simp [framePoint])
  have hP : IsCoprime t.2.2 (e:ℤ) := by
    have hh : IsCoprime t.2.2 (-det r.1.1.val.1 f.2.val.1.val.1) := by simpa [framePoint,t,triple] using hP1
    apply hh.of_isCoprime_of_dvd_right
    rw [hdet1]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hU : |(A.2:ℝ)| ≤ 144*e*P.Y := by
    have hh := determinant_bound P r.1 f.1.1 f.2.val
    have hu' : (g:ℝ)*A.2 = -(det r.1.1.val.1 f.1.1.1.val.1:ℝ) := by exact_mod_cast hu
    have hgr : 0<(g:ℝ) := by exact_mod_cast hgpos
    apply le_of_mul_le_mul_left (a:=(g:ℝ)) _ hgr
    rw [←abs_of_pos hgr,←abs_mul,hu',abs_neg]
    rw [hdet1,hdet2] at hh
    push_cast at hh
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg g : 0≤(g:ℝ)),abs_of_nonneg (Nat.cast_nonneg e : 0≤(e:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg t.1 : 0≤(t.1:ℝ)),abs_sub_comm ((t.1:ℝ)*t.2.1),abs_sub_comm ((e:ℝ)*t.2.1)] at hh
    have hepR : (t.1:ℝ)≤2*e := by exact_mod_cast hepU
    calc _ ≤ 16*((g:ℝ)*e*|(b:ℝ)-t.1*t.2.1|+g*t.1*|(b':ℝ)-e*t.2.1|) := hh
         _ ≤ 16*((g:ℝ)*e*(3*P.Y)+g*(2*e)*(3*P.Y)) := by gcongr
         _ = _ := by rw [abs_of_pos hgr]; ring
  refine ⟨hepos,hehi,(mem_Icc.mp hbZ).2,heSq,⟨hepPos,hepU⟩,⟨hspos,?_⟩,⟨hbc.symm.coprime_dvd_left hedvd,
    hsC.coprime_dvd_left ((dvd_mul_left e g).trans (dvd_mul_right _ _)),hbc.coprime_dvd_right hsdvd⟩,
    by linear_combination -hrel',hP,hA,hdif,hU,htv',?_⟩
  · apply (le_div_iff₀ (by exact_mod_cast hepos : 0<(e:ℝ))).mpr
    exact_mod_cast (Nat.mul_comm e t.2.1 ▸ hsz.2)
  · let z := (A.1:ℝ)+A.2*(-(g:ℝ)*rrel P.r r.1.1.val.1)
    have hZ : z∈Set.Icc (1/16:ℝ) 16 := htz
    exact ⟨z,abs_le.mpr ⟨by linarith [hZ.1],hZ.2⟩,by dsimp [z]; rw [hτr]; ring⟩

private theorem row_data (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : LiveFork P m keep r) (hH : 4≤P.H) (hD : 1≤P.D) (g b' : ℕ)
    (hg : r.2.val.gcd f.1.2.val=g) (hb : b'=f.1.1.1.val.2/f.1.2.val) :
    f.2.val.1.val.2=g*(r.2.val/g)*(triple f).1*(triple f).2.1 ∧
    f.1.2.val=g*(triple f).1 ∧ f.1.1.1.val.2=b'*f.1.2.val ∧
    det r.1.1.val.1 f.2.val.1.val.1=(f.2.val.1.val.2:ℤ)-r.1.1.val.2 ∧
    det f.1.1.1.val.1 f.2.val.1.val.1=(f.2.val.1.val.2:ℤ)-f.1.1.1.val.2 := by
  obtain ⟨h₁,h₂,_,hd',hc,_⟩ := fork_arithmetic P m keep r f hH hD
  refine ⟨?_,?_,?_,h₁,h₂⟩
  · simpa only [triple,forkKey,hg] using hc
  · simpa only [triple,forkKey,hg] using hd'
  · have hh := (mem_filter.mp f.2.property).2.2.2
    exact hb ▸ (Nat.div_mul_cancel (hh ▸ Nat.gcd_dvd_left _ _)).symm

/-- For fixed b',g the fibres of (e',s,x) on the actual split live forks have
size at most sixteen. A triple determines the column position v, and its
possible second-row positions z lie on a single determinant line based at v. -/
theorem triple_multiplicity (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (S : Finset (LiveFork P m keep r)) (hH : 4≤P.H)
    (hD : 1≤P.D) (hs : 0<P.s) (b' g : ℕ) (he : 1<r.2.val/g)
    (hfamily : ∀ f∈S, r.2.val.gcd f.1.2.val=g ∧ b'=f.1.1.1.val.2/f.1.2.val) :
    S.card ≤ 16*(S.image triple).card := by
  classical
  have hkey := forkKey_inj P m keep r S hH hD hs b' g he hfamily
  have hfib (k : ℕ×ℕ×ℤ) : (S.filter fun f => triple f=k).card≤16 := by
    let T := S.filter fun f => triple f=k
    by_cases hT : T.Nonempty
    swap
    · change T.card≤_; simp [not_nonempty_iff_eq_empty.mp hT]
    obtain ⟨f₀,hf₀⟩ := hT
    let z (f : LiveFork P m keep r) := f.1.1.1.val.1
    let v (f : LiveFork P m keep r) := f.2.val.1.val.1
    have data f (hf : f∈T) := row_data P m keep r f hH hD g b'
      (hfamily f (mem_filter.mp hf).1).1 (hfamily f (mem_filter.mp hf).1).2
    have coord_eq f (hf : f∈T) : triple f=triple f₀ :=
      ((mem_filter.mp hf).2).trans (mem_filter.mp hf₀).2.symm
    have hin : Set.InjOn z (T:Set _) := by
      intro f hf f' hf' hz
      apply hkey (mem_filter.mp hf).1 (mem_filter.mp hf').1
      have hh := (coord_eq f hf).trans (coord_eq f' hf').symm
      exact Prod.ext hz (Prod.ext (congrArg (fun t : ℕ×ℕ×ℤ => t.1) hh) (congrArg (fun t : ℕ×ℕ×ℤ => t.2.1) hh))
    change T.card≤_
    rw [←card_image_of_injOn hin]
    apply det_fiber_sixteen (w:=v f₀) (j:=(f₀.1.1.1.val.2:ℤ)-f₀.2.val.1.val.2)
      hs (P.state_props f₀.2.val.1.property).1 (taus P f₀.2.val)
    intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    have hh := coord_eq f hf
    have d := data f hf
    have d₀ := data f₀ hf₀
    have hcol : f.2.val.1.val.2=f₀.2.val.1.val.2 := d.1.trans (by rw [hh]; exact d₀.1.symm)
    have hrow : f.1.1.1.val.2=f₀.1.1.1.val.2 := by rw [d.2.2.1,d₀.2.2.1,d.2.1,d₀.2.1,hh]
    have hv : v f=v f₀ := coord_injective (P.state_props r.1.1.property).1
      (congrArg (fun t : ℕ×ℕ×ℤ => t.2.2) hh) (d.2.2.2.1.trans (by rw [hcol]; exact d₀.2.2.2.1.symm))
    refine ⟨taus P f.1.1,?_⟩
    rw [←hv]
    have hzv := d.2.2.2.2
    rw [hrow,hcol] at hzv
    dsimp only [z,v]; unfold det at *; linarith only [hzv]
  let V := S.image triple
  have hc := card_eq_sum_card_fiberwise (fun f (hf : f∈S) => (mem_image_of_mem triple hf : triple f∈V))
  calc S.card = ∑ k∈V,(S.filter fun f => triple f=k).card := hc
       _ ≤ ∑ _k∈V,16 := sum_le_sum fun k _ => hfib k
       _ = _ := by simp [V,Nat.mul_comm]

private theorem source_test (P : KcThm26.CM.KSC.SMP) (m : ℕ) (r : SplitRow P)
    (f : LiveFork P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r) :
    ∀ t k : ℤ, 0<t → (t:ℝ)≤(P.Y:ℝ)^(49/100:ℝ) →
      (P.Y:ℝ)^(-(51/100):ℝ) < |(t:ℝ)*(-(r.2.val:ℝ)*rrel P.r r.1.1.val.1)-k| := by
  intro t k ht htU
  have h₁ := (mem_filter.mp f.2.property).2.1
  let b := r.1.1.val.2/r.2.val
  have hb := (P.admissible_divisor r.1.1.property h₁.1.1.2.2.1).1
  have hbm : b∈P.divisors r.1.1.val.2 := by
    change r.1.1.val.2/(r.1.1.val.2.gcd f.2.val.1.val.2)∈_ at hb
    rwa [show r.1.1.val.2.gcd f.2.val.1.val.2=r.2.val from h₁.2] at hb
  have hquot : r.1.1.val.2/b=r.2.val := Nat.div_div_self (h₁.2 ▸ Nat.gcd_dvd_left _ _) (P.state_props r.1.1.property).2.1
  have htcast := Int.toNat_of_nonneg ht.le
  have htR : (t.toNat:ℝ)=t := by exact_mod_cast htcast
  have htest := h₁.1.1.1 b hbm t.toNat (mem_Icc.mpr ⟨by omega,Nat.le_floor (htR ▸ htU)⟩)
  rw [hquot] at htest
  let X := (t.toNat:ℝ)*(r.2.val:ℝ)*rrel P.r r.1.1.val.1
  have h := htest.trans_le (round_le X (-k))
  have he : (t:ℝ)*(-(r.2.val:ℝ)*rrel P.r r.1.1.val.1)-k = -(X-(-k:ℤ)) := by
    dsimp [X]; push_cast; rw [htR]; ring
  rwa [he,abs_neg]

/-- Lemma C.4 for genuine split live forks whenever the largest interval changes.
The two explicit large prime divisors are precisely the data in (C.29).
Everything from the original forks through the rational approximation, slice
construction, congruences, determinant bound and multiplicity is derived here. -/
theorem fork_count : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ (P : KcThm26.CM.KSC.SMP)
    (m : ℕ) (r : SplitRow P) (S : Finset (LiveFork P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r))
    (g b' pe p' : ℕ) [Fact pe.Prime] [Fact p'.Prime],
    4≤P.H → 1≤P.D → 0<P.s → Y₀≤(P.Y:ℝ) →
    pe∣r.2.val/g → p'∣b' → (P.Y:ℝ)^(3/4:ℝ)≤pe → (P.Y:ℝ)^(3/4:ℝ)≤p' →
    (∀ f∈S, r.2.val.gcd f.1.2.val=g ∧ b'=f.1.1.1.val.2/f.1.2.val) →
    (S.card:ℝ)≤K*(P.Y:ℝ)^(199/200:ℝ) := by
  classical
  obtain ⟨K,hK,Y₀,hcount⟩ := Slice.frame_count
  refine ⟨16*K,by positivity,max 1 Y₀,?_⟩
  intro P m r S g b' pe p' _ _ hH hD hs hY₀ hpe hp'b hpL hp'L hfamily
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hS]; positivity
  obtain ⟨f₀,hf₀⟩ := hS
  let e := r.2.val/g
  let b := r.1.1.val.2/r.2.val
  let α := -(r.2.val:ℝ)*rrel P.r r.1.1.val.1
  let V := S.image triple
  have hY : 0<P.Y := by exact_mod_cast (zero_lt_one.trans_le ((le_max_left ..).trans hY₀) : (0:ℝ)<P.Y)
  let A (f : LiveFork P m (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.sharpSource P) r) := framePoint r.1.1.val.1 f.1.1.1.val.1 g
  have hmet f (hf : f∈S) : Metric P r.1 f.1.1 f.2.val e b b' (triple f) (A f) α :=
    metric P m _ r f hH hD hs hY g b' (hfamily f hf).1 (hfamily f hf).2
  have M₀ := hmet f₀ hf₀
  have hcpe : ¬pe∣b' := fun h => (Fact.out : pe.Prime).not_dvd_one (M₀.hcop.1.gcd_eq_one ▸ Nat.dvd_gcd hpe h)
  have hcp' : ¬p'∣e := fun h => (Fact.out : p'.Prime).not_dvd_one (M₀.hcop.1.gcd_eq_one ▸ Nat.dvd_gcd h hp'b)
  have hpeL : pe≤e := Nat.le_of_dvd M₀.he hpe
  have he1 : 1<e := (Fact.out : pe.Prime).one_lt.trans_le hpeL
  have hcan t (ht : t∈V) : ∃ f∈S, triple f=t := mem_image.mp ht
  let lift t := if h:t∈V then (hcan t h).choose else f₀
  have hl t (ht : t∈V) : lift t∈S ∧ triple (lift t)=t := by simpa [lift,ht] using (hcan t ht).choose_spec
  have M t (ht : t∈V) : Metric P r.1 (lift t).1.1 (lift t).2.val e b b' t (A (lift t)) α := by
    have h := hmet _ (hl t ht).1
    rwa [(hl t ht).2] at h
  let j t := (A (lift t)).1
  let u t := (A (lift t)).2
  let γ₁ := (A f₀).2
  let γ₂ := -(A f₀).1
  have hγ : (γ₁:ZMod p')≠0 ∨ (γ₂:ZMod p')≠0 := by
    by_contra! h
    have h1 : ((A f₀).1:ZMod p')=0 := by simpa [γ₂] using h.2
    have h2 : ((A f₀).2:ZMod p')=0 := h.1
    obtain ⟨a,b,hsrc⟩ := M₀.hA
    have hh := congrArg (Int.castRingHom (ZMod p')) hsrc
    simp [h1,h2] at hh
  have hline t (ht : t∈V) : (γ₁:ZMod p')*(j t:ℤ)+(γ₂:ZMod p')*(u t:ℤ)=0 := by
    have hh := fork_frame_dvd P m _ r f₀ (lift t) hH hD hs b' g (hfamily _ hf₀).2
      (hfamily _ (hl t ht).1).2 (hfamily _ hf₀).1 (hfamily _ (hl t ht).1).1
    have hh' := (show (p':ℤ)∣b' by exact_mod_cast hp'b).trans hh
    have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hh'
    change (((A f₀).1*(A (lift t)).2-(A (lift t)).1*(A f₀).2:ℤ):ZMod p')=0 at heq
    push_cast at heq
    dsimp only [γ₁,γ₂,j,u]; push_cast; linear_combination -heq
  let frames : Slice.Frames e pe p' b b' P.Y α V := {
    j := j, u := u, γ₁ := γ₁, γ₂ := γ₂, hγ := hγ, hline := hline
    hdet := fun t ht => (M t ht).hdet, hprim := fun t ht => (M t ht).hprim
    hep := fun t ht => (M t ht).he', hs := fun t ht => (M t ht).hs
    hspe := fun t ht hz => (Fact.out : pe.Prime).not_dvd_one ((M t ht).hcop.2.1.gcd_eq_one ▸
      Nat.dvd_gcd hpe ((ZMod.natCast_eq_zero_iff ..).mp hz))
    hsp' := fun t ht hz => (Fact.out : p'.Prime).not_dvd_one ((M t ht).hcop.2.2.gcd_eq_one ▸
      Nat.dvd_gcd hp'b ((ZMod.natCast_eq_zero_iff ..).mp hz))
    hd := fun t ht => (M t ht).hd, hu := fun t ht => (M t ht).hu
    hτv := fun t ht => (M t ht).hτv, hτz := fun t ht => (M t ht).hτz }
  have hp'U : p'≤4*P.Y := (Nat.le_of_dvd (lt_of_lt_of_le hY (by
    have hlive := (mem_filter.mp f₀.2.property).2.2
    rw [(hfamily f₀ hf₀).2,←hlive.2]
    exact (mem_Icc.mp (mem_filter.mp hlive.1.1.2.2.1.1).1).1)) hp'b).trans M₀.hbB
  have hv := hcount P.Y ((le_max_right ..).trans hY₀) e pe p' b b' α V M₀.he M₀.heSq hpe hcp' hcpe hp'b
    (hpL.trans (by exact_mod_cast hpeL)) hpL hp'L (by exact_mod_cast M₀.heB) (by exact_mod_cast hp'U)
    (source_test P m r f₀) frames
  have hc := triple_multiplicity P m _ r S hH hD hs b' g he1 hfamily
  calc (S.card:ℝ) ≤ 16*(V.card:ℝ) := by exact_mod_cast hc
       _ ≤ 16*(K*(P.Y:ℝ)^(1-1/200:ℝ)) := by gcongr
       _ = _ := by rw [show (1-1/200:ℝ)=199/200 by norm_num]; ring

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure.Changed
