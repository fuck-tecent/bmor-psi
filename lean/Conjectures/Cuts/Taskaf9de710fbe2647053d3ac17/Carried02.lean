import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried01

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace Density
open Finset
noncomputable def Jt (q w a:ℕ) (t:ℝ):Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n =>n.Coprime w ∧ n % q = a)
noncomputable def count (q w a:ℕ) (t:ℝ):=(Jt q w a t).card
noncomputable def zfD {q w a n:ℕ} {t:ℝ} (ht:0 ≤ t) :
    n ∈ Jt q w a t ↔ 0 < n ∧ (n:ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a:=by
  simp only [Jt,mem_filter,mem_Icc,Nat.le_floor_iff ht]; tauto
noncomputable def split {q w p a b:ℕ} (hp:p.Prime) (hw:p.Coprime w) (hq:p.Coprime q)
    (hb:b < q) (hab:(p*b) % q = a) {t:ℝ} (ht:0 ≤ t) :
    count q w a t = count q (w*p) a t+count q w b (t/p):=by
  classical
  have pp:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have ht':0 ≤ t/p:=div_nonneg ht pp.le
  have kept:(Jt q w a t).filter (fun n =>¬ p ∣ n) = Jt q (w*p) a t:=by
    ext n
    simp only [mem_filter,zfD ht,Nat.coprime_mul_iff_right]
    have e:n.Coprime p ↔ ¬ p ∣ n:=Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have YQ (m:ℕ):p*m ∈ Jt q w a t ↔ m ∈ Jt q w b (t/p):=by
    have e:(p*m) % q = a ↔ m % q = b:=by
      have h:(p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm,fun z =>z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
    rw [zfD ht,zfD ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]
    exact fun _ _ _ _ =>hw
  have removed:(Jt q w b (t/p)).card = ((Jt q w a t).filter (fun n =>p ∣ n)).card:=by
    apply card_bij (fun m _ =>p*m)
    · intro m hm; exact mem_filter.mpr ⟨(YQ m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh,m,rfl⟩:=mem_filter.mp hn
      exact ⟨m,(YQ m).mp hh,rfl⟩
  unfold count
  rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n =>p ∣ n)).symm
noncomputable def Qr (q w:ℕ) (ρ E:ℝ):Prop:=∀ a < q,a.Coprime q → ∀ t:ℝ,0 ≤ t →
  |(count q w a t:ℝ) - ρ*t| ≤ E
noncomputable def zcU (q p:ℕ):Prop:=∀ a:Fin q,a.val.Coprime q →
  ∃ b:Fin q,b.val.Coprime q ∧ (p*b.val) % q = a.val
instance (q p:ℕ):Decidable (zcU q p):=by unfold zcU; infer_instance
noncomputable def lift {q w p:ℕ} {ρ E:ℝ} (hp:p.Prime) (hw:p.Coprime w) (hq:p.Coprime q)
    (hi:zcU q p) (prev:Qr q w ρ E) :
    Qr q (w*p) (ρ*(1 - 1/(p:ℝ))) (2*E):=by
  intro a ha hc t ht
  obtain ⟨b,hb,hab⟩:=hi ⟨a,ha⟩ hc
  have lhs:=abs_le.mp (prev a ha hc t ht)
  have rhs:=abs_le.mp (prev b.val b.isLt hb (t/p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq:(count q w a t:ℝ) = (count q (w*p) a t:ℝ)+(count q w b.val (t/p):ℝ):=by
    exact_mod_cast split hp hw hq b.isLt hab ht
  rw [show ρ*(1 - 1/(p:ℝ))*t = ρ*t - ρ*(t/p) by ring]
  exact abs_le.mpr ⟨by linarith only [eq,lhs.1,rhs.2],by linarith only [eq,lhs.2,rhs.1]⟩
noncomputable def zgG {q w k a:ℕ} (hk:k ∣ w^5) (t:ℝ) :
    count q (k*w) a t = count q w a t:=by
  unfold count Jt
  congr 1; ext n
  simp only [mem_filter,Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨h1,⟨_,h2⟩,h3⟩ =>⟨h1,h2,h3⟩,
         fun ⟨h1,h2,h3⟩ =>⟨h1,⟨(h2.pow_right 5).coprime_dvd_right hk,h2⟩,h3⟩⟩
noncomputable def Uc {q w k:ℕ} {ρ E:ℝ} (hk:k ∣ w^5)
    (h:Qr q (k*w) ρ E):Qr q w ρ E:=by
  intro a ha hc t ht
  simpa only [zgG hk] using h a ha hc t ht
noncomputable def zgH {q w a:ℕ} (hc:a.Coprime q) (t:ℝ) :
    count q (q*w) a t = count q w a t:=by
  unfold count Jt
  congr 1; ext n
  simp only [mem_filter,Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨h1,⟨_,h2⟩,h3⟩; exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    have hnq:n.Coprime q:=by
      change Nat.gcd n q = 1
      rw [Nat.gcd_comm,Nat.gcd_rec,h3]
      exact hc
    exact ⟨h1,⟨hnq,h2⟩,h3⟩
noncomputable def FE {q w:ℕ} {ρ E:ℝ}
    (h:Qr q (q*w) ρ E):Qr q w ρ E:=by
  intro a ha hc t ht
  simpa only [zgH hc] using h a ha hc t ht
end Density
end
section
namespace LogAbel
open MeasureTheory Finset intervalIntegral
open scoped Interval
noncomputable def count (c:ℕ → ℝ) (t:ℝ):=∑ k ∈ Finset.Icc 0 ⌊t⌋₊,c k
noncomputable def weighted (c:ℕ → ℝ) {b u ρ E L:ℝ} (hb:0 < b) (hu:b ≤ u)
    (hlog:0 ≤ L+Real.log u)
    (h:∀ t ∈ Set.Icc b u,|count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*c k) -
      ((L+Real.log u)*ρ*u - (L+Real.log b)*count c b - ρ*(u - b))| ≤
      E*(L+Real.log u+Real.log (u/b)):=by
  have hup:0 < u:=hb.trans_le hu
  have hc:ContinuousOn (fun t:ℝ =>t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht =>(hb.trans_le ht.1).ne'
  have hi:IntegrableOn (fun t:ℝ =>t⁻¹) (Set.Icc b u) volume:=hc.integrableOn_Icc
  have hd:deriv (fun t:ℝ =>L+Real.log t) = fun t =>t⁻¹:=by
    ext t; simp [Real.deriv_log]
  have abel:=sum_mul_eq_sub_sub_integral_mul (f:=fun t:ℝ =>L+Real.log t) c hb.le hu
    (fun t ht =>((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd,← intervalIntegral.integral_of_le hu] at abel
  change _ = (L+Real.log u)*count c u - (L+Real.log b)*count c b -
    ∫ t in b..u,t⁻¹*count c t at abel
  have intR:IntervalIntegrable (fun t:ℝ =>t⁻¹*count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE:IntervalIntegrable (fun t:ℝ =>E*t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con:IntervalIntegrable (fun _:ℝ =>ρ) volume b u:=intervalIntegrable_const
  have estimates (t:ℝ) (ht:t ∈ Set.Icc b u) :
      ρ - E*t⁻¹ ≤ t⁻¹*count c t ∧ t⁻¹*count c t ≤ ρ+E*t⁻¹:=by
    rcases abs_le.mp (h t ht) with ⟨low,high⟩
    have pos:=hb.trans_le ht.1
    have hcanc:t*t⁻¹ = 1:=mul_inv_cancel₀ pos.ne'
    have hid:ρ*(t*t⁻¹) = ρ:=by rw [hcanc,mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le),hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le),hid]
  have ilo:=integral_mono_on hu (con.sub intE) intR (fun t ht =>(estimates t ht).1)
  have ihi:=integral_mono_on hu intR (con.add intE) (fun t ht =>(estimates t ht).2)
  have eval:(∫ t in b..u,E*t⁻¹) = E*Real.log (u/b):=by
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE,intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const,smul_eq_mul,eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu,le_rfl⟩) with ⟨low,high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog,ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog,ilo]⟩
end LogAbel
end
section
namespace Long
open Finset WheelCert LogShort LogSplit Density
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def VO (B x:ℕ):=(Icc 1 (x/B)).filter (fun d =>d.Coprime zh)
noncomputable def Vu (q B x:ℕ):=(VO B x).filter (fun d =>d.Coprime q)
noncomputable def JI (q B x:ℕ):=(Vu q B x).filter (fun d =>μ d ≠ 0)
noncomputable def F9 (B n:ℕ):=n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime zh ∧ dm.2.Coprime zh)
noncomputable def UH (q B x d a:ℕ):=(Ioc B (x/d)).filter (fun m =>m.Coprime zh ∧ (d*m) % q = a)
noncomputable def Y1 (B x d:ℕ):ℝ:=(x:ℝ)/d*(Real.log x - 1) - B*(Real.log ((d:ℝ)*B) - 1)
noncomputable def zfC (B n:ℕ):long B n = ∑ dm ∈ F9 B n,
    (μ dm.1:ℝ)*Real.log (dm.1*dm.2:ℕ):=by
  change ((VR zh μ*Ew (VR zh ζ) B) n)*Real.log n = _
  rw [ArithmeticFunction.mul_apply,Finset.sum_mul,F9,sum_filter]
  apply sum_congr rfl
  rintro ⟨d,m⟩ h
  obtain ⟨eq,hn⟩:=Nat.mem_divisorsAntidiagonal.mp h
  change d*m = n at eq
  have hm:m ≠ 0:=by intro z; simp [z] at eq; omega
  change (if d.Coprime zh then (μ d:ℝ) else 0) *
      ((if m.Coprime zh then ((ζ m:ℕ):ℝ) else 0) -
       (if m ≤ B then (if m.Coprime zh then ((ζ m:ℕ):ℝ) else 0) else 0))*Real.log n =
    (if B < m ∧ d.Coprime zh ∧ m.Coprime zh then (μ d:ℝ)*Real.log (d*m:ℕ) else 0)
  have hz:(ζ m:ℕ) = 1:=by simp [ArithmeticFunction.zeta_apply,hm]
  by_cases hB:m ≤ B
  · simp [hB,Nat.not_lt.mpr hB]
  · by_cases hd:d.Coprime zh <;> by_cases hc:m.Coprime zh <;>
      simp [hB,Nat.lt_of_not_ge hB,hd,hc,hz,eq]
    rw [ite_eq_left hc,ite_eq_left hd,ite_eq_left ⟨hd,hc⟩]
noncomputable def zrj {q B x d a:ℕ} (hc:a.Coprime q) (hnd:¬ d.Coprime q) :
    UH q B x d a = ∅:=by
  ext m
  simp only [UH,mem_filter,notMem_empty,iff_false]
  rintro ⟨_,_,Ye⟩
  apply hnd
  have hg1:Nat.gcd d q ∣ d*m:=dvd_mul_of_dvd_left (Nat.gcd_dvd_left d q) m
  have hg2:Nat.gcd d q ∣ q:=Nat.gcd_dvd_right d q
  have hga:Nat.gcd d q ∣ a:=by
    rw [← Ye]
    exact (Nat.dvd_mod_iff hg2).mpr hg1
  have h1:Nat.gcd d q ∣ Nat.gcd a q:=Nat.dvd_gcd hga hg2
  rw [hc.gcd_eq_one] at h1
  exact Nat.eq_one_of_dvd_one h1
noncomputable def zuk (q B a x:ℕ) (hB:0 < B) (hc:a.Coprime q) :
    (∑ n ∈ (range (x+1)).filter (fun n =>n % q = a),long B n) =
      ∑ d ∈ Vu q B x,(μ d:ℝ) * ∑ m ∈ UH q B x d a,Real.log (d*m:ℕ):=by
  classical
  let rows:=(range (x+1)).filter (fun n =>n % q = a)
  let pairs:=rows.biUnion (F9 B)
  let zcI:=fun dm:ℕ × ℕ =>(μ dm.1:ℝ)*Real.log (dm.1*dm.2:ℕ)
  have unique:(↑rows:Set ℕ).PairwiseDisjoint (F9 B):=by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm:ℕ × ℕ):dm ∈ pairs ↔ dm.1 ∈ VO B x ∧ dm.2 ∈ UH q B x dm.1 a:=by
    obtain ⟨d,m⟩:=dm
    change (d,m) ∈ rows.biUnion (F9 B) ↔ _
    simp only [mem_biUnion,rows,mem_filter,mem_range,F9,Nat.mem_divisorsAntidiagonal,
      VO,UH,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n,⟨hx,hr⟩,⟨prod,hn⟩,hm,hd,hcw⟩
      subst n
      have hdpos:0 < d:=Nat.pos_of_ne_zero (fun z =>hn (by simp [z]))
      have hdx:d*B ≤ x:=(Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx:m*d ≤ x:=by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos,(Nat.le_div_iff_mul_le hB).mpr hdx⟩,hd⟩,
        ⟨⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr hmx⟩,hcw,hr⟩⟩
    · rintro ⟨⟨⟨hdp,hdx⟩,hd⟩,⟨⟨hm,hmx⟩,hcw,hr⟩⟩
      have pos:0 < d*m:=Nat.mul_pos hdp (by omega)
      have lim:=(Nat.le_div_iff_mul_le (show 0 < d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d*m,⟨by omega,hr⟩,⟨rfl,pos.ne'⟩,hm,hd,hcw⟩
  have hfull:(∑ n ∈ rows,long B n) = ∑ d ∈ VO B x,(μ d:ℝ) * ∑ m ∈ UH q B x d a,Real.log (d*m:ℕ):=by
    calc
      _ = ∑ n ∈ rows,∑ dm ∈ F9 B n,zcI dm:=by simp_rw [zfC]; rfl
      _ = ∑ dm ∈ pairs,zcI dm:=(sum_biUnion unique).symm
      _ = ∑ d ∈ VO B x,∑ m ∈ UH q B x d a,zcI (d,m) :=
        sum_finset_product pairs (VO B x) (fun d =>UH q B x d a) fibers
      _ = _:=by simp only [mul_sum]; rfl
  rw [hfull,Vu,Finset.sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hdq:d.Coprime q
  · simp [hdq]
  · simp [hdq,zrj hc hdq]
end Long
end
section
namespace SharpLong
open Finset WheelCert LogShort LogSplit Density Long
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def zcL (q w:ℕ) (ρ b e:ℝ):=∀ a < q,a.Coprime q → |(count q w a b:ℝ) - ρ*b| ≤ e
noncomputable def zqD (q d:ℕ) (hq:0 < q) (hc:d.Coprime q):zcU q d:=by
  letI:NeZero q:=⟨hq.ne'⟩
  intro a ha
  let u:=(ZMod.unitOfCoprime d hc)⁻¹*ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u:ZMod q).val,ZMod.val_lt _⟩,ZMod.val_coe_unit_coprime u,?_⟩
  change (d*(u:ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  have eu:(d:ZMod q)*(u:ZMod q) = (a.val:ZMod q):=by
    rw [← ZMod.coe_unitOfCoprime d hc,← ZMod.coe_unitOfCoprime a.val ha,← Units.val_mul]
    simp [u]
  rw [eu,ZMod.val_natCast_of_lt a.isLt]
noncomputable def zb8 (q w a m:ℕ):ℝ:=if m.Coprime w ∧ m % q = a then 1 else 0
noncomputable def zgF {q w a:ℕ} (hw:1 < w) (t:ℝ) :
    LogAbel.count (zb8 q w a) t = (count q w a t:ℝ):=by
  have sets:((Finset.Icc 0 ⌊t⌋₊).filter (fun n =>n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n =>n.Coprime w ∧ n % q = a):=by
    ext n; simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases z:n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold LogAbel.count zb8 count Jt
  rw [Finset.sum_boole,sets]
noncomputable def zcI {q w a:ℕ} {ρ E b u L E₀ D:ℝ} (hw:1 < w) (ha:a < q)
    (hc:a.Coprime q) (den:Qr q w ρ E) (ep:zcL q w ρ b E₀)
    (hE:0 ≤ E) (he:0 ≤ E₀) (hD:39*E+29*E₀ ≤ 29*D)
    (hb:0 < b) (hu:b ≤ u) (hL:0 ≤ L+Real.log b) (ratio:29*Real.log (u/b) ≤ 10*(L+Real.log u)) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*zb8 q w a k) -
        ρ*(u*(L+Real.log u - 1) - b*(L+Real.log b - 1))| ≤ D*(L+Real.log u):=by
  have hmu:=Real.log_le_log hb hu
  have lu:0 ≤ L+Real.log u:=by linarith only [hmu,hL]
  have h:=LogAbel.weighted (zb8 q w a) hb hu lu (ρ:=ρ) (E:=E) (fun t ht =>by
    rw [zgF hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [zgF hw] at h
  obtain ⟨el,er⟩:=abs_le.mp h
  obtain ⟨bl,br⟩:=abs_le.mp (ep a ha hc)
  have budget:E*(L+Real.log u+Real.log (u/b))+E₀*(L+Real.log b) ≤ D*(L+Real.log u):=by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE,mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left br hL,budget],
    by linarith only [er,mul_le_mul_of_nonneg_left bl hL,budget]⟩
noncomputable def zsh {B x d:ℕ} (bp:0 < B) (dp:0 < d) (xp:0 < x) (power:x^19 ≤ B^29) :
    29*Real.log (((x:ℝ)/d)/B) ≤ 10*(Real.log d+Real.log ((x:ℝ)/d)):=by
  have VD:(x:ℝ)^19 ≤ (B:ℝ)^29:=by exact_mod_cast power
  have xr:=(Nat.cast_pos.mpr xp:(0:ℝ) < x)
  have dr:=(Nat.cast_pos.mpr dp:(0:ℝ) < d)
  have br:=(Nat.cast_pos.mpr bp:(0:ℝ) < B)
  have logPow:=Real.log_le_log (pow_pos xr 19) VD
  have ld:0 ≤ Real.log (d:ℝ):=Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow,Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne',Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld,logPow]
noncomputable def row {q B x d a:ℕ} {ρ E E₀ D:ℝ} (hq:0 < q)
    (ha:a < q) (hc:a.Coprime q) (den:Qr q zh ρ E) (hB:0 < B)
    (ep:zcL q zh ρ B E₀) (hE:0 ≤ E) (he:0 ≤ E₀) (hD:39*E+29*E₀ ≤ 29*D)
    (xp:0 < x) (power:x^19 ≤ B^29) (hd:d ∈ Vu q B x) :
    |(∑ m ∈ UH q B x d a,Real.log (d*m:ℕ)) - ρ*Y1 B x d| ≤ D*Real.log x:=by
  obtain ⟨hd_divs,dc⟩:=mem_filter.mp hd
  obtain ⟨hI,_hcW⟩:=mem_filter.mp hd_divs
  obtain ⟨hdp,hdX⟩:=mem_Icc.mp hI
  have dp:(0:ℝ) < d:=by exact_mod_cast hdp
  have bp:(0:ℝ) < B:=by exact_mod_cast hB
  have bound:(B:ℝ) ≤ (x:ℝ)/d:=by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX:B*d ≤ x)
  obtain ⟨r,hr,Ye⟩:=zqD q d hq dc ⟨a,ha⟩ hc
  have congruence (m:ℕ):(d*m) % q = a ↔ m % q = r.val:=by
    have h:(d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h =>h.mul_left d⟩
    change (d*m) % q = (d*r.val) % q ↔ m % q = r.val % q at h
    simpa only [Ye,Nat.mod_eq_of_lt r.isLt] using h
  have logd:0 ≤ Real.log (d:ℝ):=Real.log_nonneg (by exact_mod_cast hdp)
  have logB:0 ≤ Real.log (B:ℝ):=Real.log_nonneg (by exact_mod_cast hB)
  have h:=zcI (w:=zh) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB)
    (zsh hB hdp xp power)
  have hx:(0:ℝ) < x:=(div_pos_iff_of_pos_right dp).mp (bp.trans_le bound)
  have logX:Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ):=by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX,← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq:⌊(x:ℝ)/d⌋₊ = x/d:=by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z:ℝ =>z - ρ*Y1 B x d)
  unfold UH
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp:0 < m:=by have:=(Finset.mem_Ioc.mp hm).1; omega
  have mp:(0:ℝ) < (m:ℝ):=by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases Pt:m.Coprime zh ∧ m % q = r.val <;> simp [zb8,congruence m,Pt]
noncomputable def total {q B x a:ℕ} {ρ E E₀ D:ℝ} (hq:0 < q)
    (ha:a < q) (hc:a.Coprime q) (den:Qr q zh ρ E) (hB:0 < B)
    (hx:1 ≤ x) (hE:0 ≤ E) (ep:zcL q zh ρ B E₀) (he:0 ≤ E₀)
    (hD:39*E+29*E₀ ≤ 29*D) (power:x^19 ≤ B^29) :
    |(∑ n ∈ (range (x+1)).filter (fun n =>n % q = a),long B n) -
      ρ * ∑ d ∈ Vu q B x,(μ d:ℝ)*Y1 B x d| ≤
      ((JI q B x).card:ℝ)*(D*Real.log x):=by
  rw [zuk q B a x hB hc,Finset.mul_sum,← Finset.sum_sub_distrib]
  have pos:0 ≤ D*Real.log x:=mul_nonneg (by linarith only [he,hE,hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ Vu q B x,|(μ d:ℝ)*(∑ m ∈ UH q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*Y1 B x d)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Vu q B x,(if μ d ≠ 0 then (D*Real.log x) else 0):=by
      apply sum_le_sum
      intro d hd
      by_cases hz:μ d = 0
      · simp [hz]
      · have hr:=row hq ha hc den hB ep hE he hD hx power hd
        rw [if_pos hz,show (μ d:ℝ)*(∑ m ∈ UH q B x d a,Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*Y1 B x d) = (μ d:ℝ)*((∑ m ∈ UH q B x d a,Real.log (d*m:ℕ)) -
                ρ*Y1 B x d) by ring,abs_mul]
        have one:|(μ d:ℝ)| ≤ 1:=by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _:=by rw [← sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl
end SharpLong
end
section
namespace EndpointRank
open Finset Density
noncomputable def zfE {q w a n:ℕ} {t:ℝ} (ht:0 ≤ t) :
    n ∈ Jt q w a t ↔ 0 < n ∧ (n:ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a:=by
  simp only [Jt,mem_filter,mem_Icc,Nat.le_floor_iff ht]; tauto
noncomputable def zt4 {q w p a b:ℕ} (hp:p.Prime) (hw:p.Coprime w) (hq:p.Coprime q)
    (hb:b < q) (hab:(p*b) % q = a) {t:ℝ} (ht:0 ≤ t) :
    count q w a t = count q (w*p) a t+count q w b (t/p):=by
  classical
  have pp:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have ht':0 ≤ t/p:=div_nonneg ht pp.le
  have kept:(Jt q w a t).filter (fun n =>¬ p ∣ n) = Jt q (w*p) a t:=by
    ext n; simp only [mem_filter,zfE ht,Nat.coprime_mul_iff_right]
    have e:n.Coprime p ↔ ¬ p ∣ n:=Nat.coprime_comm.trans hp.coprime_iff_not_dvd; tauto
  have YQ (m:ℕ):p*m ∈ Jt q w a t ↔ m ∈ Jt q w b (t/p):=by
    have e:(p*m) % q = a ↔ m % q = b:=by
      have h:(p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm,fun z =>z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
    rw [zfE ht,zfE ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]; exact fun _ _ _ _ =>hw
  have removed:(Jt q w b (t/p)).card = ((Jt q w a t).filter (fun n =>p ∣ n)).card:=by
    apply card_bij (fun m _ =>p*m)
    · intro m hm; exact mem_filter.mpr ⟨(YQ m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn; obtain ⟨hh,m,rfl⟩:=mem_filter.mp hn; exact ⟨m,(YQ m).mp hh,rfl⟩
  unfold count; rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n =>p ∣ n)).symm
noncomputable def QZ (q a n:ℕ):ℕ :=
  if Nat.beq n 0 then 0 else Nat.div (Nat.sub (Nat.add n q) a) q
noncomputable def Qx (q w:ℕ) (f:ℕ → ℕ → ℕ) :=
  ∀ a < q,a.Coprime q → ∀ n:ℕ,count q w a n = f a n
noncomputable def initial {q:ℕ} (hq:1 < q):Qx q q (QZ q):=by
  intro a ha hc n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap:0 < a:=by
    by_contra! h
    have e:=Nat.eq_zero_of_le_zero h
    subst a
    have hq1:q = 1:=by simpa using hc
    omega
  unfold QZ
  by_cases hn0:n = 0
  · subst hn0; simp
  · have hbeq:Nat.beq n 0 = false:=by
      rw [Bool.eq_false_iff]; intro h; exact hn0 (Nat.eq_of_beq_eq_true h)
    rw [hbeq,ite_eq_right Bool.false_ne_true]
    change _ = (n+q - a)/q
    symm
    calc
      _ = (range ((n+q - a)/q)).card:=(card_range _).symm
      _ = _:=by
        apply card_bij (fun j _ =>q*j+a)
        · intro j hj
          have jm:=mem_range.mp hj
          have le:=(Nat.le_div_iff_mul_le (by omega:0 < q)).mp (show j+1 ≤ (n+q - a)/q by omega)
          have sum:q*j+a ≤ n:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
          have rem:(q*j+a) % q = a:=by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
          have cop:(q*j+a).Coprime q:=by simpa [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec (q*j+a) q,rem] using hc
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cop,rem⟩
        · intro i _ j _ eq
          exact Nat.eq_of_mul_eq_mul_left (by omega:0 < q) (show q*i = q*j by omega)
        · intro m hm
          obtain ⟨⟨_,h⟩,_,r⟩:=(by simpa only [mem_filter,mem_Icc] using hm:(1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ m % q = a)
          have e:=Nat.div_add_mod m q; rw [r] at e
          refine ⟨m/q,mem_range.mpr ?_,e⟩
          apply Nat.lt_of_succ_le
          apply (Nat.le_div_iff_mul_le (by omega:0 < q)).2
          rw [Nat.succ_mul,Nat.mul_comm (m/q) q]; omega
noncomputable def step (q p z:ℕ) (f:ℕ → ℕ → ℕ) (a n:ℕ):ℕ :=
  if Nat.beq n 0 then 0 else Nat.sub (f a n) (f (Nat.mod (Nat.mul a z) q) (Nat.div n p))
noncomputable def zek (q p z:ℕ):=∀ a:Fin q,a.val.Coprime q →
    ((a.val*z) % q).Coprime q ∧ (p*((a.val*z) % q)) % q = a.val
instance (q p z:ℕ):Decidable (zek q p z):=by unfold zek; infer_instance
noncomputable def extend {q w p z:ℕ} {f:ℕ → ℕ → ℕ} (hq:0 < q) (hp:p.Prime) (cw:p.Coprime w)
    (cq:p.Coprime q) (hz:zek q p z) (hf:Qx q w f) :
    Qx q (w*p) (step q p z f):=by
  intro a ha hc n
  by_cases hn0:n = 0
  · subst hn0; simp [step,count,Jt]
  · have hbeq:Nat.beq n 0 = false:=by
      rw [Bool.eq_false_iff]; intro h; exact hn0 (Nat.eq_of_beq_eq_true h)
    obtain ⟨c,r⟩:=hz ⟨a,ha⟩ hc
    change ((a*z) % q).Coprime q at c
    change (p*((a*z) % q)) % q = a at r
    have b:=Nat.mod_lt (a*z) hq
    have eq:=zt4 hp cw cq b r (t:=(n:ℝ)) (by positivity)
    have floors:count q w ((a*z) % q) ((n:ℝ)/p) = count q w ((a*z) % q) ((n/p:ℕ):ℝ):=by
      unfold count Jt; rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
    rw [floors,hf a ha hc n,hf _ b c] at eq
    unfold step; rw [hbeq,ite_eq_right Bool.false_ne_true]
    change count q (w*p) a ↑n = f a n - f ((a*z) % q) (n/p)
    omega
noncomputable def Ur {q w k:ℕ} {f:ℕ → ℕ → ℕ} (hk:k ∣ w^5)
    (h:Qx q (k*w) f):Qx q w f:=by
  intro a ha hc n; simpa only [zgG hk] using h a ha hc n
noncomputable def FW {q w:ℕ} {f:ℕ → ℕ → ℕ}
    (h:Qx q (q*w) f):Qx q w f:=by
  intro a ha hc n; simpa only [zgH hc] using h a ha hc n
noncomputable def Q7 (q Y7 n D:ℕ) (f:ℕ → ℕ → ℕ):Bool :=
  (List.range q).all fun a =>!decide (a.Coprime q) ||
    let v:=f a n
    let lhs:=Nat.mul (Nat.mul 200560490130 Y7) v
    let rhs:=Nat.mul 30656102400 n
    let tol:=Nat.mul (Nat.mul 200560490130 Y7) D
    Nat.ble lhs (Nat.add rhs tol) && Nat.ble rhs (Nat.add lhs tol)
noncomputable def cutoff {q Y7 n D:ℕ} {f:ℕ → ℕ → ℕ} (heff:0 < Y7)
    (hf:Qx q 200560490130 f) (ok:Q7 q Y7 n D f = true)
    {a:ℕ} (ha:a < q) (hc:a.Coprime q) :
    |(count q 200560490130 a n:ℝ) - ((30656102400:ℝ)/(200560490130*Y7))*n| ≤ D:=by
  have prop:=List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || _) = true at prop
  have rest:=(Bool.or_eq_true_iff.mp prop).resolve_left (by simp [hc])
  obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp rest
  have p1:200560490130*Y7*f a n ≤ 30656102400*n+200560490130*Y7*D :=
    Nat.le_of_ble_eq_true h1
  have p2:30656102400*n ≤ 200560490130*Y7*f a n+200560490130*Y7*D :=
    Nat.le_of_ble_eq_true h2
  let h:ℝ:=200560490130*(Y7:ℝ)
  have heffR:(0:ℝ) < Y7:=by exact_mod_cast heff
  have hp:0 < h:=by dsimp [h]; positivity
  have l:h*(f a n) ≤ 30656102400*(n:ℝ)+h*D:=by dsimp only [h]; exact_mod_cast p1
  have u:30656102400*(n:ℝ) ≤ h*(f a n)+h*D:=by dsimp only [h]; exact_mod_cast p2
  rw [hf a ha hc n,abs_le]
  change -(D:ℝ) ≤ _ - (30656102400/h)*n ∧ _ - (30656102400/h)*n ≤ _
  constructor <;> (field_simp [hp.ne']; first | linarith only [l] | linarith only [u])
end EndpointRank
end
section
namespace FastScan
open Finset Density Words
noncomputable def hit (q P a n:ℕ):ℕ:=if n % q = a ∧ n.Coprime P then 1 else 0
noncomputable def Jx (q P a n:ℕ):=∑ i ∈ range n,hit q P a i
noncomputable def zrx (q P a n:ℕ) (hd:q ∣ P) :
    Jx q P a (P+n) = Jx q P a P+Jx q P a n:=by
  have eq (j:ℕ):hit q P a (P+j) = hit q P a j:=by
    have e:(P+j) % q = j % q:=by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    have c:(P+j).Coprime P ↔ j.Coprime P:=by
      simp [Nat.coprime_iff_gcd_eq_one,Nat.add_comm P j,Nat.gcd_add_self_left]
    simp only [hit,e,c]
  simp only [Jx,sum_range_add,eq]
noncomputable def zmI (q P a k r:ℕ) (hd:q ∣ P) :
    Jx q P a (k*P+r) = k*Jx q P a P+Jx q P a r:=by
  induction k with
  | zero =>simp
  | succ k ih =>rw [show (k+1)*P+r = P+(k*P+r) by ring,zrx q P a _ hd,ih]; ring
noncomputable def count_eq (q P a:ℕ) (hP:1 < P) (t:ℝ) :
    count q P a t = Jx q P a (⌊t⌋₊ + 1):=by
  have eq:(Icc 1 ⌊t⌋₊).filter (fun n =>n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊ + 1)).filter (fun n =>n % q = a ∧ n.Coprime P):=by
    ext n; simp only [mem_filter,mem_Icc,mem_range]
    by_cases h0:n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_,h⟩,c,r⟩; exact ⟨by omega,r,c⟩
      · rintro ⟨h,r,c⟩; exact ⟨⟨by omega,by omega⟩,c,r⟩
  simp only [count,Jt,eq,card_filter,Jx,hit]
abbrev zgi:ℕ:=140737488355328
noncomputable def zbc (M p ph:ℕ):ℕ :=
  let base:=Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 48 M)) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 48 p)) 1)
  Nat.shiftLeft base (Nat.mul 48 ph)
noncomputable def zgA (M P T E Tq ones topMask tlVec:ℕ) (psInv:List (ℕ × ℕ)) (a:ℕ):Bool :=
  zb (psInv.foldl (fun acc pp =>
    let p:=pp.1
    let invq:=pp.2
    let ph:=Nat.mod (Nat.mul (Nat.sub p (Nat.mod a p)) invq) p
    Nat.lor acc (zbc M p ph)) 0) fun hitW =>
  zb (Nat.xor ones (Nat.land ones hitW)) fun ind =>
  zb (prefixW 48 M ind) fun wVec =>
  if !Nat.beq (Nat.shiftRight wVec (Nat.mul 48 (Nat.sub M 1))) T then false else
  zb (Nat.mul wVec P) fun pwVec =>
  zb (Nat.sub (Nat.shiftLeft pwVec 48) (Nat.shiftLeft (Nat.mul P T) (Nat.mul 48 M))) fun pvVec =>
  zb (Nat.mul ones E) fun eVec =>
  zb (Nat.add tlVec (Nat.mul ones (Nat.mul T a))) fun tmVec =>
  zb (Nat.add tlVec (Nat.mul ones Tq)) fun thVec =>
  Zq topMask pvVec (Nat.add tlVec eVec) &&
  Zq topMask tmVec (Nat.add pvVec eVec) &&
  Zq topMask pwVec (Nat.add tmVec eVec) &&
  Zq topMask thVec (Nat.add pwVec eVec)
noncomputable def Q0 (q T E:ℕ) (psInv:List (ℕ × ℕ)):Bool :=
  zb (psInv.map Prod.fst).prod fun M =>
  zb (Nat.mul q M) fun P =>
  zb (Nat.mul T q) fun Tq =>
  zb (zm 48 M) fun ones =>
  zb (Nat.mul ones zgi) fun topMask =>
  zb (Nat.mul (Nat.sub (prefixW 48 M ones) ones) Tq) fun tlVec =>
  (List.range q).all fun a =>!decide (a.Coprime q) || zgA M P T E Tq ones topMask tlVec psInv a
noncomputable def QQ (q M a j:ℕ):ℕ :=
  ((range j).filter (fun i =>(q*i+a).Coprime M)).card
noncomputable def zl9 (q M a j:ℕ) :
    QQ q M a j = ∑ i ∈ range j,if (q*i+a).Coprime M then 1 else 0:=by
  unfold QQ; rw [Finset.card_filter]
noncomputable def zuZ {M p ph j:ℕ} (hp:0 < p) (hd:p ∣ M) (hph:ph < p) (hj:j < M) :
    (zbc M p ph).testBit (48*j) = decide (j % p = ph):=by
  obtain ⟨k,rfl⟩:=hd
  unfold zbc
  change ((((1 <<< (48*(p*k))) - 1)/((1 <<< (48*p)) - 1)) <<< (48*ph)).testBit (48*j) = _
  rw [Nat.testBit_shiftLeft]
  have h48p:0 < 48*p:=by omega
  have hmul_assoc:48*(p*k) = (48*p)*k:=by ring
  have I9:((1 <<< ((48*p)*k)) - 1)/((1 <<< (48*p)) - 1) =
      word (2^(48*p)) k (fun _ =>1):=by
    rw [Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← zcs (48*p) k h48p,
      Nat.mul_div_cancel _ (by have:=Nat.one_lt_two_pow h48p.ne'; omega)]
  rw [hmul_assoc,I9]
  have YX:∀ i < k,(1:ℕ) < 2^(48*p):=fun _ _ =>Nat.one_lt_two_pow h48p.ne'
  by_cases hle:ph ≤ j
  · have h48le:48*ph ≤ 48*j:=Nat.mul_le_mul_left 48 hle
    have Qm:48*j - 48*ph = 48*(j - ph):=(Nat.mul_sub 48 j ph).symm
    rw [decide_eq_true h48le,Bool.true_and,Qm,QI h48p _ YX]
    have YW:48*(j - ph)/(48*p) = (j - ph)/p:=Nat.mul_div_mul_left (j - ph) p (by decide)
    have Ye:48*(j - ph) % (48*p) = 48*((j - ph) % p):=Nat.mul_mod_mul_left 48 (j - ph) p
    have hqlt:(j - ph)/p < k:=(Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
    rw [YW,Ye,decide_eq_true hqlt,Bool.true_and]
    have hbit1 (n:ℕ):(1:ℕ).testBit n = decide (n = 0):=by
      change (2^0:ℕ).testBit n = _; rw [Nat.testBit_two_pow]; simp [eq_comm]
    rw [hbit1]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero,show (48:ℕ) ≠ 0 by decide,false_or]
    constructor
    · intro h0
      have hdvd:p ∣ (j - ph):=Nat.dvd_of_mod_eq_zero h0
      obtain ⟨c,hc⟩:=hdvd
      have hj_eq:j = p*c+ph:=by omega
      rw [hj_eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hph]
    · intro hmod_eq
      have hdm:=Nat.div_add_mod j p
      rw [hmod_eq] at hdm
      have hsub_eq:j - ph = p*(j/p):=by omega
      rw [hsub_eq,Nat.mul_mod_right]
  · have h48lt:¬ 48*ph ≤ 48*j:=by omega
    rw [decide_eq_false h48lt,Bool.false_and]
    have hne:j % p ≠ ph:=by rw [Nat.mod_eq_of_lt (by omega:j < p)]; omega
    simp [hne]
noncomputable def zrz {q a p invq j:ℕ} (hp:p.Prime) (hinv:(q*invq) % p = 1) :
    j % p = ((p - a % p)*invq) % p ↔ p ∣ (q*j+a):=by
  have hp0:0 < p:=hp.pos
  have hqa:(q*(((p - a % p)*invq) % p)+a) % p = 0:=by
    have h1:q*(((p - a % p)*invq) % p)+a ≡ q*((p - a % p)*invq)+a [MOD p] :=
      ((Nat.mod_modEq _ _).mul_left q).add_right a
    have h2:q*((p - a % p)*invq)+a = (q*invq)*(p - a % p)+a:=by ring
    have hinvM:q*invq ≡ 1 [MOD p]:=by change (q*invq) % p = 1 % p; rw [hinv,Nat.mod_eq_of_lt hp.one_lt]
    have h3:(q*invq)*(p - a % p)+a ≡ 1*(p - a % p)+a % p [MOD p] :=
      (hinvM.mul_right (p - a % p)).add (Nat.mod_modEq a p).symm
    have hlt:a % p < p:=Nat.mod_lt a hp0
    have h4:1*(p - a % p)+a % p = p:=by omega
    have hall:q*(((p - a % p)*invq) % p)+a ≡ p [MOD p]:=by
      rw [h2] at h1
      have h13:=h1.trans h3
      rwa [h4] at h13
    change _ % p = p % p at hall
    rwa [Nat.mod_self] at hall
  constructor
  · intro heq
    apply Nat.dvd_of_mod_eq_zero
    have hm:q*j+a ≡ q*(j % p)+a [MOD p] :=
      ((Nat.mod_modEq j p).symm.mul_left q).add_right a
    change (q*j+a) % p = (q*(j % p)+a) % p at hm
    rw [hm,heq,hqa]
  · intro hd
    have h0:(q*j+a) % p = 0:=Nat.mod_eq_zero_of_dvd hd
    have h1:(invq*(q*j+a)) % p = 0:=by rw [Nat.mul_mod,h0,Nat.mul_zero,Nat.zero_mod]
    have h2:(invq*(q*(((p - a % p)*invq) % p)+a)) % p = 0:=by
      rw [Nat.mul_mod,hqa,Nat.mul_zero,Nat.zero_mod]
    have zqc:(invq*(q*j+a)) % p = (j % p+(invq*a) % p) % p:=by
      rw [Nat.mul_add,Nat.add_mod,show invq*(q*j) = (q*invq)*j by ring,
        Nat.mul_mod (q*invq),hinv,one_mul,Nat.mod_mod]
    have zqm:(invq*(q*(((p - a % p)*invq) % p)+a)) % p =
        ((((p - a % p)*invq) % p)+(invq*a) % p) % p:=by
      rw [Nat.mul_add,Nat.add_mod,show invq*(q*(((p - a % p)*invq) % p)) = (q*invq)*(((p - a % p)*invq) % p) by ring,
        Nat.mul_mod (q*invq),hinv,one_mul,Nat.mod_mod,Nat.mod_mod]
    rw [zqc] at h1; rw [zqm] at h2
    have hm1:j % p < p:=Nat.mod_lt _ hp0
    have hm2:((p - a % p)*invq) % p < p:=Nat.mod_lt _ hp0
    have hma:(invq*a) % p < p:=Nat.mod_lt _ hp0
    have hmod_eq:(j % p+(invq*a) % p) % p = (((p - a % p)*invq) % p+(invq*a) % p) % p:=h1.trans h2.symm
    have hcancel:j % p ≡ ((p - a % p)*invq) % p [MOD p] :=
      Nat.ModEq.add_right_cancel' ((invq*a) % p) hmod_eq
    change j % p % p = _ % p at hcancel
    rwa [Nat.mod_eq_of_lt hm1,Nat.mod_eq_of_lt hm2] at hcancel
noncomputable def zov (q a M:ℕ) (psInv:List (ℕ × ℕ))
    (Pt:∀ pp ∈ psInv,pp.1.Prime ∧ pp.1 ∣ M ∧ (q*pp.2) % pp.1 = 1)
    {j:ℕ} (hj:j < M) (acc:ℕ) :
    (psInv.foldl (fun x pp =>
      Nat.lor x (zbc M pp.1 (Nat.mod (Nat.mul (Nat.sub pp.1 (Nat.mod a pp.1)) pp.2) pp.1))) acc).testBit (48*j) =
      (acc.testBit (48*j) || psInv.any (fun pp =>decide (pp.1 ∣ (q*j+a)))):=by
  induction psInv generalizing acc with
  | nil =>simp
  | cons pp l ih =>
    have hp:=Pt pp List.mem_cons_self
    simp only [List.foldl_cons,List.any_cons,
      ih (fun t ht =>Pt t (List.mem_cons_of_mem _ ht))]
    change ((acc ||| zbc M pp.1 (((pp.1 - a % pp.1)*pp.2) % pp.1)).testBit (48*j) || _) = _
    rw [Nat.testBit_or,
      zuZ hp.1.pos hp.2.1 (Nat.mod_lt _ hp.1.pos) hj,
      show decide (j % pp.1 = ((pp.1 - a % pp.1)*pp.2) % pp.1) = decide (pp.1 ∣ (q*j+a)) from
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact zrz hp.1 hp.2.2),
      Bool.or_assoc]
noncomputable def zqC {q a:ℕ} {psInv:List (ℕ × ℕ)}
    (Pt:∀ pp ∈ psInv,pp.1.Prime ∧ (q*pp.2) % pp.1 = 1) :
    let M:=(psInv.map Prod.fst).prod
    let ones:=zm 48 M
    let hitW:=psInv.foldl (fun acc pp =>
      Nat.lor acc (zbc M pp.1 (Nat.mod (Nat.mul (Nat.sub pp.1 (Nat.mod a pp.1)) pp.2) pp.1))) 0
    Nat.xor ones (Nat.land ones hitW) =
      word (2^48) M (fun j =>if (q*j+a).Coprime M then 1 else 0):=by
  intro M ones hitW
  have YX:∀ j < M,(if (q*j+a).Coprime M then 1 else 0) < 2^48:=fun _ _ =>by split_ifs <;> decide
  have h1fit:∀ j < M,(1:ℕ) < 2^48:=fun _ _ =>by decide
  have Ug:ones = word (2^48) M (fun _ =>1):=QG 48 M (by decide)
  apply Nat.eq_of_testBit_eq
  intro b
  change (ones ^^^ (ones &&& hitW)).testBit b = _
  rw [Nat.testBit_xor,Nat.testBit_and,Ug,QI (by decide) _ h1fit,QI (by decide) _ YX]
  by_cases live:b/48 < M
  · by_cases zbit:b % 48 = 0
    · have hbe:48*(b/48) = b:=by omega
      have h1tb:(1:ℕ).testBit 0 = true:=by decide
      rw [decide_eq_true live,Bool.true_and,zbit,h1tb,Bool.true_and,Bool.true_xor]
      conv_lhs =>rw [← hbe]
      have hgood':∀ pp ∈ psInv,pp.1.Prime ∧ pp.1 ∣ M ∧ (q*pp.2) % pp.1 = 1:=fun pp hpp =>
        ⟨(Pt pp hpp).1,List.dvd_prod (List.mem_map.mpr ⟨pp,hpp,rfl⟩),(Pt pp hpp).2⟩
      dsimp only [hitW]
      rw [zov q a M psInv hgood' live 0,Nat.zero_testBit,Bool.false_or]
      have hiff:(¬ psInv.any (fun pp =>decide (pp.1 ∣ (q*(b/48)+a))) = true) ↔
          (q*(b/48)+a).Coprime M:=by
        simp only [List.any_eq_true,decide_eq_true_eq,not_exists,not_and]
        constructor
        · intro hall
          have Yf:∀ pp ∈ psInv,(q*(b/48)+a).Coprime pp.1:=fun pp hpp =>
            Nat.coprime_comm.mpr ((Pt pp hpp).1.coprime_iff_not_dvd.mpr (hall pp hpp))
          have haux:∀ (l:List (ℕ × ℕ)),(∀ pp ∈ l,(q*(b/48)+a).Coprime pp.1) →
              (q*(b/48)+a).Coprime (l.map Prod.fst).prod:=by
            intro l
            induction l with
            | nil =>intro _; simp
            | cons pp l ih =>
              intro h
              rw [List.map_cons,List.prod_cons,Nat.coprime_mul_iff_right]
              exact ⟨h pp List.mem_cons_self,ih (fun t ht =>h t (List.mem_cons_of_mem _ ht))⟩
          exact haux psInv Yf
        · intro Yf pp hpp hd
          have hd2:pp.1 ∣ M:=List.dvd_prod (List.mem_map.mpr ⟨pp,hpp,rfl⟩)
          have h1:=Nat.dvd_gcd hd hd2
          rw [Yf.gcd_eq_one] at h1
          exact (Pt pp hpp).1.ne_one (Nat.eq_one_of_dvd_one h1)
      by_cases hc:(q*(b/48)+a).Coprime M
      · rw [ite_eq_left hc,h1tb]
        have hf:psInv.any (fun pp =>decide (pp.1 ∣ (q*(b/48)+a))) = false :=
          Bool.eq_false_iff.mpr (hiff.mpr hc)
        rw [hf]; rfl
      · rw [ite_eq_right hc,Nat.zero_testBit]
        have ht:psInv.any (fun pp =>decide (pp.1 ∣ (q*(b/48)+a))) = true:=by
          cases hv:psInv.any (fun pp =>decide (pp.1 ∣ (q*(b/48)+a)))
          · exfalso; exact hc (hiff.mp (by rw [hv]; exact Bool.false_ne_true))
          · rfl
        rw [ht]; rfl
    · have h1f:(1:ℕ).testBit (b % 48) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow zbit)
      have h0f:(if (q*(b/48)+a).Coprime M then 1 else 0).testBit (b % 48) = false:=by
        split_ifs <;> simp [h1f]
      simp [live,h1f,h0f]
  · simp [live]
noncomputable def zgp {q M a:ℕ} (hq:1 < q) (ha:a < q) (hc:a.Coprime q) (n:ℕ) :
    Jx q (q*M) a (n+1) = QQ q M a ((n+q - a)/q):=by
  have hq0:0 < q:=by omega
  have ap:0 < a:=by
    by_contra! h
    have e:=Nat.eq_zero_of_le_zero h
    subst a
    have hq1:q = 1:=by simpa using hc
    omega
  unfold Jx hit QQ
  rw [← Finset.card_filter]
  symm
  apply card_bij (fun j _ =>q*j+a)
  · intro j hj
    obtain ⟨hh,cpM⟩:=mem_filter.mp hj
    have jm:=mem_range.mp hh
    have le:=(Nat.le_div_iff_mul_le hq0).mp (show j+1 ≤ (n+q - a)/q by omega)
    have ZM:q*j+a ≤ n:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
    have Ye:(q*j+a) % q = a:=by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
    have cpq:(q*j+a).Coprime q:=by
      change Nat.gcd (q*j+a) q = 1
      rw [Nat.gcd_comm,Nat.gcd_rec,Ye]; exact hc
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),Ye,Nat.coprime_mul_iff_right.mpr ⟨cpq,cpM⟩⟩
  · intro i _ j _ heq; exact Nat.eq_of_mul_eq_mul_left hq0 (by omega)
  · intro m hm
    obtain ⟨hmr,Ye,cpP⟩:=mem_filter.mp hm
    have hml:m ≤ n:=by have:=mem_range.mp hmr; omega
    have e:=Nat.div_add_mod m q; rw [Ye] at e
    have cpM:(q*(m/q)+a).Coprime M:=e.symm ▸ (Nat.coprime_mul_iff_right.mp cpP).2
    refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_,cpM⟩,e⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hq0).mpr
    rw [Nat.succ_mul,Nat.mul_comm (m/q) q]; omega
set_option maxHeartbeats 800000 in
noncomputable def sound {q T E:ℕ} {psInv:List (ℕ × ℕ)} (hq:1 < q)
    (Pt:∀ pp ∈ psInv,pp.1.Prime ∧ (q*pp.2) % pp.1 = 1)
    (zfc:0 < (psInv.map Prod.fst).prod)
    (Vs:(q*(psInv.map Prod.fst).prod)*(psInv.map Prod.fst).prod+E < 2^47)
    (zpL:T ≤ (psInv.map Prod.fst).prod)
    (ok:Q0 q T E psInv = true) :
    let M:=(psInv.map Prod.fst).prod
    Qr q (q*M) ((T:ℝ)/((q*M:ℕ):ℝ)) ((E:ℝ)/((q*M:ℕ):ℝ)):=by
  intro M
  let P:=q*M
  have Ej:0 < P:=Nat.mul_pos (by omega) zfc
  have hP1:1 < P:=Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right q zfc)
  have hd:q ∣ P:=dvd_mul_right q M
  have zxh:M < 2^47:=by
    have h1:M ≤ P*M:=Nat.le_mul_of_pos_left M Ej
    have h2:P*M+E < 2^47:=Vs
    omega
  have hones_eq:zm 48 M = word (2^48) M (fun _ =>1):=QG 48 M (by decide)
  have hramp:(prefixW 48 M (zm 48 M) - zm 48 M)*(T*q) = word (2^48) M (fun j =>T*(q*j)):=by
    have hsum1:∑ _j ∈ range M,(1:ℕ) < 2^48 - 1:=by simp; omega
    rw [hones_eq,zaZ (by decide) _ hsum1,J4 _ _ _ _ (fun i _ =>by simp)]
    rw [ZQ]
    apply sum_congr rfl; intro i _; simp; ring
  unfold Q0 at ok
  simp only [bindN_eq] at ok
  intro a ha hc t ht
  have ap:0 < a:=by
    by_contra! h
    have e:=Nat.eq_zero_of_le_zero h
    subst a
    have hq1:q = 1:=by simpa using hc
    omega
  have za:=List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  have hcc:=(Bool.or_eq_true_iff.mp za).resolve_left (by simp [hc])
  unfold zgA at hcc
  simp only [bindN_eq] at hcc
  have hind:=zqC (q:=q) (a:=a) Pt
  dsimp only at hind
  change Nat.xor (zm 48 M) (Nat.land (zm 48 M) _) = _ at hind
  rw [hind] at hcc
  have hind_sum:∑ j ∈ range M,(if (q*j+a).Coprime M then 1 else 0) < 2^48 - 1:=by
    have hle:∑ j ∈ range M,(if (q*j+a).Coprime M then 1 else 0) ≤ M:=by
      calc _ ≤ ∑ _j ∈ range M,1:=sum_le_sum fun _ _ =>by split_ifs <;> decide
        _ = M:=by simp
    omega
  have hwVec:prefixW 48 M (word (2^48) M (fun j =>if (q*j+a).Coprime M then 1 else 0)) =
      word (2^48) M (fun j =>QQ q M a (j+1)):=by
    rw [zaZ (by decide) _ hind_sum]
    apply sum_congr rfl; intro i _
    dsimp only
    rw [zl9]
  rw [hwVec] at hcc
  have hap_le (j:ℕ) (hj:j ≤ M):QQ q M a j ≤ M:=by
    unfold QQ
    exact (Finset.card_filter_le _ _).trans (by simp; omega)
  have hw_fit:∀ j < M,QQ q M a (j+1) < 2^48:=fun j hj =>
    (hap_le (j+1) hj).trans_lt (by omega)
  have hlast_lane:word (2^48) M (fun j =>QQ q M a (j+1)) >>> (48*(M - 1)) = QQ q M a M:=by
    have hltM:M - 1 < M:=by omega
    have hlw:=Kp 48 M (fun j =>QQ q M a (j+1)) hw_fit hltM
    have hsub1:M - 1+1 = M:=by omega
    rw [hsub1] at hlw
    have hwhole:=QD (2^48) M (fun j =>QQ q M a (j+1)) (by decide) hw_fit
    have hdiv_lt:word (2^48) M (fun j =>QQ q M a (j+1))/(2^48)^(M - 1) < 2^48:=by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
      rwa [← pow_succ',show (M - 1)+1 = M by omega]
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
    rw [← Nat.mod_eq_of_lt hdiv_lt]
    simpa [ZT,Nat.shiftRight_eq_div_pow,pow_mul] using hlw
  have hapM:QQ q M a M = T:=by
    by_contra hne
    have hbf:Nat.beq (Nat.shiftRight (word (2^48) M (fun j =>QQ q M a (j+1))) (Nat.mul 48 (Nat.sub M 1))) T = false:=by
      rw [Bool.eq_false_iff]; intro h
      have heq:=Nat.eq_of_beq_eq_true h
      change word (2^48) M (fun j =>QQ q M a (j+1)) >>> (48*(M - 1)) = T at heq
      rw [hlast_lane] at heq; exact hne heq
    rw [hbf] at hcc; simp at hcc
  have hbt:Nat.beq (Nat.shiftRight (word (2^48) M (fun j =>QQ q M a (j+1))) (Nat.mul 48 (Nat.sub M 1))) T = true:=by
    change Nat.beq (word (2^48) M (fun j =>QQ q M a (j+1)) >>> (48*(M - 1))) T = true
    rw [hlast_lane,hapM]
    exact Nat.beq_refl T
  rw [hbt] at hcc
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hcc
  change (_ && _ && _ && _) = true at hcc
  simp only [Bool.and_eq_true] at hcc
  obtain ⟨⟨⟨hc1,hc2⟩,hc3⟩,hc4⟩:=hcc
  have hpw:word (2^48) M (fun j =>QQ q M a (j+1))*P =
      word (2^48) M (fun j =>P*QQ q M a (j+1)):=by
    rw [ZQ]; apply sum_congr rfl; intro i _; ring
  have hpv:(word (2^48) M (fun j =>P*QQ q M a (j+1)) <<< 48) - ((P*T) <<< (48*M)) =
      word (2^48) M (fun j =>P*QQ q M a j):=by
    apply Nat.sub_eq_of_eq_add
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul]
    have hsplit:word (2^48) (M+1) (fun j =>P*QQ q M a j) =
        word (2^48) M (fun j =>P*QQ q M a j)+(P*T)*(2^48)^M:=by
      unfold word; rw [sum_range_succ]; dsimp only; rw [hapM]
    rw [← hsplit]
    have zfr:word (2^48) (M+1) (fun j =>P*QQ q M a j) =
        word (2^48) M (fun j =>P*QQ q M a (j+1))*2^48:=by
      rw [show M+1 = 1+M by omega,Words.split (2^48) 1 M]
      simp only [word,Finset.range_one,Finset.sum_singleton,pow_zero,Nat.mul_one,QQ,
        Finset.range_zero,Finset.filter_empty,Finset.card_empty,Nat.mul_zero,Nat.zero_add,
        pow_one,Nat.mul_comm (2^48),Nat.add_comm 1]
    exact zfr.symm
  have htop_eq:zm 48 M*zgi = zm 48 M*2^(48 - 1):=rfl
  have heVec:zm 48 M*E = word (2^48) M (fun _ =>E):=by
    rw [hones_eq,ZQ]; simp only [one_mul]
  have htmVec:(prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*(T*a) =
      word (2^48) M (fun j =>T*(q*j+a)):=by
    rw [hramp,hones_eq,ZQ,Z2]; simp only [one_mul]
    apply sum_congr rfl; intro i _; ring
  have hthVec:(prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*(T*q) =
      word (2^48) M (fun j =>T*(q*j+q)):=by
    rw [hramp,hones_eq,ZQ,Z2]; simp only [one_mul]
    apply sum_congr rfl; intro i _; ring
  have hPM:P*M+E < 2^(48 - 1):=Vs
  have hTM:T*P ≤ P*M:=by rw [Nat.mul_comm P M]; exact Nat.mul_le_mul_right P zpL
  have hqj_le (j:ℕ) (hj:j < M):q*j+q ≤ P:=by
    dsimp [P]; have h1:j+1 ≤ M:=hj
    simpa [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left q h1
  have hfit_pv:∀ j < M,P*QQ q M a j < 2^(48 - 1):=fun j hj =>
    lt_of_le_of_lt (Nat.mul_le_mul_left P (hap_le j hj.le)) (by omega)
  have hfit_pw:∀ j < M,P*QQ q M a (j+1) < 2^(48 - 1):=fun j hj =>
    lt_of_le_of_lt (Nat.mul_le_mul_left P (hap_le (j+1) hj)) (by omega)
  have hfit_pve:∀ j < M,P*QQ q M a j+E < 2^(48 - 1):=fun j hj =>
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left P (hap_le j hj.le)) E) hPM
  have hfit_pwe:∀ j < M,P*QQ q M a (j+1)+E < 2^(48 - 1):=fun j hj =>
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left P (hap_le (j+1) hj)) E) hPM
  have hfit_tle:∀ j < M,T*(q*j)+E < 2^(48 - 1):=fun j hj =>by
    have h1:=Nat.mul_le_mul_left T (by have:=hqj_le j hj; omega:q*j ≤ P)
    omega
  have hfit_tm:∀ j < M,T*(q*j+a) < 2^(48 - 1):=fun j hj =>by
    have h1:=Nat.mul_le_mul_left T (by have:=hqj_le j hj; omega:q*j+a ≤ P)
    omega
  have hfit_tme:∀ j < M,T*(q*j+a)+E < 2^(48 - 1):=fun j hj =>by
    have h1:=Nat.mul_le_mul_left T (by have:=hqj_le j hj; omega:q*j+a ≤ P)
    omega
  have hfit_th:∀ j < M,T*(q*j+q) < 2^(48 - 1):=fun j hj =>by
    have h1:=Nat.mul_le_mul_left T (hqj_le j hj)
    omega
  change Zq (zm 48 M*2^(48 - 1))
      (((word (2^48) M (fun j =>QQ q M a (j+1))*P) <<< 48) - ((P*T) <<< (48*M)))
      ((prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*E) = true at hc1
  change Zq (zm 48 M*2^(48 - 1))
      ((prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*(T*a))
      ((((word (2^48) M (fun j =>QQ q M a (j+1))*P) <<< 48) - ((P*T) <<< (48*M)))+zm 48 M*E) = true at hc2
  change Zq (zm 48 M*2^(48 - 1))
      (word (2^48) M (fun j =>QQ q M a (j+1))*P)
      (((prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*(T*a))+zm 48 M*E) = true at hc3
  change Zq (zm 48 M*2^(48 - 1))
      ((prefixW 48 M (zm 48 M) - zm 48 M)*(T*q)+zm 48 M*(T*q))
      (word (2^48) M (fun j =>QQ q M a (j+1))*P+zm 48 M*E) = true at hc4
  rw [hpw,hpv,hramp,heVec,Z2] at hc1
  rw [hpw,hpv,htmVec,heVec,Z2] at hc2
  rw [hpw,htmVec,heVec,Z2] at hc3
  rw [hpw,hthVec,heVec,Z2] at hc4
  have hb1:=KZ (by decide) hfit_pv hfit_tle hc1
  have hb2:=KZ (by decide) hfit_tm hfit_pve hc2
  have hb3:=KZ (by decide) hfit_pw hfit_tme hc3
  have hb4:=KZ (by decide) hfit_th hfit_pwe hc4
  have hper:Jx q P a P = T:=by
    have h1:=zgp (M:=M) hq ha hc (P - 1)
    have Qm:P - 1+1 = P:=by omega
    have YW:(P - 1+q - a)/q = M:=by
      have hrem1:q - 1 - a < q:=by omega
      have:P - 1+q - a = q*M+(q - 1 - a):=by dsimp [P]; omega
      rw [this,Nat.mul_add_div (by omega:0 < q),Nat.div_eq_of_lt hrem1,Nat.add_zero]
    rw [Qm,YW,hapM] at h1
    exact h1
  let m:=⌊t⌋₊
  let k:=m/P
  let r:=m % P
  have hm:k*P+r = m:=Nat.div_add_mod' m P
  have hr:r < P:=Nat.mod_lt _ Ej
  have hj:r/q < M:=(Nat.div_lt_iff_lt_mul (by omega:0 < q)).mpr (by dsimp [P] at hr; linarith)
  have b1:=hb1 (r/q) hj
  have b2:=hb2 (r/q) hj
  have b3:=hb3 (r/q) hj
  have b4:=hb4 (r/q) hj
  have hrm:=Nat.div_add_mod r q
  have hrem:=Nat.mod_lt r (by omega:0 < q)
  have hb_r:Jx q P a (r+1) = if r % q < a then QQ q M a (r/q) else QQ q M a (r/q+1):=by
    rw [zgp hq ha hc r]
    split_ifs with hlt
    · congr 1
      have hlt_q:r % q+q - a < q:=by omega
      have heq1:r+q - a = q*(r/q)+(r % q+q - a):=by omega
      rw [heq1,Nat.mul_add_div (by omega:0 < q),Nat.div_eq_of_lt hlt_q,Nat.add_zero]
    · congr 1
      have hlt_q:r % q - a < q:=by omega
      have heq2:r+q - a = q*(r/q+1)+(r % q - a):=by rw [Nat.mul_add,Nat.mul_one]; omega
      rw [heq2,Nat.mul_add_div (by omega:0 < q),Nat.div_eq_of_lt hlt_q,Nat.add_zero]
  have hedges:P*Jx q P a (r+1) ≤ T*r+E ∧ T*(r+1) ≤ P*Jx q P a (r+1)+E:=by
    rw [hb_r]
    split_ifs with hlt
    · exact ⟨b1.trans (by gcongr; omega),(Nat.mul_le_mul_left T (by omega:r+1 ≤ q*(r/q)+a)).trans b2⟩
    · exact ⟨b3.trans (by gcongr; omega),(Nat.mul_le_mul_left T (by omega:r+1 ≤ q*(r/q)+q)).trans b4⟩
  have he:Jx q P a (m+1) = k*T+Jx q P a (r+1):=by
    rw [← hm,Nat.add_assoc,zmI _ _ _ _ _ hd,hper]
  have bb:P*Jx q P a (m+1) ≤ T*m+E ∧ T*(m+1) ≤ P*Jx q P a (m+1)+E:=by
    rw [he,← hm]
    obtain ⟨low,high⟩:=hedges
    constructor <;> nlinarith only [low,high]
  have hp:(0:ℝ) < (P:ℝ):=by exact_mod_cast Ej
  have c1:(P:ℝ)*(Jx q P a (m+1):ℝ) ≤ (T:ℝ)*m+E:=by exact_mod_cast bb.1
  have c2:(T:ℝ)*((m:ℝ)+1) ≤ (P:ℝ)*(Jx q P a (m+1):ℝ)+E:=by exact_mod_cast bb.2
  have tm:(m:ℝ) ≤ t:=Nat.floor_le ht
  have mt:t ≤ (m:ℝ)+1:=(Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP1]
  change |(Jx q P a (m+1):ℝ) - ((T:ℝ)/(P:ℝ))*t| ≤ (E:ℝ)/(P:ℝ)
  rw [abs_le]
  constructor <;> (field_simp [hp.ne']; first
    | nlinarith only [c2,mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)]
    | nlinarith only [c1,mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)])
end FastScan
end

end B6f45

end
