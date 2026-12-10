import Conjectures.Goldbach.KcTargetThm113Powers.TypeICenter
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIBoxes
import Conjectures.Goldbach.VaughanCutoffIdentity

namespace GoldbachPreparation.VaughanClosure
open Finset Filter ArithmeticFunction TypeIWeights TypeIMain TypeIBrun TypeICenter TypeICombined
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def cut (k : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun j => if j ≤ k then f j else 0, by simp⟩
def cutMu (U : ℕ) := cut U (moebius : ArithmeticFunction ℝ)
def cutLam (V : ℕ) := cut V vonMangoldt

def divisorRange (v k : ℕ) := (Icc 1 k).filter (· ∣ v)
def tail (V n : ℕ) := ∑ m ∈ n.divisors.filter (V < ·), vonMangoldt m
def allPairs (U V : ℕ) := Icc 1 U ×ˢ Icc 1 V
def pairWeight (t : ℕ × ℕ) : ℝ := (μ t.1 : ℝ)*vonMangoldt t.2
def pairTerm (v : ℕ) (t : ℕ × ℕ) : ℝ := pairWeight t*hit v (product t)
def basicOne (U v : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, (μ d:ℝ)*(Real.log v-Real.log d)*hit v d
def basicTwo (U V v : ℕ) := ∑ t ∈ allPairs U V, pairTerm v t
def bigTail (U V v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors.filter (U < ·), (μ d:ℝ)*tail V (v/d)

lemma divisors_cut {v : ℕ} (hv : 0<v) (k : ℕ) : v.divisors.filter (· ≤ k) = divisorRange v k := by
  ext d
  simp only [divisorRange,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hv,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,hv.ne'⟩,h.1.2⟩⟩

lemma log_divisor {v d : ℕ} (hv : 0<v) (hd : d ∣ v) :
    Real.log ((v/d:ℕ):ℝ)=Real.log v-Real.log d := by
  have dp := Nat.pos_of_dvd_of_pos hd hv
  rw [Nat.cast_div hd (by exact_mod_cast dp.ne'),Real.log_div (by exact_mod_cast hv.ne') (by exact_mod_cast dp.ne')]

lemma conv_one {v : ℕ} (hv : 0<v) (U : ℕ) : (cutMu U*ArithmeticFunction.log) v = basicOne U v := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => cutMu U x*ArithmeticFunction.log y)]
  unfold basicOne
  have h : ∀ d : ℕ, cutMu U d*ArithmeticFunction.log (v/d) =
      if d ≤ U then (μ d:ℝ)*Real.log ((v/d:ℕ):ℝ) else 0 := by
    intro d; unfold cutMu cut; by_cases hd : d≤U <;> simp [hd,ArithmeticFunction.log_apply]
  simp_rw [h]
  rw [← Finset.sum_filter,divisors_cut hv,divisorRange,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro d hd
  by_cases dv : d∣v
  · rw [ite_eq_left dv,log_divisor hv dv]; simp [hit,dv]
  · simp [hit,dv]

lemma lam_zeta {n : ℕ} (hn : 0<n) (V : ℕ) : (cutLam V * (ArithmeticFunction.zeta:ArithmeticFunction ℝ)) n =
    ∑ m ∈ divisorRange n V, vonMangoldt m := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => cutLam V x*(ArithmeticFunction.zeta:ArithmeticFunction ℝ) y),
    ← divisors_cut hn,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro m hm
  have pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)) (Nat.pos_of_mem_divisors hm)
  simp [cutLam,cut,ArithmeticFunction.zeta_apply,pos.ne']

lemma lam_zeta_tail {n : ℕ} (hn : 0<n) (V : ℕ) :
    ((vonMangoldt-cutLam V)*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) n = tail V n := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
    (vonMangoldt-cutLam V) x*(ArithmeticFunction.zeta:ArithmeticFunction ℝ) y),tail,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro m hm
  have pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)) (Nat.pos_of_mem_divisors hm)
  rw [sub_apply]
  by_cases h : m≤V <;> simp [cutLam,cut,ArithmeticFunction.zeta_apply,pos.ne',h,lt_iff_not_ge]

lemma conv_two {v : ℕ} (hv : 0<v) (U V : ℕ) :
    (cutMu U*cutLam V*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) v = basicTwo U V v := by
  rw [mul_assoc,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
     (fun x y => cutMu U x*(cutLam V*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) y)]
  have e d (hd : d ∈ v.divisors) : cutMu U d * (cutLam V*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) (v/d) =
      if d ≤ U then (μ d:ℝ)*∑ m ∈ divisorRange (v/d) V, vonMangoldt m else 0 := by
    have dp := Nat.div_pos (Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [lam_zeta dp]; by_cases h : d≤U <;> simp [cutMu,cut,h]
  rw [Finset.sum_congr rfl e,← Finset.sum_filter,divisors_cut hv,divisorRange,Finset.sum_filter,basicTwo,allPairs,Finset.sum_product]
  apply Finset.sum_congr rfl; intro d hd
  by_cases dv : d∣v
  · rw [ite_eq_left dv,divisorRange,Finset.mul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have iff : m∣v/d ↔ d*m∣v := by rw [Nat.dvd_div_iff_mul_dvd dv,mul_comm]
    by_cases h : d*m∣v <;> simp [pairTerm,pairWeight,product,hit,iff,h]
  · rw [ite_eq_right dv]
    symm; apply Finset.sum_eq_zero; intro m _
    have nd : ¬d*m∣v := fun h => dv ((dvd_mul_right d m).trans h)
    simp [pairTerm,product,hit,nd]

lemma conv_tail {v : ℕ} (hv : 0<v) (U V : ℕ) :
    (((moebius:ArithmeticFunction ℝ)-cutMu U)*((vonMangoldt-cutLam V)*ArithmeticFunction.zeta)) v =
      bigTail U V v := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
    ((moebius:ArithmeticFunction ℝ)-cutMu U) x*((vonMangoldt-cutLam V)*ArithmeticFunction.zeta) y),
    bigTail,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro d hd
  have divpos := Nat.div_pos (Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [lam_zeta_tail divpos]
  rw [sub_apply]
  by_cases e : d≤U <;> simp [cutMu,cut,e,lt_iff_not_ge]

theorem pointwise {v U V : ℕ} (hv : V<v) :
    vonMangoldt v = basicOne U v - basicTwo U V v + bigTail U V v := by
  have h := DFunLike.congr_fun (Conjectures.Goldbach.VaughanCutoffIdentity U V) v
  change vonMangoldt v = (cutLam V + cutMu U*ArithmeticFunction.log -
    cutMu U*cutLam V*ArithmeticFunction.zeta + ((moebius:ArithmeticFunction ℝ)-cutMu U)*
    ((vonMangoldt-cutLam V)*ArithmeticFunction.zeta)) v at h
  simp only [add_apply,sub_apply,conv_one (Nat.zero_lt_of_lt hv),conv_two (Nat.zero_lt_of_lt hv),
    conv_tail (Nat.zero_lt_of_lt hv)] at h
  simpa [cutLam,cut,Nat.not_le.mpr hv] using h

lemma F_support {N v : ℕ} {fam : Finset ℕ} (hn : primeCenterF N fam v ≠ 0) :
    (N ≤ 4*v ∧ 4*v ≤ 3*N) ∧ ∃ a ∈ fam, a ∣ N-v ∧ ((N-v)/a).Prime := by
  by_cases hc : N ≤ 4*v ∧ 4*v ≤ 3*N
  · refine ⟨hc,?_⟩
    unfold primeCenterF at hn
    rw [ite_eq_left hc] at hn
    obtain ⟨a,ha,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_contra! bad
    exact h (ite_eq_right (fun he => bad a ha he.1 he.2))
  · exact (hn (by simp [primeCenterF,hc])).elim

theorem F_coprime (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ) ≤ (Real.log N)^D) →
    ∀ v : ℕ, primeCenterF N fam v ≠ 0 → v.Coprime N := by
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_q (1/2) D (by norm_num),gr.eventually
    (TypeIDegenerate.eventually_log_power_le_cutoff 1 (1/2) (by norm_num) (by norm_num)),
    eventually_ge_atTop (1:ℕ)] with N hq hlog hN
  intro fam hrad hf v hF
  obtain ⟨⟨vl,vu⟩,a,ham,had,qp⟩ := F_support hF
  obtain ⟨apos,ac,asize⟩ := hf a ham
  let q := (N-v)/a
  have eq : a*q=N-v := Nat.mul_div_cancel' had
  have vn : v≤N := by omega
  have ql : N ≤ 4*(a*q) := by omega
  have bound := hq a q asize ql
  have lb : Real.log (N:ℝ) ≤ (⌊Real.exp ((Real.log (N:ℝ))^(1/2:ℝ))⌋₊:ℝ) := by simpa using hlog
  have qn : ¬ q ∣ N := by
    intro qd
    have mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qd,by omega⟩
    have rd : q ∣ N.primeFactors.prod id := Finset.dvd_prod_of_mem id mem
    have rp : 0 < N.primeFactors.prod id := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have low : (q:ℝ) ≤ (N.primeFactors.prod id:ℕ) := by exact_mod_cast Nat.le_of_dvd rp rd
    exact (not_lt_of_ge (low.trans (hrad.trans lb))) (by exact_mod_cast bound)
  apply Nat.coprime_of_dvd
  intro p pp pd pn
  have d : p∣a*q := eq ▸ Nat.dvd_sub pn pd
  rcases pp.dvd_mul.mp d with pa|pq
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pa,pn⟩) ac
  · have eqp : p=q := (Nat.prime_dvd_prime_iff_eq pp qp).mp pq
    exact qn (eqp ▸ pn)

def degSet (Z U V v : ℕ) := (TypeIDegenerate.pairs Z v).filter (fun t => t.1 ≤ U ∧ t.2 ≤ V)
def degSum (Z U V v : ℕ) : ℝ := ∑ t ∈ degSet Z U V v, pairWeight t

lemma domain_of_divisor {v N Z h U : ℕ} (hv : 0<v) (hc : v.Coprime N) (hr : Rough Z v)
    (hd : h ∣ v) (hU : h ≤ U) : h ∈ domain N Z U := by
  have pos := Nat.pos_of_dvd_of_pos hd hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,hU⟩,hc.of_dvd_left hd,pos,?_⟩
  intro p hp
  exact lt_of_not_ge (fun small => hr p (Nat.prime_of_mem_primeFactors hp) small
      ((Nat.dvd_of_mem_primeFactors hp).trans hd))

theorem remove_masks {v N Z : ℕ} (hv : 0<v) (hc : v.Coprime N) (hr : Rough Z v)
    (U V : ℕ) : basicOne U v - basicTwo U V v = rowValue N Z U V v - degSum Z U V v := by
  have fst (h) (hd : h ∈ Icc 1 U) (hn : h ∉ domain N Z U) :
      (μ h:ℝ)*(Real.log v-Real.log h)*hit v h=0 := by
    have nd : ¬h∣v := fun dvd => hn (domain_of_divisor hv hc hr dvd (Finset.mem_Icc.mp hd).2)
    simp [hit,nd]
  have stepOne := Finset.sum_subset (Finset.filter_subset (s:=Icc 1 U) _) fst
  let T := (allPairs U V).filter (fun t => t.1.Coprime t.2)
  let bad := (allPairs U V).filter (fun t => ¬ t.1.Coprime t.2)
  have ss : pairSet N Z U V ⊆ T := by
    intro t ht; obtain ⟨d,m,com⟩ := pair_facts ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp d).1,(Finset.mem_filter.mp m).1⟩,com⟩
  have adj : (∑ t ∈ pairSet N Z U V, pairTerm v t) = ∑ t ∈ T, pairTerm v t := by
    apply Finset.sum_subset ss
    intro t ht hn
    obtain ⟨hh,com⟩ := Finset.mem_filter.mp ht
    obtain ⟨d,m⟩ := Finset.mem_product.mp hh
    have nd : ¬product t ∣ v := by
      intro dv
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨domain_of_divisor hv hc hr ((dvd_mul_right ..).trans dv) (Finset.mem_Icc.mp d).2,
          domain_of_divisor hv hc hr ((dvd_mul_left ..).trans dv) (Finset.mem_Icc.mp m).2⟩,com⟩)
    simp [pairTerm,hit,nd]
  have deq : bad.filter (fun t => product t ∣ v) = degSet Z U V v := by
    ext t
    simp only [bad,allPairs,TypeIDegenerate.pairs,degSet,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨d,m⟩,hn⟩,dvd⟩
      have dv := (dvd_mul_right t.1 t.2).trans dvd
      have mv := (dvd_mul_left t.2 t.1).trans dvd
      exact ⟨⟨⟨⟨dv,hv.ne'⟩,mv,hv.ne'⟩,dvd,(Finset.mem_filter.mp (domain_of_divisor hv hc hr dv d.2)).2.2.2,hn⟩,d.2,m.2⟩
    · rintro ⟨⟨⟨⟨dv,_⟩,mv,_⟩,dvd,_,hn⟩,d,m⟩
      exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos dv hv,d⟩,Nat.pos_of_dvd_of_pos mv hv,m⟩,hn⟩,dvd⟩
  have badEq : (∑ t ∈ bad, pairTerm v t) = degSum Z U V v := by
    rw [degSum,← deq,Finset.sum_filter (s:=bad) (p:=fun t => product t ∣ v)]
    apply Finset.sum_congr rfl; intro t ht
    by_cases hd : product t∣v <;> simp [pairTerm,hit,hd]
  have split := Finset.sum_filter_add_sum_filter_not (s:=allPairs U V) (p:=fun t => t.1.Coprime t.2) (f:=pairTerm v)
  change (∑ t ∈ T, pairTerm v t)+(∑ t ∈ bad, pairTerm v t) = basicTwo U V v at split
  rw [← adj,badEq] at split
  unfold rowValue
  rw [← split]
  change (∑ d ∈ Icc 1 U, _)-(_+_) = (∑ d ∈ domain N Z U, _)-_-_
  rw [← stepOne]; unfold domain pairTerm pairWeight; ring

lemma tail_zero {V n : ℕ} (hle : n≤V) : tail V n=0 := by
  apply Finset.sum_eq_zero; intro m hm
  obtain ⟨hd,hv⟩ := Finset.mem_filter.mp hm
  exact (not_lt_of_ge ((Nat.divisor_le hd).trans hle) hv).elim

def tailTerm (N Z _U V : ℕ) (fam : Finset ℕ) (d r : ℕ) : ℝ :=
  (μ d:ℝ)*tail V r*roughInd Z (d*r)*primeCenterF N fam (d*r)

lemma tail_box {N v : ℕ} (hvn : v≤N) (hvp : 0<v) (U V : ℕ) :
    bigTail U V v = ∑ t ∈ ((Ioc U N) ×ˢ (Ioc V N)),
      if t.1*t.2=v then (μ t.1:ℝ)*tail V t.2 else 0 := by
  let f (d r : ℕ) : ℝ := if U<d then (μ d:ℝ)*tail V r else 0
  have h : bigTail U V v = ∑ t ∈ v.divisorsAntidiagonal, f t.1 t.2 := by
    rw [Nat.sum_divisorsAntidiagonal f,bigTail,Finset.sum_filter]
  rw [h,Nat.divisorsAntidiagonal_eq_prod_filter_of_le hvp.ne' hvn,Finset.sum_filter]
  let all := Ioc 0 N ×ˢ Ioc 0 N
  let box := Ioc U N ×ˢ Ioc V N
  have sub : box ⊆ all := by
    intro t ht
    obtain ⟨a,b⟩ := Finset.mem_product.mp ht
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le U).trans_lt (Finset.mem_Ioc.mp a).1,(Finset.mem_Ioc.mp a).2⟩,
      Finset.mem_Ioc.mpr ⟨(Nat.zero_le V).trans_lt (Finset.mem_Ioc.mp b).1,(Finset.mem_Ioc.mp b).2⟩⟩
  let F (t : ℕ × ℕ) := if t.1*t.2=v then f t.1 t.2 else 0
  change ∑ t ∈ all, F t = _
  rw [← Finset.sum_subset sub (f:=F) (by
    intro t ht hnot
    obtain ⟨a,b⟩ := Finset.mem_product.mp ht
    by_cases d : U<t.1
    · have r : t.2 ≤ V := by
        by_contra! rr
        exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨d,(Finset.mem_Ioc.mp a).2⟩,
          Finset.mem_Ioc.mpr ⟨rr,(Finset.mem_Ioc.mp b).2⟩⟩)
      simp [F,f,tail_zero r]
    · simp [F,f,d])]
  apply Finset.sum_congr rfl; intro t ht
  simp only [F,f,(Finset.mem_Ioc.mp (Finset.mem_product.mp ht).1).1,ite_true]

lemma rough_mul (Z d r : ℕ) : roughInd Z (d*r)=roughInd Z d*roughInd Z r := by
  have eq : Rough Z (d*r) ↔ Rough Z d ∧ Rough Z r := by
    constructor
    · intro h; exact ⟨fun p hp hz hd => h p hp hz (dvd_mul_of_dvd_left hd r),
        fun p hp hz hr => h p hp hz (dvd_mul_of_dvd_right hr d)⟩
    · rintro ⟨d,r⟩ p hp hz hd; exact (hp.dvd_mul.mp hd).elim (d p hp hz) (r p hp hz)
  by_cases hd : Rough Z d <;> by_cases hr : Rough Z r <;> simp [roughInd,eq,hd,hr]

theorem tail_as_bilinear (N Z U V : ℕ) (fam : Finset ℕ) :
    (∑ v ∈ Icc 1 N, primeCenterF N fam v * (roughInd Z v * bigTail U V v)) =
    ∑ d ∈ Ioc U N, ∑ r ∈ Ioc V N, tailTerm N Z U V fam d r := by
  let box := (Ioc U N) ×ˢ (Ioc V N)
  let g (t : ℕ × ℕ) := (μ t.1:ℝ)*tail V t.2
  let w v := primeCenterF N fam v*roughInd Z v
  have row v (hv : v ∈ Icc 1 N) : primeCenterF N fam v*(roughInd Z v*bigTail U V v) =
      ∑ t ∈ box, if t.1*t.2=v then w v*g t else 0 := by
    rw [← mul_assoc,tail_box (Finset.mem_Icc.mp hv).2 (Finset.mem_Icc.mp hv).1,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t ht; by_cases e : t.1*t.2=v <;> simp [g,w,e]
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  trans ∑ t ∈ box, tailTerm N Z U V fam t.1 t.2
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_ite_eq (Icc 1 N) (t.1*t.2) (fun v => w v*g t)]
    by_cases hv : t.1*t.2 ∈ Icc 1 N
    · rw [ite_eq_left hv]; unfold w g tailTerm; ring
    · have dp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).1).1
      have rp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).2).1
      have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt dp) ((Nat.zero_le _).trans_lt rp)
      have nz : primeCenterF N fam (t.1*t.2)=0 := by
        by_contra hn
        have c := (F_support hn).1.2
        exact hv (Finset.mem_Icc.mpr ⟨pos,by omega⟩)
      simp [hv,tailTerm,nz]
  · rw [Finset.sum_product]

lemma tail_support {N Z U V d r : ℕ} {fam : Finset ℕ}
    (hn : ¬(N≤4*(d*r) ∧ 4*(d*r)≤3*N)) : tailTerm N Z U V fam d r = 0 := by
  simp [tailTerm,primeCenterF,hn]

lemma signed_decomposition (N Z U V : ℕ) (fam : Finset ℕ)
    (hs : ∀ v, primeCenterF N fam v ≠ 0 → v.Coprime N ∧ V<v) :
    (∑ v ∈ Icc 1 N, vonMangoldt v*roughInd Z v*primeCenterF N fam v) =
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*rowValue N Z U V v)) -
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*degSum Z U V v)) +
    (∑ d ∈ Ioc U N, ∑ r ∈ Ioc V N, tailTerm N Z U V fam d r) := by
  rw [← tail_as_bilinear,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv
  by_cases fz : primeCenterF N fam v=0
  · simp [fz]
  by_cases rough : Rough Z v
  · rw [pointwise (hs v fz).2,remove_masks (Finset.mem_Icc.mp hv).1 (hs v fz).1 rough]
    ring
  · simp [roughInd,rough]

def singleF (N a v : ℕ) : ℝ :=
  if (N≤4*v ∧ 4*v≤3*N) ∧ a∣N-v ∧ ((N-v)/a).Prime then Real.log (((N-v)/a:ℕ):ℝ) else 0
lemma F_eq_sum (N : ℕ) (fam : Finset ℕ) (v : ℕ) : primeCenterF N fam v=∑ a ∈ fam, singleF N a v := by
  by_cases h : N≤4*v ∧ 4*v≤3*N <;> simp [primeCenterF,singleF,h]
lemma F_bound {N : ℕ} (hN : 0<N) (a v : ℕ) :
    0 ≤ singleF N a v ∧ singleF N a v ≤ Real.log N := by
  unfold singleF; split
  · rename_i h; have hp := h.2.2
    exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_le),Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast (Nat.div_le_self ..).trans (Nat.sub_le N v))⟩
  · exact ⟨le_rfl,Real.log_nonneg (by exact_mod_cast hN)⟩
lemma rough_bounds (Z v : ℕ) : 0≤roughInd Z v ∧ roughInd Z v≤1 := by
  unfold roughInd; split <;> norm_num

theorem discarded_rows (ζ A D : ℝ) (hζ : 0<ζ) (hζ1 : ζ≤1) (hA : 0≤A) (hD : 0≤D) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ (fam : Finset ℕ) (U V : ℕ), (∀ a ∈ fam, 0<a ∧ (a:ℝ)≤L^D) →
      |∑ v ∈ Icc 1 N, primeCenterF N fam v * (roughInd Z v*degSum Z U V v)| ≤
       (N:ℝ)*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) := by
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [TypeIDegenerate.normalized_degenerate (A+1) D ζ (by linarith) hD hζ hζ1,
    gr.eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ)] with N four hl hN
  dsimp only
  intro fam U V ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  change 0<L at hl
  let mask (a v : ℕ) (t : ℕ × ℕ) : ℝ := if t.1≤U ∧ t.2≤V then
    (singleF N a v/L)*roughInd Z v else 0
  let M a := TypeIDegenerate.mass N Z (mask a)
  let Vmass := ∑ a ∈ fam, 1/(a:ℝ)
  have bd a v t : |mask a v t| ≤ 1 := by
    dsimp [mask]; split
    · have bs := F_bound hN a v
      have rs := rough_bounds Z v
      rw [abs_of_nonneg (mul_nonneg (div_nonneg bs.1 hl.le) rs.1)]
      simpa using mul_le_mul ((div_le_one hl).mpr bs.2) rs.2 rs.1 zero_le_one
    · norm_num
  have bound := four fam mask ha (fun a _ v _ t _ => bd a v t)
  have id : (∑ v ∈ Icc 1 N, primeCenterF N fam v * (roughInd Z v*degSum Z U V v)) =
      L*∑ a ∈ fam, M a := by
    simp_rw [F_eq_sum,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold M TypeIDegenerate.mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degSum,degSet,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : t.1≤U ∧ t.2≤V
    · simp only [e.1,e.2,and_self,ite_true,mask,pairWeight]
      field_simp [hl.ne']
    · simp [mask,e]
  rw [id,abs_mul,abs_of_pos hl]
  by_cases hempty : fam=∅
  · simp [hempty]
  have vp : 0<Vmass := Finset.sum_pos (fun a hm => by have ap := (ha a hm).1; positivity)
    (Finset.nonempty_iff_ne_empty.mpr hempty)
  have bb := (div_le_iff₀ vp).mp bound
  have eq : L*L^(-(A+1))=L^(-A) := by rw [mul_comm,← Real.rpow_add_one hl.ne']; congr 1; ring
  change L*|∑ a ∈ fam, M a| ≤ (N:ℝ)*L^(-A)*Vmass
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans bb) hl.le).trans_eq
  rw [← eq]; ring

open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough

def finiteMang (N : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, ∑ v ∈ (Icc 1 N).filter (fun v : ℕ =>
      (N:ℝ)/4 ≤ v ∧ (v:ℝ) ≤ 3*N/4 ∧ a ∣ N-v), vonMangoldt v*vonMangoldt ((N-v)/a)
def finiteMain (N : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, S0 (N*a)*(Chebyshev.theta (3*((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)))
def massWeight (N : ℕ) (fam : Finset ℕ) : ℝ := ∑ a ∈ fam, S0 (N*a)/(a:ℝ)

theorem dominate_mang (N : ℕ) (fam : Finset ℕ) (Z : ℕ) :
    (∑ v ∈ Icc 1 N, vonMangoldt v*roughInd Z v*primeCenterF N fam v) ≤ finiteMang N fam := by
  unfold finiteMang
  simp_rw [F_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro a _
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum; intro v hv
  by_cases e : (N≤4*v ∧ 4*v≤3*N) ∧ a∣N-v ∧ ((N-v)/a).Prime
  · have a1 : (N:ℝ) ≤ 4*(v:ℝ) := by exact_mod_cast e.1.1
    have a2 : 4*(v:ℝ) ≤ 3*N := by exact_mod_cast e.1.2
    have cond : (N:ℝ)/4 ≤ v ∧ (v:ℝ) ≤ 3*N/4 ∧ a∣N-v := ⟨by linarith,by linarith,e.2.1⟩
    rw [singleF,ite_eq_left e,ite_eq_left cond,vonMangoldt_apply_prime e.2.2]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right vonMangoldt_nonneg (rough_bounds Z v).2)
      (Real.log_nonneg (by exact_mod_cast e.2.2.one_le))
  · rw [singleF,ite_eq_right e,mul_zero]
    split <;> first | exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg | exact le_rfl

lemma theta_sample {N a : ℕ} (ha : 0<a) (hN : 0<N) :
    Chebyshev.theta (3*((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)) ≤
      ∑ q ∈ sample (N/a) (loCenter N a) (hiCenter N a), Real.log q := by
  let x := (N:ℝ)/(4*a)
  let P (t : ℝ) := (Icc 0 ⌊t⌋₊).filter Nat.Prime
  have xp : 0<x := by dsimp [x]; positivity
  have ap : 0 < 4*(a:ℝ) := by positivity
  have sub : P x ⊆ P (3*x) := by
    intro p hp; obtain ⟨h,pr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp h).2.trans
       (Nat.floor_mono (by linarith))⟩,pr⟩
  have inc : P (3*x) \ P x ⊆ sample (N/a) (loCenter N a) (hiCenter N a) := by
    intro q hq
    obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hm,pr⟩ := Finset.mem_filter.mp hq
    have ql : x < (q:ℝ) := by
      by_contra! f
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor f⟩,pr⟩)
    have qr := (Nat.le_floor_iff (by positivity : 0≤3*x)).mp (Finset.mem_Icc.mp hm).2
    have h₁ := (div_lt_iff₀ ap).mp ql
    have h₂ : (q:ℝ)*(4*a) ≤ 3*N := by
      apply (le_div_iff₀ ap).mp
      calc _ ≤ 3*x := qr
           _ = _ := by dsimp [x]; ring
    apply (central_sample ha hN).mpr
    exact ⟨pr,by exact_mod_cast (show (N:ℝ) ≤ 4*(a*q) by linarith),
       by exact_mod_cast (show 4*((a:ℝ)*q) ≤ 3*N by linarith)⟩
  rw [Chebyshev.theta_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc]
  change (∑ q ∈ P (3*x), Real.log q)-(∑ q ∈ P x, Real.log q) ≤ _
  rw [← Finset.sum_sdiff_eq_sub sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg inc (fun q hq _ => Real.log_nonneg
    (by exact_mod_cast ((central_sample ha hN).mp hq).1.one_le))

lemma singular_lb (M : ℕ) : 2*C2 ≤ S0 M := by
  unfold S0
  apply le_mul_of_one_le_right (by positivity [C2_pos])
  have ones : (∏ _p ∈ M.primeFactors.filter (2 < ·), (1:ℝ)) = 1 := by simp
  apply ones.symm.le.trans
  apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
  intro p hp
  have p2 : (2:ℝ)<p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma main_le_sample {N : ℕ} (hN : 0<N) (fam : Finset ℕ) (ha : ∀ a ∈ fam, 0<a) :
    finiteMain N fam ≤ ∑ a ∈ fam, S0 (N*a) * ∑ q ∈ sample (N/a) (loCenter N a) (hiCenter N a), Real.log q :=
  Finset.sum_le_sum (fun a hm => mul_le_mul_of_nonneg_left (theta_sample (ha a hm) hN)
    ((by positivity [C2_pos] : 0≤2*C2).trans (singular_lb _)))

def remaining (N Z : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N, tailTerm N Z (Ucut N) (Vcut N) fam d r

theorem comparison (ζ A D : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hA : 0<A) (hD : 0≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → ((N.primeFactors.prod id:ℕ):ℝ) ≤ L →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ C*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) - remaining N Z fam := by
  obtain ⟨C,hC,rows⟩ := prime_F_typeI ζ A D hζ hζ1 hA hD
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).comp tendsto_natCast_atTop_atTop
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [rows,discarded_rows ζ A D hζ hζ1.le hA.le hD,F_coprime D,
    gr.eventually_gt_atTop 4,eventually_ge_atTop (1:ℕ)] with N hrow hdeg hcop h4 hN
  dsimp only
  intro fam he hr ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have scale : (N:ℝ)^(3/5:ℝ)*(N:ℝ)^(2/5:ℝ)=N := by rw [← Real.rpow_add np]; norm_num
  change (4:ℝ)<(N:ℝ)^(3/5:ℝ) at h4
  have cut : 4*Vcut N<N := by
    have lim := (mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos np (2/5:ℝ))).trans_eq scale
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) :
        (Vcut N:ℝ) ≤ (N:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ)≤4)).trans_lt lim
  have id := signed_decomposition N Z (Ucut N) (Vcut N) fam (fun v hv =>
    ⟨hcop fam hr ha v hv, by have := (F_support hv).1.1; omega⟩)
  have row := (abs_le.mp (hrow fam he ha)).1
  have deg := (abs_le.mp (hdeg fam (Ucut N) (Vcut N) (fun a hm => ⟨(ha a hm).1,(ha a hm).2.2⟩))).2
  have sampleB := main_le_sample hN fam (fun a hm => (ha a hm).1)
  have upper := dominate_mang N fam Z
  unfold remaining
  change _ ≤ (C+1)*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ))-_
  dsimp only [L,Z] at *
  linarith only [id,row,deg,sampleB,upper]

lemma reciprocal_mass (N : ℕ) (fam : Finset ℕ) :
    (2*C2)*(∑ a ∈ fam, 1/(a:ℝ)) ≤ massWeight N fam := by
  unfold massWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (singular_lb _) (Nat.cast_nonneg a)

theorem comparison_margin (ζ D ε : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hD : 0≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → ((N.primeFactors.prod id:ℕ):ℝ) ≤ L →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ ε*N*massWeight N fam - remaining N Z fam := by
  obtain ⟨C,hC,h⟩ := comparison ζ 1 D hζ hζ1 zero_lt_one hD
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cp : 0 < ε*(2*C2) := by positivity [C2_pos]
  filter_upwards [h,gr.eventually_ge_atTop (C/(ε*(2*C2))),gr.eventually_gt_atTop 0] with N hh hc hl
  dsimp only
  intro fam he hr ha
  let L := Real.log (N:ℝ)
  let V := ∑ a ∈ fam, 1/(a:ℝ)
  have vp : 0≤V := Finset.sum_nonneg (fun _ _ => by positivity)
  change 0<L at hl
  have coef : C/L ≤ ε*(2*C2) := (div_le_iff₀ hl).mpr
    ((div_le_iff₀ cp).mp hc |>.trans_eq (mul_comm ..))
  have e := hh fam he hr ha
  apply e.trans
  apply sub_le_sub_right
  change C*N*L^(-(1:ℝ))*V ≤ ε*N*massWeight N fam
  rw [Real.rpow_neg_one]
  calc _ = N*(C/L)*V := by ring
       _ ≤ N*(ε*(2*C2))*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef (Nat.cast_nonneg _)) vp
       _ = (ε*N)*((2*C2)*V) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_mass ..) (by positivity)

/-- Final input to the main-file comparison: any uniform absolute estimate
for the explicit bilinear remainder at 1/16 of N times the marked mass. -/
theorem comparison_of_remainder (fam : ℕ → Finset ℕ)
    (hfam : ∀ᶠ N : ℕ in atTop, ∀ a ∈ fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log (N:ℝ))^(6300000000:ℝ))
    (hrs : ∀ᶠ N : ℕ in atTop, Even N → ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
      |remaining N ⌊Real.exp ((Real.log (N:ℝ))^(99/100:ℝ))⌋₊ (fam N)| ≤ (N:ℝ)/16*massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N → ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  apply eventually_atTop.mp
  filter_upwards [hfam,hrs,comparison_margin (99/100:ℝ) 6300000000 (1/16) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] with N ha hR h
  intro he hr
  have p := h (fam N) he hr ha
  have q := (abs_le.mp (hR he hr)).1
  linarith only [p,q]

/-- A complex norm bound for the double sum which contains exactly the
residual term above. This interface applies to already-summed box estimates. -/
lemma remaining_of_boxes {N Z : ℕ} (hN : 0<N) (fam : Finset ℕ) {E : ℝ} (hE : 0≤E)
    (hbox : ∀ b ∈ TypeIIBoxes.boxes N,
     ‖∑ d ∈ TypeIIBoxes.side (Ucut N) N b.1, ∑ r ∈ TypeIIBoxes.side (Vcut N) N b.2,
       (tailTerm N Z (Ucut N) (Vcut N) fam d r:ℂ)‖ ≤ E) :
    |remaining N Z fam| ≤ 256*(Real.log N/Real.log 2+1)*E := by
  have e := TypeIIBoxes.sum_norm_le hN (fun d r => (tailTerm N Z (Ucut N) (Vcut N) fam d r:ℂ))
    (fun _ _ _ _ hn => by rw [tail_support hn]; norm_num) hE hbox
  simpa only [remaining,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using e

end
end GoldbachPreparation.VaughanClosure
