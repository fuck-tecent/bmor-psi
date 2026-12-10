import Conjectures.Goldbach.KcTargetThm13Polylog.Bilinear

namespace GoldbachPolylog

lemma coprime_below_cofactor {N v a q t : ℕ} (ha : a.Coprime N) (hq : q.Prime)
    (hs : a*q = N-v) (ht : t ∣ v) (ht0 : 0<t) (htq : t<q) : t.Coprime N := by
  apply Nat.coprime_of_dvd
  intro p hp hpt hpn
  have hd : p ∣ a*q := hs ▸ Nat.dvd_sub hpn (hpt.trans ht)
  rcases hp.dvd_mul.mp hd with hpa | hpq
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpn⟩) ha
  · have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst p
    exact (not_le_of_gt htq) (Nat.le_of_dvd ht0 hpt)

lemma pair_below_cofactor {N a d r q : ℕ} (hsize : N ≤ 4*(a*q)) (hcenter : d*r ≤ N)
    (hd : 4*a < d) (hr : 4*a < r) : d<q ∧ r<q := by
  have dpos : 0<d := lt_of_le_of_lt (Nat.zero_le _) hd
  have rpos : 0<r := lt_of_le_of_lt (Nat.zero_le _) hr
  have get {x y : ℕ} (hx : 0 < x) (hy : 4*a < y) (hxy : x*y ≤ N) : x < q := by
    by_contra! h
    have h1 : 4*a*q ≤ 4*a*x := Nat.mul_le_mul_left _ h
    have h2 : x*(4*a) < x*y := Nat.mul_lt_mul_of_pos_left hy hx
    have h3 : N ≤ 4*a*q := by simpa only [Nat.mul_assoc] using hsize
    rw [Nat.mul_comm x (4*a)] at h2
    omega
  exact ⟨get dpos hr hcenter, get rpos hd (by simpa only [Nat.mul_comm r d] using hcenter)⟩

lemma mark_cofactor_bigger_than {N a q V : ℕ} (hs : N ≤ 4*(a*q)) (hV : 4*a*V<N) : V<q := by
  by_contra! h
  have h' := Nat.mul_le_mul_left (4*a) h
  rw [Nat.mul_assoc] at h'
  omega

end GoldbachPolylog

open Filter in
theorem GoldbachPolylog.cutoff_sizes (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, let U := ⌊(N:ℝ)^(3/50:ℝ)⌋₊; let V := ⌊(N:ℝ)^(2/5:ℝ)⌋₊
      U ≤ V ∧ U*V < N ∧ ∀ a : ℕ, (a:ℝ) ≤ (Real.log (N:ℝ))^D → 4*a ≤ U := by
  have small := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ)<3/50)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,eventually_ge_atTop (2:ℕ)] with N hn hN
  have one : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have pos : (0:ℝ)<N := one_pos.trans one
  have lp := Real.log_pos one
  dsimp only
  refine ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one.le (by norm_num)), ?_, ?_⟩
  · have h₁ := Nat.floor_le (Real.rpow_pos_of_pos pos (3/50:ℝ)).le
    have h₂ := Nat.floor_le (Real.rpow_pos_of_pos pos (2/5:ℝ)).le
    have mul := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    rw [← Real.rpow_add pos] at mul
    have lt : (N:ℝ)^(3/50+2/5:ℝ)<N := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one (by norm_num : (3/50+2/5:ℝ)<1)
    exact_mod_cast mul.trans_lt lt
  · intro a ha
    apply Nat.le_floor
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos lp _),abs_of_pos (Real.rpow_pos_of_pos pos _)] at hn
    push_cast
    linarith


namespace GoldbachPolylog
open Finset Filter GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure

theorem F_small_masks (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ) ≤ (Real.log N)^D) →
    ∀ v : ℕ, primeCenterF N fam v ≠ 0 →
      (∀ t : ℕ, t∣v → t≤Vcut N → 0<t → t.Coprime N) ∧
      (∀ d r : ℕ, d*r=v → Ucut N<d → Vcut N<r → d.Coprime N ∧ r.Coprime N) := by
  filter_upwards [cutoff_sizes D] with N hsize
  intro fam hf v hF
  obtain ⟨⟨vl,vu⟩,a,ham,had,qp⟩ := F_support hF
  obtain ⟨apos,ac,asize⟩ := hf a ham
  let q := (N-v)/a
  have eq : a*q=N-v := Nat.mul_div_cancel' had
  have vn : v≤N := by omega
  have lower : N ≤ 4*(a*q) := by omega
  obtain ⟨huv,huvt,haft⟩ := hsize
  have UV : Ucut N ≤ Vcut N := huv
  have UVbound : Ucut N * Vcut N < N := huvt
  have aU : 4*a ≤ Ucut N := haft a asize
  have Vq : Vcut N < q := mark_cofactor_bigger_than lower ((Nat.mul_le_mul_right _ aU).trans_lt UVbound)
  refine ⟨fun t ht ts hpos => coprime_below_cofactor ac qp eq ht hpos (ts.trans_lt Vq), ?_⟩
  intro d r hprod hd hr
  have dr := pair_below_cofactor lower (hprod.trans_le vn) (aU.trans_lt hd) ((aU.trans UV).trans_lt hr)
  have dp : 0<d := (Nat.zero_le _).trans_lt hd
  have rp : 0<r := (Nat.zero_le _).trans_lt hr
  exact ⟨coprime_below_cofactor ac qp eq (hprod ▸ dvd_mul_right d r) dp dr.1,
    coprime_below_cofactor ac qp eq (hprod ▸ dvd_mul_left r d) rp dr.2⟩

end GoldbachPolylog

/- Adapted from the Apache-2.0 Goldbach Proofs VaughanClosure and SmallRadical
arguments by adnxuic and uctpexx-hs. Here only the divisors in each sum
are required to be coprime to the target. -/
namespace GoldbachPolylog
open Finset Filter ArithmeticFunction GoldbachPreparation
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

lemma domain_of_small_divisor {v N Z h U : ℕ} (hv : 0<v) (hc : h.Coprime N) (hr : Rough Z v)
    (hd : h ∣ v) (hU : h ≤ U) : h ∈ domain N Z U := by
  have pos := Nat.pos_of_dvd_of_pos hd hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,hU⟩,hc,pos,?_⟩
  intro p hp
  exact lt_of_not_ge (fun small => hr p (Nat.prime_of_mem_primeFactors hp) small
      ((Nat.dvd_of_mem_primeFactors hp).trans hd))

theorem remove_small_masks {v N Z : ℕ} (hv : 0<v) (hr : Rough Z v)
    (U V : ℕ) (hUV : U≤V) (hc : ∀ t : ℕ, t∣v → t≤V → 0<t → t.Coprime N) : basicOne U v - basicTwo U V v = rowValue N Z U V v - degSum Z U V v := by
  have member {t B : ℕ} (hB : B≤V) (ht : t∣v) (hsmall : t≤B) :=
    domain_of_small_divisor (N:=N) hv (hc t ht (hsmall.trans hB) (Nat.pos_of_dvd_of_pos ht hv)) hr ht hsmall
  have fst (h) (hd : h ∈ Icc 1 U) (hn : h ∉ domain N Z U) :
      (μ h:ℝ)*(Real.log v-Real.log h)*hit v h=0 := by
    have nd : ¬h∣v := fun dvd => hn (member hUV dvd (Finset.mem_Icc.mp hd).2)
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
        ⟨member hUV ((dvd_mul_right ..).trans dv) (Finset.mem_Icc.mp d).2,
          member le_rfl ((dvd_mul_left ..).trans dv) (Finset.mem_Icc.mp m).2⟩,com⟩)
    simp [pairTerm,hit,nd]
  have deq : bad.filter (fun t => product t ∣ v) = degSet Z U V v := by
    ext t
    simp only [bad,allPairs,TypeIDegenerate.pairs,degSet,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨d,m⟩,hn⟩,dvd⟩
      have dv := (dvd_mul_right t.1 t.2).trans dvd
      have mv := (dvd_mul_left t.2 t.1).trans dvd
      exact ⟨⟨⟨⟨dv,hv.ne'⟩,mv,hv.ne'⟩,dvd,(Finset.mem_filter.mp (member hUV dv d.2)).2.2.2,hn⟩,d.2,m.2⟩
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

lemma signed_small_decomposition (N Z U V : ℕ) (fam : Finset ℕ) (hUV : U≤V)
    (hs : ∀ v, primeCenterF N fam v ≠ 0 →
      (∀ t : ℕ, t∣v → t≤V → 0<t → t.Coprime N) ∧ V<v) :
    (∑ v ∈ Icc 1 N, vonMangoldt v*roughInd Z v*primeCenterF N fam v) =
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*rowValue N Z U V v)) -
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*degSum Z U V v)) +
    (∑ d ∈ Ioc U N, ∑ r ∈ Ioc V N, tailTerm N Z U V fam d r) := by
  rw [← tail_as_bilinear,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv
  by_cases fz : primeCenterF N fam v=0
  · simp [fz]
  by_cases rough : Rough Z v
  · rw [pointwise (hs v fz).2,remove_small_masks (Finset.mem_Icc.mp hv).1 rough U V hUV (hs v fz).1]
    ring
  · simp [roughInd,rough]

theorem comparison (ζ A D : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hA : 0<A) (hD : 0≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ C*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) - remaining N Z fam := by
  obtain ⟨C,hC,rows⟩ := prime_F_typeI ζ A D hζ hζ1 hA hD
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).comp tendsto_natCast_atTop_atTop
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [rows,discarded_rows ζ A D hζ hζ1.le hA.le hD,GoldbachPolylog.F_small_masks D, cutoff_sizes D,
    gr.eventually_gt_atTop 4,eventually_ge_atTop (1:ℕ)] with N hrow hdeg hcop hcutoffs h4 hN
  dsimp only
  intro fam he ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have scale : (N:ℝ)^(3/5:ℝ)*(N:ℝ)^(2/5:ℝ)=N := by rw [← Real.rpow_add np]; norm_num
  change (4:ℝ)<(N:ℝ)^(3/5:ℝ) at h4
  have cut : 4*Vcut N<N := by
    have lim := (mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos np (2/5:ℝ))).trans_eq scale
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) :
        (Vcut N:ℝ) ≤ (N:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ)≤4)).trans_lt lim
  have id := signed_small_decomposition N Z (Ucut N) (Vcut N) fam hcutoffs.1 (fun v hv =>
    ⟨(hcop fam ha v hv).1, by have := (F_support hv).1.1; omega⟩)
  have row := (abs_le.mp (hrow fam he ha)).1
  have deg := (abs_le.mp (hdeg fam (Ucut N) (Vcut N) (fun a hm => ⟨(ha a hm).1,(ha a hm).2.2⟩))).2
  have sampleB := main_le_sample hN fam (fun a hm => (ha a hm).1)
  have upper := dominate_mang N fam Z
  unfold remaining
  change _ ≤ (C+1)*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ))-_
  dsimp only [L,Z] at *
  linarith only [id,row,deg,sampleB,upper]

theorem comparison_margin (ζ D ε : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hD : 0≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ ε*N*massWeight N fam - remaining N Z fam := by
  obtain ⟨C,hC,h⟩ := GoldbachPolylog.comparison ζ 1 D hζ hζ1 zero_lt_one hD
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cp : 0 < ε*(2*C2) := by positivity [C2_pos]
  filter_upwards [h,gr.eventually_ge_atTop (C/(ε*(2*C2))),gr.eventually_gt_atTop 0] with N hh hc hl
  dsimp only
  intro fam he ha
  let L := Real.log (N:ℝ)
  let V := ∑ a ∈ fam, 1/(a:ℝ)
  have vp : 0≤V := Finset.sum_nonneg (fun _ _ => by positivity)
  change 0<L at hl
  have coef : C/L ≤ ε*(2*C2) := (div_le_iff₀ hl).mpr
    ((div_le_iff₀ cp).mp hc |>.trans_eq (mul_comm ..))
  have e := hh fam he ha
  apply e.trans
  apply sub_le_sub_right
  change C*N*L^(-(1:ℝ))*V ≤ ε*N*massWeight N fam
  rw [Real.rpow_neg_one]
  calc _ = N*(C/L)*V := by ring
       _ ≤ N*(ε*(2*C2))*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef (Nat.cast_nonneg _)) vp
       _ = (ε*N)*((2*C2)*V) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_mass ..) (by positivity)

theorem comparison_of_remainder (fam : ℕ → Finset ℕ)
    (hfam : ∀ᶠ N : ℕ in atTop, ∀ a ∈ fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log (N:ℝ))^(6300000000:ℝ))
    (hrs : ∀ᶠ N : ℕ in atTop, Even N →
      |remaining N ⌊Real.exp ((Real.log (N:ℝ))^(99/100:ℝ))⌋₊ (fam N)| ≤ (N:ℝ)/16*massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  apply eventually_atTop.mp
  filter_upwards [hfam,hrs,GoldbachPolylog.comparison_margin (99/100:ℝ) 6300000000 (1/16) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] with N ha hR h
  intro he
  have p := h (fam N) he ha
  have q := (abs_le.mp (hR he)).1
  linarith only [p,q]

end
end GoldbachPolylog

-- Adapted from GoldbachPreparation.VaughanEndpoint (adnxuic).
namespace GoldbachPolylog

open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeICombined GoldbachPreparation.TypeICenter GoldbachPreparation.TypeIBrun
open GoldbachPreparation.VaughanClosure GoldbachPreparation.VaughanEndpoint
open scoped Classical

noncomputable section

lemma center_marks2800 {N : ℕ} (fam : Finset ℕ)
    (hm : ∀ a : ℕ, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam2800 N) a) (w : ℕ) :
    (primeCenterF N fam w : ℂ) = if N≤4*w ∧ 4*w≤3*N then
      ∑ A ∈ divisorMarks N 7 (markLam2800 N) (N-w), primeLog ((N-w)/A) else 0 := by
  have eq : divisorMarks N 7 (markLam2800 N) (N-w) = fam.filter (·∣N-w) := by
    ext a; simp only [divisorMarks,Finset.mem_filter,Finset.mem_Icc,hm]; tauto
  rw [primeCenterF]
  by_cases win : N≤4*w ∧ 4*w≤3*N
  · rw [ite_eq_left win,ite_eq_left win,eq,Finset.sum_filter,Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro a ha
    by_cases d : a∣N-w <;> by_cases p : ((N-w)/a).Prime <;> simp [primeLog,d,p]
  · simp [win]

theorem tailTerm_eq_boxTerm {N a b u v m n : ℕ} (fam : Finset ℕ)
    (hmem : ∀ A : ℕ, A ∈ fam ↔ (1≤A ∧ A≤N) ∧ InA N 7 (markLam2800 N) A)
    (hc : primeCenterF N fam (m*n) ≠ 0 → m.Coprime N ∧ n.Coprime N)
    (hm : m ∈ Ioc a b) (hn : n ∈ Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) fam m n : ℂ) =
    if N≤4*(m*n) ∧ 4*(m*n)≤3*N then boxTerm2800 N a b u v (betaTail N) primeLog m n else 0 := by
  have mp : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
  have np : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  have cf := center_marks2800 fam hmem (m*n)
  by_cases win : N≤4*(m*n) ∧ 4*(m*n)≤3*N
  · rw [ite_eq_left win] at cf ⊢
    unfold boxTerm2800
    rw [← cf]
    by_cases hF : primeCenterF N fam (m*n)=0
    · simp [tailTerm,hF]
    obtain ⟨cm, cn⟩ := hc hF
    have eq₁ : clipped N a b muC m = muC m*(roughInd ⌊sharpCut N⌋₊ m:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ m
      · have s : supported N a b m := ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2,cm,(rough_iff mp).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N a b m := fun h => r ((rough_iff mp).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    have eq₂ : clipped N u v (betaTail N) n = betaTail N n*(roughInd ⌊sharpCut N⌋₊ n:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ n
      · have s : supported N u v n := ⟨(Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2,cn,(rough_iff np).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N u v n := fun h => r ((rough_iff np).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    rw [eq₁,eq₂,tailTerm,rough_mul]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm,primeCenterF,win]

theorem remainder_small (hmo : sevenMoment2800) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam2800 N) a) →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ)) →
    |remaining N ⌊sharpCut N⌋₊ fam| ≤ ε*N := by
  obtain ⟨C,hC,global⟩ := TypeIIBoxes.center_sum_of_moment2800 hmo
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp gr
  filter_upwards [global,GoldbachPolylog.F_small_masks 6300000000,pow.eventually_ge_atTop (C/ε),gr.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with N bound cop hheight hl hN
  intro fam hf hs
  have hg (n : ℕ) (hn : n≤N) : ‖betaTail N n‖ ≤ Real.log N := by
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp [betaTail,tail,Real.log_natCast_nonneg]
    · exact betaTail_bound hn hn'
  have h := bound (betaTail N) hg
  have re : (remaining N ⌊sharpCut N⌋₊ fam:ℂ) =
      ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        TypeIIBoxes.centerBoxTerm2800 N (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
    unfold remaining
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    exact GoldbachPolylog.tailTerm_eq_boxTerm fam hf
      (fun hF => (cop fam hs (d*r) hF).2 d r rfl
        (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hr).1) hd hr
  rw [← re,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  let L := Real.log (N:ℝ)
  change 0<L at hl
  change C/ε ≤ L^(9/100:ℝ) at hheight
  have coef : C/L^(9/100:ℝ) ≤ ε :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).mpr (((div_le_iff₀ hε).mp hheight).trans_eq (mul_comm ..))
  change C*N*L^(-(9/100):ℝ) ≤ _
  rw [Real.rpow_neg hl.le]
  calc _ = (C/L^(9/100:ℝ))*N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg _)

end
end GoldbachPolylog

namespace GoldbachPolylog
open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

theorem seven_comparison (hmo : sevenMoment2800) (fam : ℕ → Finset ℕ)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ a, a∈fam N ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam2800 N) a)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ a∈fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ))
    (mass : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  obtain ⟨c,hc,hm⟩ := mass
  apply GoldbachPolylog.comparison_of_remainder fam hs
  filter_upwards [hf,hs,hm,GoldbachPolylog.remainder_small hmo (c/16) (by positivity)] with N hF hS hM hr
  intro he
  have e := hr (fam N) hF hS
  exact e.trans (by have := mul_le_mul_of_nonneg_left (hM he) (show 0≤(N:ℝ)/16 by positivity); linarith)

end
end GoldbachPolylog
