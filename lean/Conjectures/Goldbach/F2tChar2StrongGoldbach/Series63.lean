import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series52
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series54
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56

private theorem normalizePolynomialLCM {L : Type*} [CommMonoidWithZero L] [NormalizedGCDMonoid L] (f g : L) :
    normalize (lcm f g) = lcm f g := normalize_lcm f g

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneTail. See entry for licenses and changes.
section Part63S86CaseOneTail
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
def DiscrepancyPaid (K : Type*) [Field K] [Fintype K] (x : ℝ) (n : ℕ) : Prop :=
  ∀ (m r d : ℕ), m ≤ n → r ≤ ⌊x⌋₊ → d ≤ n →
    (n:ℝ) * ((m+1:ℝ)*tagBudget K x n*(((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3)
      / (qK K:ℝ)^⌈(n:ℝ)/x⌉₊) ≤ 1/9

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem paid_eventually {x : ℝ} (hx : 20000 < x) :
    ∀ᶠ n : ℕ in atTop, DiscrepancyPaid K x n := by
  let k := ⌊x⌋₊
  let q : ℝ := qK K
  let C := q^(tagHead K x) * (1+Real.exp 3) * (6*x)^(2+k)
  have hx' : 0 < x := by linarith
  have hq : 1 < q := by unfold q; linarith [qK_cast_ge_two (K:=K)]
  have hq0 : 0 < q := by linarith
  have hlim : Tendsto (fun j : ℕ => (j:ℝ)^(2+k) / q^j) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hq
  have hc := hlim.const_mul C
  rw [mul_zero] at hc
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hc.eventually_lt_const (by norm_num : (0:ℝ)<1/9))
  filter_upwards [eventually_ge_atTop (⌈2*x*J⌉₊),eventually_ge_atTop (1:ℕ)] with n hn hn1
  let a := ⌈(n:ℝ)/x⌉₊
  let j := a-a/2
  have nj : (n:ℝ) ≤ 2*x*j := by
    have ha : (n:ℝ) ≤ (a:ℝ)*x := (div_le_iff₀ hx').mp (Nat.le_ceil _)
    have he : (a:ℝ) ≤ 2*(j:ℝ) := by
      exact_mod_cast (show a ≤ 2*j by unfold j; omega)
    nlinarith only [ha,mul_le_mul_of_nonneg_right he hx'.le]
  have jj : J ≤ j := by
    have hJ' : (J:ℝ) ≤ (j:ℝ) := le_of_mul_le_mul_left
      ((Nat.ceil_le.mp hn).trans nj) (by positivity : 0 < 2*x)
    exact_mod_cast hJ'
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have j1 : (1:ℝ) ≤ j := by
    have : 0 < j := by
      by_contra! zj
      rw [show j = 0 by omega, Nat.cast_zero,mul_zero] at nj
      linarith
    exact_mod_cast this
  let T := 6*x*j
  have t3 : 3*(n:ℝ) ≤ T := by unfold T; linarith only [nj]
  have t1 : 1 ≤ T := by linarith
  have k2 : 2 ≤ k := by unfold k; apply Nat.le_floor; norm_num; linarith
  intro m r d hm hr hd
  have m' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have d' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have t2 : (m:ℝ)+1+d ≤ T := by linarith
  have t4 : (r:ℝ) ≤ T := by
    have rx : (r:ℝ) ≤ x := (Nat.cast_le.mpr hr).trans (Nat.floor_le hx'.le)
    unfold T
    nlinarith only [rx,hx,mul_le_mul_of_nonneg_left j1 hx'.le]
  have hpoly : ((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3 ≤ (1+Real.exp 3)*T^k := by
    have rtm : (r:ℝ)*m ≤ T^k := by
      apply le_trans _ (pow_le_pow_right₀ t1 k2)
      rw [sq]
      exact mul_le_mul t4 (by linarith) (by positivity) (by linarith)
    have p := (pow_le_pow_left₀ (by positivity) t2 r).trans (pow_le_pow_right₀ t1 hr)
    rw [add_mul,one_mul,mul_comm (Real.exp 3)]
    exact add_le_add p (mul_le_mul_of_nonneg_right rtm (by positivity))
  have ht : (n:ℝ)*((m:ℝ)+1) ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have he : tagBudget K x n / (qK K:ℝ)^a = q^(tagHead K x)/q^j := by
    change q^(tagHead K x + a/2) / q^a = _
    rw [pow_add, div_eq_div_iff (pow_pos hq0 _).ne' (pow_pos hq0 _).ne', mul_assoc,
      ←pow_add,show a/2+j = a by unfold j;omega]
  have hp : 0 ≤ tagBudget K x n / (qK K:ℝ)^a := by rw [he]; positivity
  apply le_trans _ (hJ j jj).le
  calc
    _ = (n:ℝ)*(m+1) * (((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3) *
        (tagBudget K x n / (qK K:ℝ)^a) := by unfold a;ring
    _ ≤ T^2 * ((1+Real.exp 3)*T^k) * (tagBudget K x n / (qK K:ℝ)^a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht hpoly (by positivity) (sq_nonneg T)) hp
    _ = _ := by
      rw [he]
      unfold C T
      rw [pow_add, pow_add, mul_pow, mul_pow]
      ring

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneTail

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoOffdiagGeometry. See entry for licenses and changes.
section Part64AxisTwoOffdiagGeometry
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite63x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_Top_translate (D b : K[X]) (a : ℕ) (t : K) (Z : K[X]) :
    axisTwoB D b a (t+1) Z = (b+D*axisTwoTop a t)+D*(X^a+Z) := by
  unfold axisTwoB axisTwoTop
  rw [C_add,C_1]
  ring

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem axisTwo_A_intercept {M D H : K[X]} {e d a n : ℕ}
    (mm : M.Monic) (dm : D.Monic) (mh : H.Monic) (hc : IsCoprime M D)
    (me : M.natDegree=e) (dd : D.natDegree=d) (hn : H.natDegree=n)
    (sz : e+d+a+1=n) (Z : K[X]) :
    let b := axisTwoBStar M H D
    let t := H.nextCoeff+M.nextCoeff+D.nextCoeff
    let B₀ := b+D*axisTwoTop a t
    let E := (M*B₀+H)/ₘ D
    let B := axisTwoB D b a (t+1) Z
    let A := (M*B+H)/ₘ D
    (D*E=M*B₀+H) ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      A=M*(X^a+Z)+E := by
  intro b t B₀ E B A
  have h0 : D∣M*b+H := (axisTwo_B_star_spec dm hc).2
  have h1 : D∣M*B₀+H := by
    have dd' : D∣M*(D*axisTwoTop a t) :=
      (dvd_mul_right D (axisTwoTop a t)).trans (dvd_mul_left _ M)
    exact (dvd_add dd' h0).trans (dvd_of_eq (by unfold B₀;ring))
  have e1 : D*E=M*B₀+H := by
    have h := modByMonic_add_div (M*B₀+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h1,zero_add] at h
    exact h
  have hb : B=B₀+D*(X^a+Z) := axisTwo_Top_translate D b a t Z
  have h2 : D∣M*B+H := by
    rw [hb]
    have d0 : D∣M*(D*(X^a+Z)) :=
      (dvd_mul_right D (X^a+Z)).trans (dvd_mul_left _ M)
    exact (dvd_add d0 h1).trans (dvd_of_eq (by ring))
  have aE : D*A=M*B+H := by
    have h := modByMonic_add_div (M*B+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h2,zero_add] at h
    exact h
  have shift := axisTwo_adjusted_shift_low dm mm mh dd me hn sz
  have low : (H+(M*D)*axisTwoTop a t).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    change (H+(M*D)*axisTwoTop a t).degree < ((n-1:ℕ):WithBot ℕ) at shift
    rwa [show n-1=e+d+a by omega] at shift
  have db : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) dm hc).1
    rwa [degree_eq_natDegree dm.ne_zero,dd] at h
  have mb : (M*b).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    rw [degree_mul,degree_eq_natDegree mm.ne_zero,me]
    have hg : ((e:ℕ):WithBot ℕ)+b.degree < (e:WithBot ℕ)+(d:WithBot ℕ) :=
      WithBot.add_lt_add_left (WithBot.coe_ne_bot) db
    exact hg.trans_le (by norm_cast; omega)
  have ED : E.degree < ((e+a:ℕ):WithBot ℕ) := by
    by_cases z : E=0
    · simp [z]
    have hde : (D*E).degree < ((e+d+a:ℕ):WithBot ℕ) := by
      rw [e1,show M*B₀+H = M*b+(H+(M*D)*axisTwoTop a t) by unfold B₀;ring]
      exact (degree_add_le ..).trans_lt (max_lt mb low)
    rw [degree_eq_natDegree (mul_ne_zero dm.ne_zero z),natDegree_mul dm.ne_zero z,dd] at hde
    rw [degree_eq_natDegree z]
    have dn : d+E.natDegree< e+d+a := by exact_mod_cast hde
    exact_mod_cast (show E.natDegree< e+a by omega)
  refine ⟨e1,ED,mul_left_cancel₀ dm.ne_zero ?_⟩
  rw [aE,hb]
  linear_combination -e1

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_cross_numerator {s Q₀ Q₁ D H B₀ E₀ E₁ π : K[X]}
    (h₀ : D*E₀=s^2*Q₀*B₀+H) (h₁ : D*E₁=s^2*Q₁*B₀+H) :
    D*(π*(Q₁*E₀+Q₀*E₁))=π*H*(Q₀+Q₁) := by
  linear_combination (π*Q₁)*h₀+(π*Q₀)*h₁+(π*s^2*Q₀*Q₁)*CharTwo.add_self_eq_zero B₀

set_option maxHeartbeats 4000000 in
def axisTwoCollision (s Q₀ Q₁ E₀ E₁ π : K[X]) (j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P∈ monicIrredFinsetK K j, ¬P∣s^2*Q₀ ∧
    P∣longConductor π s Q₀ E₀ U.val ∧ P∣longConductor π s Q₁ E₁ U.val

set_option maxHeartbeats 4000000 in
theorem axisTwo_collision_bound {s Q₀ Q₁ E₀ E₁ π D H B₀ : K[X]} {t r k a j : ℕ}
    (hs : s.Monic) (q₀ : IsMonicOfDegree Q₀ t) (q₁ : IsMonicOfDegree Q₁ t)
    (pp : IsMonicOfDegree π r) (rad : Squarefree Q₀) (cp : IsCoprime Q₀ π)
    (ch : IsCoprime Q₀ H) (ne : Q₀≠Q₁) (ae₀ : D*E₀=s^2*Q₀*B₀+H)
    (d₀ : E₀.degree<((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (d₁ : E₁.degree<((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (kr : r+a=2*k+1) (hj : 0< j) (hjk : j≤ k) :
    (axisTwoCollision s Q₀ Q₁ E₀ E₁ π j k).card≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Dlt := Q₁*axisD (π*Q₀) E₀-Q₀*axisD (π*Q₁) E₁
  have hne : Dlt≠0 := longConductor_offdiag_ne E₁ ae₀ q₀ q₁ ne rad cp ch
  let U₀ : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have c₀ := compact_axis_conductor_degree hs q₀.monic pp U₀ kr
    (by rw [q₀.natDegree_eq]; exact d₀)
  have c₁ := compact_axis_conductor_degree hs q₁.monic pp U₀ kr
    (by rw [q₁.natDegree_eq]; exact d₁)
  have de : Dlt.natDegree≤ t+(s.natDegree+t+k) := by
    have split : Dlt=Q₁*longConductor π s Q₀ E₀ U₀.val-
        Q₀*longConductor π s Q₁ E₁ U₀.val := by unfold Dlt longConductor;ring
    rw [split]
    apply (natDegree_sub_le _ _).trans
    rw [q₁.monic.natDegree_mul c₀.monic,q₀.monic.natDegree_mul c₁.monic,
      c₀.natDegree_eq,c₁.natDegree_eq,q₀.natDegree_eq,q₁.natDegree_eq,max_self]
  let R := ((monicIrredFinsetK K j).filter (fun P => P∣Dlt)).filter (fun P => ¬P∣s^2*Q₀)
  let T (P : K[X]) := (univ : Finset (MonicDegK K k)).filter
    fun U => P∣longConductor π s Q₀ E₀ U.val
  have hR : R.card≤(t+(s.natDegree+t+k))/j :=
    (card_filter_le ..).trans ((Part33a.card_irred_dvd_le hne hj).trans (Nat.div_le_div_right de))
  have hT (P : K[X]) (hP : P∈ R) : (T P).card=qK K^(k-j) := by
    obtain ⟨hπP,hnot⟩ := mem_filter.mp hP
    obtain ⟨pm,pd,pi⟩ := mem_monicIrredFinsetK.mp (mem_filter.mp hπP).1
    have co : IsCoprime (s*Q₀) P := by
      apply IsCoprime.symm
      apply pi.coprime_iff_not_dvd.mpr
      intro hb
      apply hnot
      rw [sq,mul_assoc]
      exact dvd_mul_of_dvd_right hb s
    unfold T longConductor
    rw [Part33a.card_monicDegK_ap_dvd pm co (pd.le.trans hjk),pd]
  have sub : axisTwoCollision s Q₀ Q₁ E₀ E₁ π j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P∣Dlt := longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR

end
end SuperPolyChar2.Part64

end Part64AxisTwoOffdiagGeometry

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoFrozenRows. See entry for licenses and changes.
section Part64AxisTwoFrozenRows
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e n : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance localFinite63x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoB0 (s Q H D : K[X]) (a : ℕ) : K[X] :=
  axisTwoBStar (s^2*Q) H D+D*axisTwoTop a (Q.nextCoeff+H.nextCoeff+D.nextCoeff)

set_option maxHeartbeats 4000000 in
def axisTwoEReal (s Q H D : K[X]) (a : ℕ) : K[X] :=
  ((s^2*Q)*axisTwoB0 s Q H D a+H)/ₘ D

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_E_real_spec (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic)
    (hm : H.Monic) (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n)
    (hn : e+d+a+1=n) (hc : IsCoprime (s^2*Q) D) (Z : K[X]) :
    let E := axisTwoEReal s Q H D a
    D*E=(s^2*Q)*axisTwoB0 s Q H D a+H ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      axisTwoAReal s Q H D a Z = (s^2*Q)*(X^a+Z)+E := by
  have x := axisTwo_A_intercept (a:=a) ((hs.pow 2).mul qm) dm hm hc md dd hd hn Z
  dsimp only at x ⊢
  unfold axisTwoEReal axisTwoB0 axisTwoAReal axisTwoBReal
  rw [axisTwo_trace_mul_square hs qm] at x
  simpa only [add_comm H.nextCoeff Q.nextCoeff] using x

omit [Fintype K] in
omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_B0_class_const (dm : D.Monic) {Q' : K[X]}
    (hc : IsCoprime (s^2*Q) D)
    (hq : D∣Q-Q') (ht : Q.nextCoeff=Q'.nextCoeff) :
    axisTwoB0 s Q H D a=axisTwoB0 s Q' H D a := by
  have hq' : D∣s^2*Q-s^2*Q' := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hq _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hc hq' H
  unfold axisTwoB0 axisTwoBStar
  rw [hB,ht]

set_option maxHeartbeats 4000000 in
def axisTwoFrozen (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (s Q H D π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (if π∣M*A₀*H then 0 else axisDivisorCount ρ M (longConductor π s Q E U.val)) /
      (compactWitnessDensity ρ M:ℂ)
  else 0

set_option maxHeartbeats 4000000 in
theorem axisTwo_frozen_support {β : K[X]→ℂ} {U : MonicDegK K k}
    (h : axisTwoFrozen ρ β s Q H D π a U≠0) :
    Squarefree Q ∧ IsCoprime (s^2*Q) D ∧ IsCoprime ((s^2*Q)*D) H ∧
      ¬π∣s^2*Q ∧ ¬π∣s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a ∧
      axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisTwoEReal s Q H D a) U.val)≠0 := by
  unfold axisTwoFrozen at h
  dsimp only at h
  split at h
  · rename_i g
    have M : ¬π∣s^2*Q*(s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a)*H := by
      intro e
      rw [ite_eq_left e,mul_zero,zero_div] at h
      exact h rfl
    rw [ite_eq_right M] at h
    exact ⟨g.1,g.2.1,g.2.2,
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _)),
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _)),
      (fun he => h (by rw [he,mul_zero,zero_div]))⟩
  · exact False.elim (h rfl)

set_option maxHeartbeats 4000000 in
theorem axisTwo_signedQ_shared_fibre (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n) (hn : e+d+a+1=n)
    (U : MonicDegK K k) (Z x : K[X])
    (box : X^a+Z=(compactAxisSection π a U).val+π*x^2)
    (deriv : axisD π (X^a+Z)=U.val) :
    let A := s^2*Q*((compactAxisSection π a U).val+π*x^2)+axisTwoEReal s Q H D a
    axisTwoSignedQ ρ β tag s Q H D a Z π =
      axisTwoFrozen ρ β s Q H D π a U*((muK A:ℂ)*tag D A) := by
  intro A
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  by_cases ok : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · have eA : axisTwoAReal s Q H D a Z=A := by
      have h := (axisTwo_E_real_spec hs qm dm hm md dd hd hn ok.2.1 Z).2.2
      change axisTwoAReal s Q H D a Z=M*(X^a+Z)+E at h
      simpa only [box] using h
    have cA : axisD (π*Q) A=longConductor π s Q E U.val := by
      change axisD (π*Q) (M*((compactAxisSection π a U).val+π*x^2)+E)=_
      rw [←box,←longConductor_eq_axisD,deriv]
    have mask : π∣M*A*H ↔ π∣M*A₀*H := by
      have ee : M*A*H=M*A₀*H+π*(M^2*x^2*H) := by
        unfold A A₀ M E
        ring
      rw [ee,dvd_add_left (dvd_mul_right π _)]
    unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_left ok,ite_eq_left ok,eA,cA,mask]
    ring
  · unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_right ok,ite_eq_right ok,zero_mul]

end
end SuperPolyChar2.Part64

end Part64AxisTwoFrozenRows

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoPairGain. See entry for licenses and changes.
section Part64AxisTwoPairGain
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part39a SuperPolyChar2.Part63
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
noncomputable local instance localFinite63x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite63x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoPairF (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ)
    (U : MonicDegK K k) (x : K[X]) (i : Fin 2) : K[X] :=
  s^2*(Q i)*((compactAxisSection π a U).val+π*x^2)+E i

set_option maxHeartbeats 4000000 in
def axisTwoPairC (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (U : MonicDegK K k)
    (i : Fin 2) : K[X] := longConductor π s (Q i) (E i) U.val

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P∣C) (hS : ¬P^2∣C) :
    P∈ irredSuppK (sqfreePartK C) := by
  have h₀ := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h₁ : ¬2 ≤ multK C P := fun hh =>
    hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_good_frozen {Q E : Fin 2 → K[X]} {R : K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hs : s.Monic)
    (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hE : ∀ i, (E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, ¬π∣Q i)
    (pa : ∀ i, ¬π∣s^2*Q i*(compactAxisSection π a U).val+E i)
    (co : ∀ i, IsCoprime (s^2*Q i) (E i))
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j∈ monicIrredFinsetK K (ρ j) ∧
      P i j∣axisTwoPairC s Q E π U i ∧ ¬(P i j)^2∣axisTwoPairC s Q E π U i)
    (hiso : ¬P 0 j₀∣axisTwoPairC s Q E π U 1)
    (hunit : ¬P 0 j₀∣π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j,ρ j)
    (hshort : ∀ j,ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (axisTwoPairC s Q E π U) R
    ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ))|^(8^(2*J+1)) ≤
        2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := axisTwoPairC s Q E π U
  let Z := (compactAxisSection π a U).val
  have hZ : IsMonicOfDegree Z a :=
    ⟨(compactAxisSection π a U).property.2,(compactAxisSection π a U).property.1⟩
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree hs (hQ i).monic hp U hk
      (by rw [(hQ i).natDegree_eq]; exact hE i)
  have hC : (fun i => compactLowOdd π s (Q i) (E i) Z)=C := by
    funext i
    change axisD (π*Q i) (s^2*Q i*Z+E i)=longConductor π s (Q i) (E i) U.val
    rw [←longConductor_eq_axisD,compact_axis_section_spec hp hi.squarefree ha hk]
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hcut : (compactLowFreeze (fun i=> compactLowOdd π s (Q i) (E i) Z) R).natDegree ≤ m := by
    rw [hC]
    change Rf.natDegree ≤ m
    omega
  have hfreeze := compactLow_frozen_pair_product hp hi hZ ha hk hk₀
    (fun _=> s) Q E (fun _=> hs) (fun i=> (hQ i).monic) sqf pq pa co
      (fun i=> by rw [(hQ i).natDegree_eq];exact hE i) hR hcut
  rw [hC] at hfreeze
  obtain ⟨b,hb,hSign⟩ := hfreeze w
  let V (i : Fin 2) := compactLowEven π s (Q i) (E i) Z+(π*s*Q i)*w.val
  let S (i : Fin 2) := (π*s*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i,∏ p∈ irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} p (splitPairK (V i+S i*x.val)):ℝ)
  have hp' (i j) := mem_monicIrredFinsetK.mp (hmark i j).1
  have hpi (i j) := (hp' i j).2.2
  have hdeg (i j) := (hp' i j).2.1
  have hinj (i) : Function.Injective (P i) := by
    intro p p' h
    exact hρ ((hdeg i p).symm.trans ((congrArg natDegree h).trans (hdeg i p')))
  have hsimple (i j) : P i j∈ irredSuppK (sqfreePartK (C i)) :=
    axisTwo_mark_simple (hp' i j).1 (hpi i j) (hc i).monic
      (hmark i j).2.1 (hmark i j).2.2
  have hpH : H < (P 0 j₀).natDegree := (hdeg 0 j₀).symm ▸ ht
  have hno := compactLowFreeze_target_unit C (hpi 0 j₀) hH hpH hR hRh hfull
  have hS : ¬P 0 j₀∣S 0 := fun hd =>
    ((hpi 0 j₀).prime.dvd_or_dvd hd).elim hunit hno
  have hrows (i) : (C i).natDegree+H ≤ m-Rf.natDegree+∑ j,(P i j).natDegree := by
    simp_rw [(hc i).natDegree_eq,hdeg]
    omega
  have hshort' (i j) : (P i j).natDegree+H ≤ m-Rf.natDegree := by
    rw [hdeg]
    have := hshort j
    omega
  have hw := compact_axis_multi_walsh j₀ C V S P hpi (fun i => (hc i).monic)
    hinj hsimple hiso (hmark 0 j₀).2.1 (hmark 0 j₀).2.2 hS hrows hshort' hpH.le (by rw [hdeg];omega)
  rw [hdeg] at hw
  let u (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ)
  have hEq (x) : u x=b*g x := hSign x
  have hAvg : wAvg u=b*wAvg g := by
    unfold wAvg
    simp only [hEq,←Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

end
end SuperPolyChar2.Part64

end Part64AxisTwoPairGain

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoTaggedGain. See entry for licenses and changes.
section Part64AxisTwoTaggedGain
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part39a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
noncomputable local instance localFinite63x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite63x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoPairGated (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ)
    (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ axisTwoPairF s Q E π a U x 0 ∧ E₁ ∣ axisTwoPairF s Q E π a U x 1 then
    ∏ i, (muK (axisTwoPairF s Q E π a U x i):ℝ)
  else 0

set_option maxHeartbeats 4000000 in
def axisTwoPairLeaf (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ) (U : MonicDegK K k) (i : Fin 2) (x : K[X]) : ℂ :=
  (muK (axisTwoPairF s Q E π a U x i):ℂ)*compactAxisShortTag L γ D (axisTwoPairF s Q E π a U x i)

set_option maxHeartbeats 4000000 in
def axisTwoPairJoint (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a m : ℕ) (U : MonicDegK K k) : ℂ :=
  ∑ x : degreeLT K m,
    axisTwoPairLeaf L γ D s Q E π a U 0 x.val * star (axisTwoPairLeaf L γ D s Q E π a U 1 x.val)

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_tag_period {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    {T R : K[X]} (hE : T∣R) (i : Fin 2) (w x : K[X]) :
    T∣axisTwoPairF s Q E π a U (w+R*x) i ↔ T∣axisTwoPairF s Q E π a U w i := by
  have hh : axisTwoPairF s Q E π a U (w+R*x) i =
      axisTwoPairF s Q E π a U w i+R*(R*(s^2*Q i*π*x^2)) := by
    unfold axisTwoPairF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_class_to_gated {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    {Rf E₀ E₁ : K[X]} (v : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀∣Rf) (h₁ : E₁∣Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
          ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ))|^(8^(2*J+1)) ≤
        2 / Real.sqrt ((qK K:ℝ)^v)+((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, axisTwoPairGated s Q E π a U E₀ E₁ x.val| ≤
      (qK K:ℝ)^m*compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,←div_le_iff₀ (pow_pos hq m),←abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit (axisTwoPairGated s Q E π a U E₀ E₁) _ ?_
  intro w
  simp only [axisTwoPairGated,axisTwo_pair_tag_period h₀,axisTwo_pair_tag_period h₁]
  by_cases good : E₀∣axisTwoPairF s Q E π a U w.val 0 ∧
      E₁∣axisTwoPairF s Q E π a U w.val 1
  · simp only [ite_eq_left good]
    have hc := hclass w
    have hn := (pow_nonneg (abs_nonneg _) _).trans hc
    unfold compactAxisGain
    refine (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hn (by positivity)).mpr ?_
    rw [Real.rpow_natCast]
    simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hc
  · simp only [ite_eq_right good,sum_const_zero,zero_div,abs_zero]
    exact compact_axis_gain_nonneg _ _ _ _

set_option maxHeartbeats 4000000 in
private theorem axisTwo_pair_gated_expand (L : K[X]→Finset K[X])
    (γ : K[X]→K[X]→ℂ) (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) (x : K[X]) :
    axisTwoPairLeaf L γ D s Q E π a U 0 x*star (axisTwoPairLeaf L γ D s Q E π a U 1 x) =
      ∑ E₀∈ L D,∑ E₁∈ L D,(γ D E₀*star (γ D E₁))*
        (axisTwoPairGated s Q E π a U E₀ E₁ x:ℂ) := by
  unfold axisTwoPairLeaf compactAxisShortTag
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs;rw [mul_sum]
  conv_lhs => rhs;rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl (fun E₀ _ => sum_congr rfl (fun E₁ _ => ?_))
  by_cases h₀ : E₀∣axisTwoPairF s Q E π a U x 0 <;>
    by_cases h₁ : E₁∣axisTwoPairF s Q E π a U x 1 <;>
      simp [axisTwoPairGated,h₀,h₁,Fin.prod_univ_two]
  ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_joint_identity (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) :
    axisTwoPairJoint L γ D s Q E π a m U =
      ∑ E₀∈ L D,∑ E₁∈ L D,(γ D E₀*star (γ D E₁))*
        ((∑ x : degreeLT K m,axisTwoPairGated s Q E π a U E₀ E₁ x.val :ℝ):ℂ) := by
  unfold axisTwoPairJoint
  simp_rw [axisTwo_pair_gated_expand L γ D Q E U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_joint_envelope (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀∈ L D,∀ E₁∈ L D,
      |∑ x : degreeLT K m,axisTwoPairGated s Q E π a U E₀ E₁ x.val| ≤ B) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤ (∑ E₀∈ L D,‖γ D E₀‖)^2*B := by
  rw [axisTwo_pair_joint_identity,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_good_joint {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hs : s.Monic)
    (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hE : ∀ i, (E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, ¬π∣Q i)
    (pa : ∀ i, ¬π∣s^2*Q i*(compactAxisSection π a U).val+E i)
    (co : ∀ i, IsCoprime (s^2*Q i) (E i))
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j∈ monicIrredFinsetK K (ρ j) ∧
      P i j∣axisTwoPairC s Q E π U i ∧ ¬(P i j)^2∣axisTwoPairC s Q E π U i)
    (hiso : ¬P 0 j₀∣axisTwoPairC s Q E π U 1)
    (hunit : ¬P 0 j₀∣π*s*Q 0)
    (hfull : ∀ i,(sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j,ρ j)
    (hshort : ∀j,ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (hL : ∀ T∈ L D,T.Monic ∧ 2*T.natDegree ≤ H) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤
      (∑ T∈ L D,‖γ D T‖)^2*((qK K:ℝ)^m*compactAxisGain (qK K) J H (ρ j₀)) := by
  apply axisTwo_pair_joint_envelope
  intro E₀ h₀ E₁ h₁
  let R := lcm E₀ E₁
  have m₀ := (hL E₀ h₀).1
  have m₁ := (hL E₁ h₁).1
  have rm : R.Monic := by
    unfold R
    rw [← normalizePolynomialLCM]
    exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero m₀.ne_zero m₁.ne_zero)
      (lcm_dvd_mul ..))
  have rd : R.natDegree ≤ H := by
    have v := natDegree_le_of_dvd (lcm_dvd_mul E₀ E₁) (mul_ne_zero m₀.ne_zero m₁.ne_zero)
    rw [m₀.natDegree_mul m₁] at v
    have d₀ := (hL E₀ h₀).2
    have d₁ := (hL E₁ h₁).2
    unfold R
    omega
  let C := axisTwoPairC s Q E π U
  have rf := compactLowFreeze_monic C rm
  have fit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C rm rd hfull).trans (by omega)
  have mul : R∣compactLowFreeze C R := dvd_lcm_right ..
  exact axisTwo_pair_class_to_gated (J:=J) (H:=H) (ρ j₀) rf fit
    ((dvd_lcm_left ..).trans mul) ((dvd_lcm_right ..).trans mul)
    (axisTwo_pair_good_frozen j₀ hρ hs hQ hp hi ha hk hk₀ hH hE sqf pq pa co P hmark
      hiso hunit hfull rm rd hrow hshort hbox ht)

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_plain_joint {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D : K[X]) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤
      (∑ T∈ L D,‖γ D T‖)^2*(qK K:ℝ)^m := by
  apply axisTwo_pair_joint_envelope
  intro E₀ _ E₁ _
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _=> (1:ℝ)) (fun x _ => ?_)).trans_eq ?_
  · unfold axisTwoPairGated
    split
    · rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _=> abs_nonneg _) (fun i _=> ?_ )
      exact_mod_cast abs_muK_le_one (axisTwoPairF s Q E π a U x.val i)
    · simp
  · rw [sum_const,nsmul_eq_mul,mul_one,card_univ,card_degreeLTK,Nat.cast_pow]

end
end SuperPolyChar2.Part64

end Part64AxisTwoTaggedGain

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoTruePair. See entry for licenses and changes.
section Part64AxisTwoTruePair
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part32d SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N : ℕ} {s H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance localFinite63x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite63x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def axisTwoActualJointRow (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s : K[X]) (Q : Fin 2 → K[X])
    (H D π : K[X]) (a : ℕ) (Z : K[X]) : ℝ :=
   (axisTwoSignedQ ρ β tag s (Q 0) H D a Z π *
     star (axisTwoSignedQ ρ β tag s (Q 1) H D a Z π)).re

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_fibre (β : K[X]→ℂ) (L : K[X]→Finset K[X])
    (γ : K[X]→K[X]→ℂ) (Q : Fin 2 → K[X])
    (hs : s.Monic) (qm : ∀ i,(Q i).Monic) (dm : D.Monic) (hm : H.Monic)
    (md : ∀ i,(s^2*Q i).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+1)
    (hn : e+d+a=N)
    (hp : IsMonicOfDegree π r) (hπ : Squarefree π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1) :
    (∑ Z : degreeLT K a,axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val) =
      ∑ U : MonicDegK K k,
        (axisTwoFrozen ρ β s (Q 0) H D π a U *
          star (axisTwoFrozen ρ β s (Q 1) H D π a U) *
          axisTwoPairJoint L γ D s Q (fun i => axisTwoEReal s (Q i) H D a) π a m U).re := by
  obtain ⟨w,hw⟩ := compact_axis_single_equiv hp hπ hrm hk
  let v : MonicDegK K k × degreeLT K m ≃ degreeLT K a :=
    w.trans (monicOfDegLT (K:=K) a).symm
  rw [← v.sum_comp (fun Z => axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [axisTwoPairJoint,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  have pol : (X^a : K[X])+(v (U,x)).val=(w (U,x)).val := by
    change ((monicOfDegLT (K:=K) a) ((monicOfDegLT (K:=K) a).symm (w (U,x)))).val=_
    rw [Equiv.apply_symm_apply]
  have box := pol.trans (hw U x).2
  have der := (congrArg (axisD π) pol).trans (hw U x).1
  have h (i : Fin 2) := axisTwo_signedQ_shared_fibre (ρ:=ρ) β (compactAxisShortTag L γ) hs
    (qm i) dm hm (md i) dd hd (by omega : e+d+a+1=N+1) U (v (U,x)).val x.val box der
  unfold axisTwoActualJointRow axisTwoPairLeaf axisTwoPairF
  rw [h 0,h 1,star_mul]
  apply congrArg Complex.re
  ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_zero (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (Q : Fin 2 → K[X])
    (hz : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s^2*Q i) D ∧ IsCoprime ((s^2*Q i)*D) H) ∨
      π∣s^2*Q i) (Z : K[X]) :
    axisTwoActualJointRow ρ β tag s Q H D π a Z=0 := by
  obtain ⟨i,hi⟩ := hz
  have h : axisTwoSignedQ ρ β tag s (Q i) H D a Z π=0 := by
    unfold axisTwoSignedQ
    dsimp only
    rcases hi with hh | hp
    · rw [ite_eq_right hh]
    · split
      · rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _),mul_zero,zero_div]
      · rfl
  unfold axisTwoActualJointRow
  fin_cases i
  · rw [show axisTwoSignedQ ρ β tag s (Q 0) H D a Z π=0 from h,zero_mul,Complex.zero_re]
  · rw [show axisTwoSignedQ ρ β tag s (Q 1) H D a Z π=0 from h,star_zero,mul_zero,Complex.zero_re]

end
end SuperPolyChar2.Part64

end Part64AxisTwoTruePair

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoPairThin. See entry for licenses and changes.
section Part64AxisTwoPairThin
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H v : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
noncomputable local instance localFinite63x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoThickRows (ρ : Fin J → ℕ) (s Q E π : K[X]) (k H : ℕ) :
    Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let C := longConductor π s Q E U.val
    axisDivisorCount ρ (s^2*Q) C ≠ 0 ∧ H < (sqfullPartK C).natDegree

set_option maxHeartbeats 4000000 in
theorem axisTwo_thick_rows_bound {Q E D Ht B₀ : K[X]}
    (hs : s.Monic) (hQ : IsMonicOfDegree Q t) (hπ : IsMonicOfDegree π r)
    (sqf : Squarefree Q) (pq : IsCoprime Q π) (qh : IsCoprime Q Ht)
    (lift : D*E=s^2*Q*B₀+Ht) (he : E.degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (hk : r+a=2*k+1) (hm : k+1=r+m) (hρ : ∀ i, 3*ρ i < m)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (axisTwoThickRows ρ s Q E π k H).card ≤ (k+1)*qK K^(k+s.natDegree-H/3) := by
  have hunit : IsCoprime (axisD (π*Q) E) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 lift sqf pq qh).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  have hC := compact_axis_conductor_degree hs hQ.monic hπ U hk
    (by rw [hQ.natDegree_eq]; exact he)
  refine mem_filter.mpr ⟨mem_univ _,hC.monic,lt_of_le_of_lt (by omega : 3*(H/3) ≤ H) hbig,?_⟩
  intro P hmon hirr hdvd
  refine compact_axis_witness_prime_cap (L:=k-H/3) hC.monic hZ ?_ ?_ P hmon hirr
    ((dvd_pow_self P (by decide : 2≠0)).trans hdvd)
  · intro i
    have := hρ i
    omega
  · rw [hC.natDegree_eq,hQ.natDegree_eq,ht]
    omega

set_option maxHeartbeats 4000000 in
def axisTwoPairBad (ρ : Fin J → ℕ) (s : K[X]) (Q E : Fin 2 → K[X])
    (π : K[X]) (k H : ℕ) (j₀ : Fin J) : Finset (MonicDegK K k) :=
  (axisTwoThickRows ρ s (Q 0) (E 0) π k H ∪ axisTwoThickRows ρ s (Q 1) (E 1) π k H) ∪
    axisTwoCollision s (Q 0) (Q 1) (E 0) (E 1) π (ρ j₀) k

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_bad_card {Q E : Fin 2 → K[X]} {D Ht B₀ : K[X]}
    (j₀ : Fin J) (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (neq : Q 0≠Q 1) (hπ : IsMonicOfDegree π r)
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i,IsCoprime (Q i) π)
    (qh : ∀ i,IsCoprime (Q i) Ht) (lift : ∀ i,D*E i=s^2*Q i*B₀+Ht)
    (he : ∀ i,(E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (hk : r+a=2*k+1) (hm : k+1=r+m) (hρ : ∀ i, 3*ρ i < m)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v)
    (hj : 0<ρ j₀) (jk : ρ j₀ ≤ k) :
    (axisTwoPairBad ρ s Q E π k H j₀).card ≤ compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H := by
  have p (i : Fin 2) := axisTwo_thick_rows_bound hs (hQ i) hπ (sqf i) (pq i) (qh i) (lift i)
    (he i) hk hm hρ ht hb hH hv
  have coll := axisTwo_collision_bound hs (hQ 0) (hQ 1) hπ (sqf 0) (pq 0) (qh 0)
    neq (lift 0) (he 0) (he 1) hk hj jk
  unfold axisTwoPairBad compactAxisPairBadCount
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (p 0) (p 1))) coll)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_simple_from_thin {D P : K[X]} (hD : D≠0)
    (pm : P.Monic) (pi : Irreducible P)
    (hdeg : (sqfullPartK D).natDegree < P.natDegree) :
    ¬P^2∣D := by
  intro co
  have hm := (pow_dvd_iff_multK_le pm pi.prime hD 2).mp co
  have hp : P∈ irredSuppK D := (mem_irredSuppK_iff hD).mpr
    ⟨pm,pi,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) co⟩
  have hdiv : P∣sqfullPartK D := dvd_trans
    (dvd_pow_self _ (by omega : multK D P≠0))
    (Finset.dvd_prod_of_mem (f:=fun J=> J^multK D J) (mem_filter.mpr ⟨hp,hm⟩))
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hdiv (sqfullPartK_monic D).ne_zero)

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_markers {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hρ : ∀ i, H<ρ i ∧ ρ i < r)
    (hc : ∀ i, (axisTwoPairC s Q E π U i).Monic)
    (hcount : ∀ i,axisDivisorCount ρ (s^2*Q i) (axisTwoPairC s Q E π U i)≠0)
    (hg : U∉ axisTwoPairBad ρ s Q E π k H j₀) :
    ∃ P : Fin 2 → Fin J → K[X],
      (∀ i j,P i j∈ monicIrredFinsetK K (ρ j) ∧ P i j∣axisTwoPairC s Q E π U i ∧
        ¬(P i j)^2∣axisTwoPairC s Q E π U i) ∧
      ¬P 0 j₀∣axisTwoPairC s Q E π U 1 ∧ ¬P 0 j₀∣π*s*Q 0 ∧
      (∀ i,(sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H) := by
  let C := axisTwoPairC s Q E π U
  have hthin (i : Fin 2) : (sqfullPartK (C i)).natDegree ≤ H := by
    by_contra! hbad
    have hthick : U∈ axisTwoThickRows ρ s (Q i) (E i) π k H :=
      mem_filter.mpr ⟨mem_univ _,hcount i,hbad⟩
    apply hg
    refine mem_union_left _ ?_
    fin_cases i
    · exact mem_union_left _ hthick
    · exact mem_union_right _ hthick
  have tu (i : Fin 2) : ∃ p∈ axisTuples ρ (s^2*Q i), (∏ j,p j)∣C i := by
    by_contra! hnone
    apply hcount i
    exact sum_eq_zero (fun p hp => ite_eq_right (hnone p hp))
  choose p hp hdiv using tu
  have hpd (i j) : p i j∣C i := (dvd_prod_of_mem (p i) (mem_univ j)).trans (hdiv i)
  have pr (i j) := (axisTuple_stats (hp i)).1 j
  obtain ⟨pm,pi,pd,pnd⟩ := pr 0 j₀
  have hP : p 0 j₀∈ monicIrredFinsetK K (ρ j₀) := mem_monicIrredFinsetK.mpr ⟨pm,pd,pi⟩
  refine ⟨p,?_,?_,?_,hthin⟩
  · intro i j
    obtain ⟨pm',pi',pd',_⟩ := pr i j
    exact ⟨mem_monicIrredFinsetK.mpr ⟨pm',pd',pi'⟩,hpd i j,
      axisTwo_simple_from_thin (hc i).ne_zero pm' pi' ((hthin i).trans_lt ((hρ j).1.trans_eq pd'.symm))⟩
  · intro hcross
    exact hg (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p 0 j₀,hP,pnd,hpd 0 j₀,hcross⟩))
  · intro hd
    rcases pi.prime.dvd_or_dvd hd with hD | hq
    · rcases pi.prime.dvd_or_dvd hD with hπ' | hs'
      · have ee := eq_of_monic_of_associated pm hπ.monic (pi.associated_of_dvd hi hπ')
        have v : ρ j₀=r := pd.symm.trans ((congrArg natDegree ee).trans hπ.natDegree_eq)
        exact (hρ j₀).2.ne v
      · exact pnd (dvd_mul_of_dvd_left (hs'.trans (dvd_pow_self _ (by decide : 2≠0))) _)
    · exact pnd (dvd_mul_of_dvd_right hq _)

end
end SuperPolyChar2.Part64

end Part64AxisTwoPairThin

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoPairEstimate. See entry for licenses and changes.
section Part64AxisTwoPairEstimate
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m t H v : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
noncomputable local instance localFinite63x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def axisTwoCross (frozen : Fin 2 → MonicDegK K k → ℂ)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a m : ℕ) (U : MonicDegK K k) : ℝ :=
  (frozen 0 U * star (frozen 1 U) * axisTwoPairJoint L γ D s Q E π a m U).re

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_cross_sum_envelope
    (X : MonicDegK K k → ℝ) (B : Finset (MonicDegK K k))
    {A gain : ℝ} {R : ℕ} (hA : 0 ≤ A) (hg : 0 ≤ gain) (ha : k+m=a)
    (hbad : B.card ≤ R)
    (hplain : ∀ U,X U≠0 → |X U| ≤ A*(qK K:ℝ)^m)
    (hgood : ∀ U,X U≠0 → U∉ B → |X U| ≤ A*((qK K:ℝ)^m*gain)) :
    |∑ U,X U| ≤ (qK K:ℝ)^a*(A*(gain+(R:ℝ)/(qK K:ℝ)^k)) := by
  let z := A*(qK K:ℝ)^m
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hz : 0 ≤ z := by unfold z;positivity
  calc
    _ ≤ ∑ U,|X U| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ U,(z*gain+if U∈ B then z else 0) := by
      refine sum_le_sum fun U _ => ?_
      by_cases hx : X U=0
      · rw [hx,abs_zero]
        split <;> positivity
      by_cases hu : U∈ B
      · rw [ite_eq_left hu]
        exact (hplain U hx).trans (le_add_of_nonneg_left (mul_nonneg hz hg))
      · rw [ite_eq_right hu,add_zero]
        simpa only [z,mul_assoc] using hgood U hx hu
    _ = (qK K:ℝ)^k*(z*gain)+(B.card:ℝ)*z := by
      rw [sum_add_distrib,←sum_filter]
      simp [card_monicDegK]
    _ ≤ (qK K:ℝ)^k*(z*gain)+(R:ℝ)*z :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) hz)
    _ = _ := by rw [←ha,pow_add];unfold z;field_simp

set_option maxHeartbeats 4000000 in
private theorem axisTwo_pair_ray_envelope {f₀ f₁ Y : ℂ} {A W G g : ℝ} (hA : 0 ≤ A)
    (hg : 0 ≤ g) (h₀ : ‖f₀‖ ≤ W) (h₁ : ‖f₁‖ ≤ W) (hG : g ≤ G) (hY : ‖Y‖ ≤ g^2*A) :
    |(f₀*star f₁*Y).re| ≤ W^2*G^2*A := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  have hW : 0 ≤ W := (norm_nonneg f₀).trans h₀
  have hG0 : 0 ≤ G := hg.trans hG
  calc
    _ ≤ W^2*(G^2*A) := by
      exact mul_le_mul
        (by rw [sq];exact mul_le_mul h₀ h₁ (norm_nonneg _) hW)
        (hY.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hG 2) hA))
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_pair_uniform {Q E : Fin 2 → K[X]} {D Ht B₀ : K[X]}
    (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i,IsMonicOfDegree (Q i) t) (hne : Q 0≠Q 1)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hE : ∀ i,(E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, IsCoprime (Q i) π)
    (qh : ∀ i, IsCoprime (Q i) Ht) (lift : ∀ i,D*E i=s^2*Q i*B₀+Ht)
    (co : ∀ i,IsCoprime (s^2*Q i) (E i))
    (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : ∀ i,6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hL : ∀ T∈ L D,T.Monic ∧ 2*T.natDegree ≤ H)
    (frozen : Fin 2 → MonicDegK K k → ℂ)
    (sup : ∀ i U, frozen i U≠0 →
      (¬π∣s^2*Q i*(compactAxisSection π a U).val+E i) ∧
        axisDivisorCount ρ (s^2*Q i) (axisTwoPairC s Q E π U i)≠0)
    {W G : ℝ}
    (hW : ∀ i U,‖frozen i U‖ ≤ W)
    (hG : (∑ T∈ L D,‖γ D T‖) ≤ G) :
    |∑ U:MonicDegK K k,axisTwoCross frozen L γ D s Q E π a m U| ≤
      (qK K:ℝ)^a*(W^2*G^2*(compactAxisGain (qK K) J H (ρ j₀)+
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H:ℝ)/(qK K:ℝ)^k)) := by
  let B := axisTwoPairBad ρ s Q E π k H j₀
  have hj := hρ j₀
  have bnd := axisTwo_pair_bad_card (ρ:=ρ) j₀ hs hQ hne hπ sqf pq qh lift hE hk
    (by omega : k+1=r+m) (fun j=>(hρ j).2.1) ht hb (by omega) (by omega)
    (by omega) (by omega)
  have hg : 0 ≤ ∑ T∈ L D,‖γ D T‖ := sum_nonneg fun _ _=> norm_nonneg _
  have dwin : k+m=a := by omega
  have diss : ∀ i, ¬π∣Q i := fun i => hi.coprime_iff_not_dvd.mp (pq i).symm
  refine axisTwo_cross_sum_envelope (axisTwoCross frozen L γ D s Q E π a m) B (by positivity)
    (compact_axis_gain_nonneg (qK K) J H (ρ j₀)) dwin bnd ?_ ?_
  · intro U _
    exact axisTwo_pair_ray_envelope (by positivity) hg (hW 0 U) (hW 1 U) hG
      (axisTwo_pair_plain_joint (Q:=Q) (E:=E) (U:=U) (s:=s) (π:=π) (a:=a) (m:=m) L γ D)
  · intro U hn hu
    have nw (i : Fin 2) : frozen i U≠0 := by
      intro hz
      apply hn
      unfold axisTwoCross
      fin_cases i
      · rw [show frozen 0 U=0 from hz,zero_mul,zero_mul,Complex.zero_re]
      · rw [show frozen 1 U=0 from hz,star_zero,mul_zero,zero_mul,Complex.zero_re]
    have HC (i : Fin 2) : (axisTwoPairC s Q E π U i).Monic := by
      have hh : (E i).degree < ((2*s.natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ) := by
        rw [(hQ i).natDegree_eq]
        exact hE i
      exact (compact_axis_conductor_degree hs (hQ i).monic hπ U hk hh).monic
    obtain ⟨P,mt,iso,un,full⟩ := axisTwo_pair_markers j₀ hπ hi (fun i => by
      have h := hρ i
      omega) HC (fun i=>(sup i U (nw i)).2) hu
    have Gd := axisTwo_pair_good_joint j₀ hinj hs hQ hπ hi hm hk (by omega) hH hE sqf diss
      (fun i=>(sup i U (nw i)).1) co P mt iso un full (by omega)
      (fun j=> by have h:=hρ j;omega) (by omega) (by omega) L γ D hL
    exact axisTwo_pair_ray_envelope (mul_nonneg (by positivity)
      (compact_axis_gain_nonneg (qK K) J H (ρ j₀))) hg (hW 0 U) (hW 1 U) hG Gd

end
end SuperPolyChar2.Part64

end Part64AxisTwoPairEstimate

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoActualPair. See entry for licenses and changes.
section Part64AxisTwoActualPair
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N b V R G₀ : ℕ} {H π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance localFinite63x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite63x11 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (s : MonicDegK K b) (D : MonicDegK K d) (u : degreeLT K d) (c : K)
    (F : Fin 2 → MonicDegK K (e-2*b))
    (hf : ∀ i,F i ∈ axisTwoClass D u c (e-2*b)) (hneq : F 0≠F 1)
    (hm : IsMonicOfDegree H (N+1)) (hn : e+d+a=N) (hb : 2*b ≤ e)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : ∀ i,6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (hρsum : (∑ i,ρ i)=e+r+V)
    (hR : 1 ≤ R) (hV : 6*R+2 ≤ V) (hRG : b+2*G₀ ≤ R/3)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R) (hpoly : 8*N ≤ qK K^G₀)
    (hN : 2 ≤ N) (hL : ∀ T∈ L D.val,T.Monic ∧ 2*T.natDegree ≤ R)
    {W G : ℝ} (hG : (∑ T∈ L D.val,‖γ D.val T‖) ≤ G)
    (hW : ∀ (i : Fin 2) (U : MonicDegK K k), ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W) :
    |∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val (fun i => (F i).val) H D.val π a Z.val|
      ≤ (qK K:ℝ)^a*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  let Q : Fin 2 → K[X] := fun i => (F i).val
  let E : Fin 2 → K[X] := fun i => axisTwoEReal s.val (Q i) H D.val a
  have Qd (i : Fin 2) : IsMonicOfDegree (Q i) (e-2*b) :=
    ⟨(F i).property.2,(F i).property.1⟩
  have neq : Q 0≠Q 1 := fun h => hneq (Subtype.ext h)
  have md (i : Fin 2) : (s.val^2*Q i).natDegree=e := by
    rw [(s.property.1.pow 2).natDegree_mul (Qd i).monic,natDegree_pow,
      s.property.2,(Qd i).natDegree_eq]
    omega
  by_cases good : ∀ i, (Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
      IsCoprime ((s.val^2*Q i)*D.val) H) ∧ ¬π∣s.val^2*Q i
  · have tt (i : Fin 2) : (Q i).nextCoeff=c := (mem_filter.mp (hf i)).2
    have cong (i : Fin 2) : D.val∣Q i-u.val := (mem_filter.mp (mem_filter.mp (hf i)).1).2
    have cc (i : Fin 2) : D.val∣Q i-Q 0 := by
      have ee := dvd_sub (cong i) (cong 0)
      convert ee using 1
      ring
    have bb (i : Fin 2) : axisTwoB0 s.val (Q i) H D.val a=axisTwoB0 s.val (Q 0) H D.val a :=
      axisTwo_B0_class_const D.property.1 (good i).1.2.1 (cc i) ((tt i).trans (tt 0).symm)
    have Edata (i : Fin 2) := axisTwo_E_real_spec s.property.1 (Qd i).monic D.property.1 hm.monic
      (md i) D.property.2 hm.natDegree_eq (by omega : e+d+a+1=N+1) (good i).1.2.1 0
    have lift (i : Fin 2) : D.val*E i=s.val^2*Q i*axisTwoB0 s.val (Q 0) H D.val a+H := by
      change D.val*axisTwoEReal s.val (Q i) H D.val a=_
      rw [←bb i]
      exact (Edata i).1
    have Edeg (i : Fin 2) : (E i).degree < ((2*s.val.natDegree+(e-2*b)+a:ℕ):WithBot ℕ) := by
      have sx := s.property.2
      rw [show 2*s.val.natDegree+(e-2*b)+a=e+a by omega]
      exact (Edata i).2.1
    have qπ (i : Fin 2) : IsCoprime (Q i) π :=
      (hi.coprime_iff_not_dvd.mpr (fun h => (good i).2 (dvd_mul_of_dvd_right h _))).symm
    have hM (i : Fin 2) : IsCoprime (s.val^2*Q i) H := (good i).1.2.2.of_mul_left_left
    have qH (i : Fin 2) : IsCoprime (Q i) H := (hM i).of_mul_left_right
    have co (i : Fin 2) : IsCoprime (s.val^2*Q i) (E i) := by
      have x := (hM i).add_mul_left_right (axisTwoB0 s.val (Q 0) H D.val a)
      rw [add_comm,←lift i] at x
      exact x.of_mul_right_right
    let f := fun (i : Fin 2) (U : MonicDegK K k) => axisTwoFrozen ρ β s.val (Q i) H D.val π a U
    have sup (i : Fin 2) (U : MonicDegK K k) (h : f i U≠0) :
        (¬π∣s.val^2*Q i*(compactAxisSection π a U).val+E i) ∧
          axisDivisorCount ρ (s.val^2*Q i) (axisTwoPairC s.val Q E π U i)≠0 := by
      have z := axisTwo_frozen_support h
      exact ⟨z.2.2.2.2.1,z.2.2.2.2.2⟩
    have totals : (∑ i,ρ i)=2*s.val.natDegree+(e-2*b)+r+V := by
      have sx := s.property.2
      omega
    rw [axisTwo_actual_pair_fibre β L γ Q s.property.1 (fun i => (Qd i).monic) D.property.1
      hm.monic md D.property.2 hm.natDegree_eq hn hp hi.squarefree hrm hk]
    change |∑ U : MonicDegK K k,axisTwoCross f L γ D.val s.val Q E π a m U| ≤ _
    refine (axisTwo_pair_uniform j₀ hinj s.property.1 Qd neq hp hi Edeg
      (fun i => (good i).1.1) qπ qH lift co hrm hk hρ totals (by rw [s.property.2];omega)
      hR hV L γ hL f sup hW hG).trans ?_
    have hj := hρ j₀
    have hq : 2 ≤ qK K := Fintype.one_lt_card
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (compact_axis_pair_exponential hq hN (by omega) (by omega) (by omega)
        hG₀ (by omega) (by omega) (by rwa [s.property.2]) hpoly) (by positivity)) (by positivity)
  · push Not at good
    have z : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
        IsCoprime ((s.val^2*Q i)*D.val) H) ∨ π∣s.val^2*Q i := by
      obtain ⟨i,h⟩ := good
      exact ⟨i,by tauto⟩
    have k0 : (∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)=0 :=
      sum_eq_zero fun Z _ => axisTwo_actual_pair_zero β (compactAxisShortTag L γ) Q z Z.val
    change |(∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)| ≤ _
    rw [k0,abs_zero]
    positivity

end
end SuperPolyChar2.Part64

end Part64AxisTwoActualPair

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoOuterCross. See entry for licenses and changes.
section Part64AxisTwoOuterCross
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance localFinite63x12 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite63x13 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem axisTwo_class_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-1))^2) =
      z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  exact mul_div_mul_left _ _ (pow_pos q0 _).ne'

set_option maxHeartbeats 4000000 in
private theorem axisTwo_pairs_budget {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (f : ι→ι→ℝ) {N B V : ℝ} (hN : 0 < N) (hc : (T.card:ℝ)=N)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hf : ∀ x∈ T,∀ y∈ T.erase x,f x y ≤ B) :
    (∑ x∈ T,∑ y∈ T.erase x,f x y/(V*N)) ≤ N/V*B := by
  have hh (x) (hx : x∈ T) : (∑ y∈ T.erase x,f x y) ≤ N*B := by
    refine (sum_le_sum (hf x hx)).trans ?_
    rw [sum_const,nsmul_eq_mul,←hc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset x T))) hB
  have hu : (∑ x∈ T,∑ y∈ T.erase x,f x y) ≤ N*(N*B) := by
    refine (sum_le_sum hh).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hc]
  simp_rw [←sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V,mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

set_option maxHeartbeats 4000000 in
theorem axisTwo_offdiag_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈ S,2*b+d+1 ≤ e) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ b∈ S,∀ (s : MonicDegK K b) (D : MonicDegK K d)
      (u : degreeLT K d) (c : K),∀ π∈ monicIrredFinsetK K r,
      ∀ Q∈ axisTwoClass D u c (e-2*b),∀ Q'∈(axisTwoClass D u c (e-2*b)).erase Q,
        (∑ Z : degreeLT K a,
          (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
            star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re) ≤ (qK K:ℝ)^a*B) :
    axisTwoOffDiagonal ρ S e d a r β tag H ≤ 2*B := by
  have hq : 0 < (qK K:ℝ) := qK_cast_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisTwo_block_mass K S e d a r ht hr).2 hB)
  simp only [axisTwoOffDiagonal,axisTwoBlocks,sum_mul,sum_sigma,sum_product]
  refine sum_le_sum fun b hb => sum_le_sum fun s _ => sum_le_sum fun D _ => ?_
  have fit := ht b hb
  have reorder (f : degreeLT K a → degreeLT K d → K → K[X] → ℝ) :
      (∑ Z : degreeLT K a,∑ u : degreeLT K d,∑ c : K,∑ π∈ monicIrredFinsetK K r,f Z u c π) =
        ∑ u : degreeLT K d,∑ c : K,∑ π∈ monicIrredFinsetK K r,∑ Z : degreeLT K a,f Z u c π := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  rw [reorder,reorder]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => sum_le_sum fun π hπ => ?_
  let C := axisTwoClass D u c (e-2*b)
  let f := fun (Q Q' : MonicDegK K (e-2*b)) (Z : degreeLT K a) =>
    (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
      star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re
  change (∑ Z : degreeLT K a,axisTwoBlockWeight K e d a r b*
      ((∑ Q∈ C,∑ Q'∈ C.erase Q,f Q Q' Z)/((qK K:ℝ)^(e-2*b-d-1))^2)) ≤ _
  rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  simp_rw [axisTwo_class_scale]
  simp only [sum_div]
  have swap :
      (∑ Z : degreeLT K a,∑ Q∈ C,∑ Q'∈ C.erase Q,
        f Q Q' Z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1))) =
      ∑ Q∈ C,∑ Q'∈ C.erase Q,
        (∑ Z : degreeLT K a,f Q Q' Z)/
          (((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1)) := by
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun Q' _ => (sum_div ..).symm
  rw [swap]
  have hC : (C.card:ℝ)=(qK K:ℝ)^(e-2*b-d-1) := by
    unfold C
    rw [axisTwo_class_card (by omega),Nat.cast_pow]
  refine (axisTwo_pairs_budget C (fun Q Q' => ∑ Z : degreeLT K a,f Q Q' Z)
    (pow_pos hq _) hC (by positivity)
    (show 0 ≤ (qK K:ℝ)^(e+d+a)*(Iq K r:ℝ) by positivity) (hp b hb s D u c π hπ)).trans_eq ?_
  unfold axisTwoBlockWeight
  ring

end
end SuperPolyChar2.Part64

end Part64AxisTwoOuterCross

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoFrozenBound. See entry for licenses and changes.
section Part64AxisTwoFrozenBound
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k d e N : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance localFinite63x14 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_frozen_norm_le (β : K[X]→ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+1)
    (hn : e+d+a=N) (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hr : r ≤ a+1) (hN : 4 ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ‖axisTwoFrozen ρ β s Q H D π a U‖ ≤ ‖β (s^2*Q)‖*(N:ℝ)^(3*J) := by
  have hh : s.natDegree*2+Q.natDegree=e := by
    rw [(hs.pow 2).natDegree_mul qm,natDegree_pow] at md
    omega
  have hp0 := compact_axis_density_lower ((hs.pow 2).mul qm).ne_zero hN ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (show (s^2*Q).natDegree ≤ N by omega)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hdp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp0) (by positivity)
  have hrec : 1/p ≤ (N:ℝ)^(2*J) :=
    (div_le_iff₀ hdp).mpr (by rw [mul_comm]; exact hp0)
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let V := longConductor π s Q E U.val
  let X₀ := if π∣M*(M*(compactAxisSection π a U).val+E)*H then (0:ℂ)
    else axisDivisorCount ρ M V
  change ‖if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
    then β M*X₀/(p:ℂ) else 0‖ ≤ _
  by_cases hg : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · rw [ite_eq_left hg]
    have hE : E.degree < ((e+a:ℕ):WithBot ℕ) :=
      (axisTwo_E_real_spec hs qm dm hm md dd hd (by omega) hg.2.1 0).2.1
    have eQ : 2*s.natDegree+Q.natDegree=e := by omega
    have hE' : E.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ) := by rwa [eQ]
    have hC : IsMonicOfDegree V (s.natDegree+Q.natDegree+k) :=
      compact_axis_conductor_degree hs qm hp U hk hE'
    have NN : s.natDegree+Q.natDegree+k ≤ N := by omega
    have hX₀ : ‖X₀‖ ≤ (N:ℝ)^J := by
      unfold X₀
      split
      · rw [norm_zero]
        positivity
      · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
          (fun i => (Nat.div_le_self _ (ρ i)).trans NN) M
    have n0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    calc
      ‖β M*X₀/(p:ℂ)‖ = ‖β M‖*‖X₀‖*(1/p) := by
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdp,
          div_eq_mul_one_div]
      _ ≤ ‖β M‖*(N:ℝ)^J*(N:ℝ)^(2*J) := mul_le_mul
        (mul_le_mul_of_nonneg_left hX₀ (norm_nonneg _)) hrec
        (one_div_nonneg.mpr hdp.le) (mul_nonneg (norm_nonneg _) (pow_nonneg n0 _))
      _ = ‖β M‖*(N:ℝ)^(3*J) := by
        rw [mul_assoc,←pow_add,show J+2*J=3*J by omega]
  · rw [ite_eq_right hg,norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

end
end SuperPolyChar2.Part64

end Part64AxisTwoFrozenBound

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoScheduled. See entry for licenses and changes.
section Part64AxisTwoScheduled
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N v C R G₀ z : ℕ} {H : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance localFinite63x15 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite63x16 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_scheduled_offdiag (j₀ : Fin J) (hinj : Function.Injective ρ)
    (S : Finset ℕ) (hS : ∀ b∈ S,2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2)
    (hh : IsMonicOfDegree H (N+1)) (hN : 4 ≤ N) (hn : e+d+a=N)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hr : 16*N/J ≤ r)
    (hρ : ∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (hsum : (∑ i,ρ i)=e+r+v)
    (hR : 1 ≤ R) (hv : 6*R+2 ≤ v) (hpoly : 8*N ≤ qK K^G₀)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R)
    (hbase : (Nat.clog 2 N)^2+2*G₀ ≤ R/3)
    (large : ∀ r d u : ℕ,16*N/J ≤ r → d+r+v < 2*(J*u) → 6*R+2 ≤ u ∧ 4*N ≤ qK K^u)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hβ : ∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C)
    (hL : ∀ M T,T∈ L M → T.Monic ∧ T.natDegree ≤ z)
    (hξ : ∀ M T,T∈ L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C)
    {A t : ℝ} (hA : 0 < A) (ht : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ F : K[X],F.Monic → F.natDegree ≤ N → compactDivisorMass F ≤ A)
    (hshort : 2*z ≤ R) :
    let W := A^C*(N:ℝ)^(3*J)
    let G := t*A^(2*C)
    axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤
      2*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  intro W G
  have hρ' (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2; omega,(large r e _ hr (hρ i).2.1).2⟩
  have hsize : z ≤ N := by
    have a0 := (large r e _ hr (hρ j₀).2.1).1
    have a1 := (hρ' j₀).2.1
    omega
  have rr : 0 < r := by have := (hρ j₀).2.2.2; omega
  have spec (i : Fin J) : 6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hp := hρ i
    exact ⟨(large r e _ hr hp.2.1).1,hp.2.2.1,by omega⟩
  refine axisTwo_offdiag_bound ρ S e d a r β (compactAxisShortTag L ξ) H
    (fun b hb => (hS b hb).1) rr (by positivity) ?_
  intro b hb s D u c π hπ Q₀ hq Q₁ htq
  obtain ⟨pm,pd,prime⟩ := mem_monicIrredFinsetK.mp hπ
  have hp : IsMonicOfDegree π r := ⟨pd,pm⟩
  have fit := (hS b hb).1
  let F : Fin 2 → MonicDegK K (e-2*b) := ![Q₀,Q₁]
  have Fmem (i : Fin 2) : F i∈ axisTwoClass D u c (e-2*b) := by
    fin_cases i
    · exact hq
    · exact (mem_erase.mp htq).2
  have Fne : F 0≠F 1 := fun h => (mem_erase.mp htq).1 h.symm
  have hG : (∑ E∈ L D.val,‖ξ D.val E‖) ≤ G := by
    have head (T) (hT : T∈ L D.val) : compactDivisorMass T ≤ A :=
      hτ T (hL _ _ hT).1 ((hL _ _ hT).2.trans hsize)
    refine (compact_axis_short_tag_norm _ ξ
      (hτ D.val D.property.1 (by rw [D.property.2];omega)) head (hξ D.val)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard := compact_axis_label_card (L D.val) (fun T hT => (hL _ _ hT).2)
    exact (show ((L D.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht
  have hW (i : Fin 2) (U : MonicDegK K k) :
      ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W := by
    have md : (s.val^2*(F i).val).natDegree=e := by
      rw [(s.property.1.pow 2).natDegree_mul (F i).property.1,natDegree_pow,
        s.property.2,(F i).property.2]
      omega
    have mm : (s.val^2*(F i).val).Monic := (s.property.1.pow 2).mul (F i).property.1
    refine (axisTwo_frozen_norm_le β U s.property.1 (F i).property.1 D.property.1 hh.monic
      md D.property.2 hh.natDegree_eq hn hp hk (by omega) hN hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,mm,md⟩).trans (pow_le_pow_left₀
      (compactDivisorMass_nonneg _) (hτ _ mm (by omega)) _)) (by positivity)
  have low (T) (hT : T∈ L D.val) : T.Monic ∧ 2*T.natDegree ≤ R :=
    ⟨(hL _ _ hT).1,(Nat.mul_le_mul_left _ (hL _ _ hT).2).trans hshort⟩
  exact (le_abs_self _).trans (axisTwo_actual_pair_bound j₀ hinj β L ξ s D u c F Fmem Fne
    hh hn (by omega) hp prime hm hk spec hsum hR hv
    (by have := (hS b hb).2; omega) hG₀ hpoly (by omega) low hG hW)

end
end SuperPolyChar2.Part64

end Part64AxisTwoScheduled

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoOffdiagEventual. See entry for licenses and changes.
section Part64AxisTwoOffdiagEventual
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite63x17 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite63x18 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_offdiag_eventually (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hJ : 0 < J) (C B : ℕ) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ N : ℕ in atTop,∃ v : ℕ,J*v ≤ N ∧
      ∀ (S : Finset ℕ) (e d a r k m z : ℕ) (ρ : Fin J → ℕ),
        (∀ b∈ S,2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2) →
        e+d+a=N → r+2*m=a+1 → r+a=2*k+1 → 16*N/J ≤ r →
        Function.Injective ρ → (∑ i,ρ i)=e+r+v →
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) →
        (z:ℝ)+1 ≤ η*N →
        (∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+1) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈ L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈ L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨R₀,hr₀,N₀,hN₀⟩ := compact_axis_pair_params hJ
  have qN : 2 ≤ qK K := Fintype.one_lt_card
  have q1 : (1:ℝ) < qK K := by exact_mod_cast qN
  have q0 := zero_lt_one.trans q1
  obtain ⟨η,hη,hηR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) q1 hr₀ J C B
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hη
  obtain ⟨N₁,hN₁⟩ := habs A hA
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,eventually_ge_atTop 4] with N n₀ n₁ n₄
  obtain ⟨v,R,G₀,hJv,hR,hv,_,hRG,hpoly,hG,hb,large⟩ := hN₀ N n₀ _ qN
  refine ⟨v,hJv,?_⟩
  intro S e d a r k m z ρ hS hn hm hk hr hinj hsum hρ hz
  have spec (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2;omega,(large r e _ hr (hρ i).2.1).2⟩
  refine ⟨spec,?_⟩
  intro H β L ξ hh hβ hL hξ
  have hshort : 2*z ≤ R := by
    have hRG' : (N:ℝ) ≤ (R₀:ℝ)*G₀ := by exact_mod_cast hRG
    have hg : (2:ℝ)*z ≤ G₀ := by
      calc
        (2:ℝ)*z ≤ 2*η*N := by linarith only [hz]
        _ ≤ 2*η*((R₀:ℝ)*G₀) := mul_le_mul_of_nonneg_left hRG' (by positivity)
        _ ≤ _ := by rw [←mul_assoc];exact mul_le_of_le_one_left (by positivity) hηR
    have hh' : 2*z ≤ G₀ := by exact_mod_cast hg
    omega
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(η*(N:ℝ)) := by
    rw [←Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le q1.le hz
  exact (axisTwo_scheduled_offdiag ⟨0,hJ⟩ hinj S hS hh n₄ hn hm hk hr hρ hsum hR hv hpoly hG hb large
    β L ξ hβ hL hξ (mul_pos hA (Real.rpow_pos_of_pos q0 _)) hcard (hτ N) hshort).trans
      (hN₁ N n₁ G₀ hRG)

end
end SuperPolyChar2.Part64

end Part64AxisTwoOffdiagEventual

