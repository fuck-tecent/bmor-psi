import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Estimates
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D S : RingT} {d : I → ℕ} {M c n : ℕ}
    {a b k Xn Tn : ℕ} {f : Site I G D → K} {v : XCore I G.natDegree D → K}

lemma single_rep (hm : G.Monic) (he : 0 < G.natDegree) (hd : Mono D)
    (hc : 0 < c) (hG : GoodPoly c (c*G.natDegree) G) (a b : ℕ)
    {i : I} (hi : d i < n) {p : BiPoly} (hx : p.natDegree ≤ Xn) (ht : Height p Tn) :
    ∃ f, Rep G D a b f (Pi.single i p) ∧ Cut (stdDeg d G.natDegree D) (n+(Tn+c*Xn)+a+b) f := by
  obtain ⟨f,hf⟩ := rep_poly hm he hd hG a b i p
  refine ⟨f,hf,hf.width hm hd hc hG (fun j => ?_)⟩
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact ⟨fun hn => (hi.not_ge hn).elim,hx,ht⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨fun _ => rfl,by simp,Height.zero _⟩

lemma low_rep (hm : G.Monic) (he : 1 < G.natDegree) (hd : Mono D)
    (hc : 0 < c) (hG : GoodPoly c (c*G.natDegree) G) (b : ℕ)
    {i : I} (hi : d i < n) {p : BiPoly} (hx : p.natDegree ≤ Xn) (ht : Height p Tn)
    (hp : p.natDegree+1 < G.natDegree) :
    ∃ v : XCore I G.natDegree D → K, Rep G D 0 b (embed v) (Pi.single i p) ∧
      Cut (xDeg d G.natDegree D) (n+(Tn+c*Xn)+0+b) v := by
  obtain ⟨f,hf,hf'⟩ := single_rep hm (by omega) hd hc hG 0 b hi hx ht
  refine ⟨restrictRow f,?_,hf'.restrict⟩
  have hh : embed (restrictRow f) = f := by
    apply hf.to_embed hm hd hG (T:=Tn)
    intro j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact ⟨hp,ht⟩
    · rw [Pi.single_eq_of_ne h]
      exact ⟨by simp [he],Height.zero _⟩
  rwa [hh]

lemma kov_single (G : BiPoly) (a : ℕ) (i : I) (q : BiPoly) :
    (fun j => kov G a ((Pi.single i q : I → BiPoly) j)) = Pi.single i (kov G a q) := by
  funext j
  by_cases h : j = i <;> simp [h,kov]

lemma atom_residual (hm : G.Monic) (he : 0 < G.natDegree) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) {z : Site I G D} (hz : ready a b z)
    {q w : BiPoly} {u : RingT} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ j, ‖(D^k-S^a*u).coeff j‖ ≤ R)
    (h : C (S^a) * term G D a b z = kov G a q + G^a*w)
    (hf : Rep G D a (b+k) f (Pi.single z.1.1.1.1 (G*(C u*q))))
    (hv : Rep G D 0 (b+k) (embed v) (Pi.single z.1.1.1.1 (C u*w))) :
    Small R (Pi.single z 1 - (standardDX G he hd f + embed v)) := by
  have hy := (Rep.atom (G:=G) z hz).raiseT k
  rw [single_prod] at hy
  have hh := (hy.raiseX 1).sub
    ((hf.standardDX he hd hm hG).add (by
      have e := hv.raiseX (a+1)
      rw [zero_add] at e
      exact e))
  simp only [single_prod,pow_one,kov_single,single_add,single_sub] at hh
  have hs : G * (C (D^k) * term G D a b z) -
      (kov G (a+1) (G*(C u*q)) + G^(a+1)*(C u*w)) =
      C (D^k-S^a*u)*(G*term G D a b z) := by
    rw [kov_advance,kov_const,map_sub,map_mul C,sub_mul,pow_succ]
    linear_combination (G*C u)*h
  rw [hs] at hh
  refine hh.recover hm hd hG hR (fun i x t => ?_)
  by_cases hi : i = z.1.1.1.1
  · subst i
    rw [Pi.single_eq_same,coeff_C_mul]
    have hn := (hG.mul (term_good hG hd a b z)).norm x
    have hh' := bounded_mul (L:=R) (M:=1) hu hn t
    rwa [mul_one] at hh'
  · simpa only [Pi.single_eq_of_ne hi,coeff_zero,norm_zero] using hR

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter FullMoment.Forms
open scoped Classical
noncomputable section
variable {I ι : Type} {G : BiPoly} {D S : RingT} {d : I → ℕ} {c : ℕ}

lemma columns_X (hm : G.Monic) (he : 1 < G.natDegree) (hd : Mono D) (hc : 0 < c)
    (hG : GoodPoly c (c*G.natDegree) G) (hsep : CompatibleDen G D) :
    XColumns d (show 0 < G.natDegree by omega) hd := by
  obtain ⟨S,A,H,hS,_,hden⟩ := hsep
  obtain ⟨M,hv⟩ := division_exists hm he hS
  let B := heightCost G D c M
  let T := M + 2*H + B
  let E := 2 * G.natDegree
  let L := 3 + (T + c*E) + 2*A
  refine ⟨L,by unfold L; omega,fun n z hz => ?_⟩
  obtain ⟨hr,ha,_,_,hi⟩ := atom_ready hz
  obtain ⟨q,w,hp,hq,hw,hq',hw'⟩ := atom_solve hm hd hG hv hz
  obtain ⟨u,hu,_,hs⟩ := hden (orderAt z) n
  let k := A*(orderAt z+n)
  have hn : 0 < n := by omega
  have h1 := Nat.le_mul_of_pos_right G.natDegree hn
  have h2 := Nat.le_mul_of_pos_right M hn
  have hk : k ≤ 2*A*n := by
    calc
      k ≤ A*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 : u.natDegree ≤ 2*H*n := by
    calc
      _ ≤ H*(2*n) := hu.trans (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hl : n+(T*n+c*(E*n))+orderAt z+(n+k) ≤ L*n := by
    unfold L
    conv_rhs => rw [Nat.add_mul, Nat.add_mul 3, Nat.add_mul T, Nat.mul_assoc c]
    omega
  have hu' := Height.const _ h3
  have hwx : (C u*w).natDegree ≤ E*n := by
    unfold E
    rw [Nat.mul_assoc]
    exact (natDegree_C_mul_le _ _).trans (by omega)
  have hqx : (G*(C u*q)).natDegree ≤ E*n := by
    have := natDegree_C_mul_le u q
    unfold E
    rw [Nat.mul_assoc]
    exact natDegree_mul_le.trans (by omega)
  have hqt : Height (G*(C u*q)) (T*n) := by
    refine (hv.hG.mul (hu'.mul hq')).mono ?_
    unfold T B
    rw [Nat.add_mul,Nat.add_mul M]
    omega
  have hwt : Height (C u*w) (T*n) := by
    refine (hu'.mul hw').mono ?_
    unfold T B
    rw [Nat.add_mul,Nat.add_mul M]
    omega
  obtain ⟨f,hf,hf'⟩ := single_rep hm (by omega) hd hc hG (orderAt z) (n+k) hi hqx hqt
  obtain ⟨v,hv,hv'⟩ := low_rep hm he hd hc hG (n+k) hi hwx hwt
    (by have := natDegree_C_mul_le u w; omega)
  refine ⟨f,v,hf'.mono hl,hv'.mono (by omega),?_⟩
  exact atom_residual hm (by omega) hd hG hr (by positivity) hs hp hf hv

theorem exact_X [Fintype ι] {u : ι → FullMoment.Poly} (hu : Function.Injective u)
    (he : 1 < G.natDegree) (hd : Mono D) (hc : 0 < c)
    (hG : GoodPoly c (c*G.natDegree) G) (hGu : G = biRoots (liftUni ∘ u))
    (hsep : CompatibleDen G D) (h : Tendsto d cofinite atTop) :
    ExactX d G (by omega) hd := by
  have hm : G.Monic := hGu.symm ▸ roots_monic (liftUni ∘ u)
  exact exactX_of_windows _ hd hG h (control_X hu he hG hGu hd h)
    (columns_X hm he hd hc hG hsep)

end
end FullMoment.Window

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} (d : I → ℕ) {D : Polynomial K} {P : BiPoly} {c N e : ℕ} {π : K}

lemma band_plainLower (D : Polynomial K) : BandOp (uvDeg d D) (plainLower D) :=
  BandOp.branch (d := uvDeg d D) (fun z => z.1.2.val+1 < D.natDegree)
    (fun z h => ((z.1.1,⟨z.1.2.val+1,h⟩),z.2))
    (fun z => ((z.1.2.val+1:ℕ):K)) 1
    (fun _ => IsUltrametricDist.norm_natCast_le_one K _)
    (by intro z h; simp only [uvDeg,laurentDeg,frontDeg]; omega)

lemma band_plainUnshift (D : Polynomial K) : BandOp (uvDeg d D) (plainUnshift D) := by
  have ht := BandOp.coord (d := uvDeg d D) (fun z => (z.1,z.2+1)) (fun _ => 1) 1
    (by simp) (by intro z; simp only [uvDeg,laurentDeg]; omega)
  simpa [plainUnshift] using! ht

lemma band_plainLog (D : Polynomial K) : BandOp (uvDeg d D) (plainLog D) :=
  BandOp.coord (d := uvDeg d D) id (fun z => (z.2:K)) 0
    (fun _ => IsUltrametricDist.norm_intCast_le_one K _) (by intro z; simp)

lemma deriv_norm {A : Polynomial K} (hA : ∀ n, ‖A.coeff n‖ ≤ 1) (n : ℕ) :
    ‖(derivative A).coeff n‖ ≤ 1 := by
  rw [coeff_derivative,norm_mul,← Nat.cast_add_one]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one K _)).trans (hA _)

lemma band_plainT (hd : Mono D) : BandOp (uvDeg d D) (plainT hd) :=
  (band_plainLower d D).plus ((band_plainUnshift d D).comp
    ((band_plainPoly d hd (deriv_norm hd.norm)).comp (band_plainLog d D)))

lemma band_standardDT (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c N P) :
    BandOp (stdDeg d P.natDegree D) (standardDT P he hd) :=
  (band_plainT (outDeg d P.natDegree) hd).plus ((band_stdBiAct d he hd hP
    (A := dt P) (fun x => deriv_norm (hP.norm x))).comp (band_stdLog d P.natDegree D))

lemma band_stdHPrev (e : ℕ) (D : Polynomial K) (M : ℕ) :
    BandOp (stdDeg (lineDeg d) e D) (stdHPrev M) := by
  have ht := BandOp.branch (d := stdDeg (lineDeg d) e D) (fun z => z.1.1.1.1.2 ≠ 0)
    (fun z _ => (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2),z.1.2),z.2+M))
    (fun _ => 1) (M+1) (by simp) (by
      intro z h
      simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg,lineDeg]
      omega)
  convert ht using 1
  funext q z
  by_cases h : z.1.1.1.1.2 = 0 <;> simp [stdHPrev,h]

lemma band_stdHLog (e : ℕ) (D : Polynomial K) (M : ℕ) (hπ : ‖π‖ ≤ 1) :
    BandOp (stdDeg (lineDeg d) e D) (stdHLog π M) :=
  (band_plainLog (outDeg (lineDeg d) e) D).plus ((band_stdHPrev d e D M).scale _ (by
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans hπ))

lemma band_stdHT (e : ℕ) (hd : Mono D) (M : ℕ) (hπ : ‖π‖ ≤ 1) :
    BandOp (stdDeg (lineDeg d) e D) (stdHT π hd M) :=
  (band_plainLower (outDeg (lineDeg d) e) D).plus
    ((band_plainUnshift (outDeg (lineDeg d) e) D).comp
      ((band_plainPoly (outDeg (lineDeg d) e) hd (deriv_norm hd.norm)).comp
        (band_stdHLog d e D M hπ)))

lemma band_standardHDT (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c N P)
    (M : ℕ) (hπ : ‖π‖ ≤ 1) :
    BandOp (stdDeg (lineDeg d) P.natDegree D) (standardHDT π P he hd M) :=
  (band_stdHT d P.natDegree hd M hπ).plus ((band_stdBiAct (lineDeg d) he hd hP
    (A := dt P) (fun x => deriv_norm (hP.norm x))).comp (band_stdLog (lineDeg d) P.natDegree D))

def stdHEuler (q : StdCore (I × ℕ) e D → K) : StdCore (I × ℕ) e D → K :=
  fun z => (z.1.1.1.1.2:K)*q z

def standardHDH (π : K) (M : ℕ) (q : StdCore (I × ℕ) e D → K) : StdCore (I × ℕ) e D → K :=
  stdHEuler q + π • stdHPrev M q

lemma band_standardHDH (e : ℕ) (D : Polynomial K) (M : ℕ) (hπ : ‖π‖ ≤ 1) :
    BandOp (stdDeg (lineDeg d) e D) (standardHDH π M) :=
  (BandOp.coord (d := stdDeg (lineDeg d) e D) id (fun z => (z.1.1.1.1.2:K)) 0
    (fun _ => IsUltrametricDist.norm_natCast_le_one K _) (by intro z; simp)).plus
      ((band_stdHPrev d e D M).scale π hπ)

lemma toStd_reducedH (π : K) (M : ℕ) (q : VTag (Out I e) D → K) :
    toStd e D (reducedH π M q) = standardHDH π M (toStd e D q) := by
  funext z
  by_cases h : z.1.1.1.1.2 = 0 <;>
    simp [standardHDH,stdHEuler,stdHPrev,toStd,stdH,reducedH,slide,h]

lemma standardHDT_eq (π : K) (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (M : ℕ) (q : StdCore (I × ℕ) P.natDegree D → K) :
    standardHDT π P he hd M q = standardDT P he hd q +
      (π * (-(M:K))) • plainUnshift D (plainPoly hd (derivative D) (stdHPrev M q)) := by
  have h := band_plainPoly (outDeg (lineDeg (fun _ : I => 0)) P.natDegree) hd (deriv_norm hd.norm)
  rw [standardHDT,standardDT,stdHT,plainT,stdHLog,h.add,h.smul]
  funext z
  simp only [Pi.add_apply,plainUnshift,Pi.smul_apply]
  abel

end FullMoment.Affine
end
