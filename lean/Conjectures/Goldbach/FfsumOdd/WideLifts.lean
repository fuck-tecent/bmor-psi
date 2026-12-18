import Conjectures.Goldbach.FfsumOdd.WideRange
import Conjectures.Goldbach.FfsumOdd.Erase
import Conjectures.Goldbach.FfsumOdd.WideMix

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The finite coordinate of a Wronskian is the input coordinate
multiplied by a fixed unit. Its preimages in any prescribed box
therefore remain in the same finite coordinate.
-/

variable {B M A K I : Poly} {h j a d N D W P : ℕ}

def outputKey (B : Poly) (z : AdjoinRoot B) := -AdjoinRoot.mk B (derivative B)*z

theorem output_mk (B A : Poly) :
    AdjoinRoot.mk B (wronskian B A) = outputKey B (AdjoinRoot.mk B A) := by
  unfold outputKey wronskian Polynomial.wronskian
  rw [map_sub,map_mul,map_mul,AdjoinRoot.mk_eq_zero.mpr dvd_rfl,zero_mul,zero_sub,neg_mul]

theorem output_unit (hs : Squarefree B) :
    IsUnit (-AdjoinRoot.mk B (derivative B)) :=
  ((GoldbachDesk.Hayes.coprimeIffResidueUnit B _).mp
    (PerfectField.separable_iff_squarefree.mpr hs)).neg

theorem output_inj (hs : Squarefree B) : Function.Injective (outputKey B) := by
  obtain ⟨c,hc⟩ := output_unit hs
  intro z z' he
  unfold outputKey at he
  rw [← hc] at he
  exact c.mul_right_inj.mp he

theorem Center.of_wronskian (hb : B.Monic) (hs : Squarefree B)
    (hd : 𝓹 ∣ d) (hn : 2*B.natDegree+d=N) (ha : monicAt (B.natDegree+d+1) A)
    (hc : IsCoprime B A) : Center B N (wronskian B A) := by
  refine ⟨hn ▸ diff_monic hb ha hd,cartier_wronskian _ _,?_⟩
  rw [GoldbachDesk.Hayes.coprimeIffResidueUnit,output_mk,outputKey]
  exact (output_unit hs).mul ((GoldbachDesk.Hayes.coprimeIffResidueUnit B A).mp hc)

theorem product_digits (hb : B.Monic) (hm : M.Monic)
    (hd : j+(B^2*M^𝓹).natDegree+D=N)
    (hk : K ∈ products B M (wronskian B A) N j a) :
    Digits (M^𝓹) (2*B.natDegree+D) (K-wronskian B A) ∧ cartier (polar B*K)=0 ∧
      AdjoinRoot.mk B K = outputKey B (AdjoinRoot.mk B A) := by
  obtain ⟨_,hg,hc⟩ := mem_filter.mp (mem_filter.mp hk).1
  rw [show N-j-(B^2*M^𝓹).natDegree=D by omega] at hg
  have hh : B^2*M^𝓹 ∣ K-wronskian B A := hg.1
  refine ⟨⟨(dvd_mul_left _ _).trans hh,?_⟩,hc,?_⟩
  · have h := hg.2
    rw [natDegree_mul (hb.pow 2).ne_zero (hm.pow _).ne_zero,natDegree_pow,add_comm
      (2*B.natDegree),add_assoc] at h
    exact h
  rw [← output_mk,AdjoinRoot.mk_eq_mk]
  exact (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _).trans hh

theorem products_lift (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hd : j+(B^2*M^𝓹).natDegree+D=N)
    (hh : j+(M^𝓹).natDegree+(B.natDegree+D+1)=h)
    {u : BoxData (M^𝓹) j} (ha : A ∈ box h u) (a : ℕ) :
    (products B M (wronskian B A) N j a).card * 𝓺^(D/𝓹+1) ≤
      partCount B B a h u (AdjoinRoot.mk B A) := by
  have ht (K) (hk : K ∈ products B M (wronskian B A) N j a) :=
    product_digits hb hm hd hk
  have he := affine_count (A := A) (d := D) hb hs hm.ne_zero
    (products B M (wronskian B A) N j a) fun K hk => ⟨(ht K hk).1,(ht K hk).2.1⟩
  rw [← he,partCount,partBox,filter_filter]
  have hb' := box_translate (hm.pow _) (by omega) ha
    (fun Y => AdjoinRoot.mk B Y = AdjoinRoot.mk B A ∧ regularSample B a (wronskian B Y))
  rw [show h-j-(M^𝓹).natDegree=B.natDegree+D+1 by omega] at hb'
  refine le_trans ?_ (hb'.le.trans_eq ?_)
  swap
  · apply congrArg Finset.card
    ext X
    simp only [mem_filter]
  apply card_le_card
  intro g hg
  obtain ⟨hg,hk⟩ := mem_filter.mp hg
  simp only [mem_filter]
  refine ⟨hg,?_,(mem_filter.mp hk).2⟩
  apply output_inj hs
  rw [← output_mk]
  exact (ht _ hk).2.2


def enoughAt (B M : Poly) (N j a D W P : ℕ) (z : (AdjoinRoot B)ˣ) :=
  outputKey B z.val ∉ insufficient B M N j a D (D/𝓹) W P

theorem part_floor (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hc : IsCoprime B (M^𝓹)) (hn : 2*B.natDegree+d=N)
    (hd : 𝓹 ∣ d) (hl : j+(M^𝓹).natDegree+D=d) (hh : h=B.natDegree+d+1)
    (u : BoxData (M^𝓹) j) (z : (AdjoinRoot B)ˣ)
    (hz : enoughAt B M N j a D W P z) :
    W*𝓺^(D+1) ≤ P*partCount B B a h u z.val := by
  have ht : j+(M^𝓹).natDegree+B.natDegree ≤ h := by omega
  have hp : 0 < (partBox B u z.val h).card := by
    rw [partBox_card hb (hm.pow _) hc ht]
    positivity
  obtain ⟨A,hA⟩ := card_pos.mp hp
  obtain ⟨ha,_,he⟩ := mem_partBox.mp hA
  have hcA := (GoldbachDesk.Hayes.coprimeIffResidueUnit B A).mpr (he.symm ▸ z.isUnit)
  have hK := Center.of_wronskian hb hs hd hn (hh ▸ ha) hcA
  have h₀ := sufficient hK (show AdjoinRoot.mk B (wronskian B A) ∉
      insufficient B M N j a D (D/𝓹) W P by rw [output_mk,he];exact hz)
  have hn' : j+(B^2*M^𝓹).natDegree+D=N := by
    rw [natDegree_mul (hb.pow _).ne_zero (hm.pow _).ne_zero,natDegree_pow]
    omega
  have h₁ := products_lift hb hs hm hn' (by omega : j+(M^𝓹).natDegree+(B.natDegree+D+1)=h)
    (mem_filter.mp hA).1 a
  rw [he] at h₁
  refine le_trans ?_ (Nat.mul_le_mul_left _ h₁)
  rw [← mul_assoc]
  have he' : D+1 = (D-D/𝓹)+(D/𝓹+1) := by have := Nat.div_le_self D 𝓹;omega
  conv_lhs => rw [he',pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ h₀

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Pass from fixed residues at E P to a density of regular samples
over a residue at E. The loss is the number of exceptional lifts
among the units at the new prime P.
-/

open FqMonicThree.Jet FqMonicThree.RayApprox

variable {E P B M I : Poly} {j a h N D W H s d : ℕ}

def liftSet (P : Poly) [Fintype (AdjoinRoot (E*P))ˣ] (x : (AdjoinRoot E)ˣ) :=
  univ.filter fun z : (AdjoinRoot (E*P))ˣ => factorUnit (dvd_mul_right E P) z = x

theorem lift_count [Fintype (AdjoinRoot (E*P))ˣ] (hp : P.Monic)
    (hc : IsCoprime E P) (x : (AdjoinRoot E)ˣ) :
    (liftSet P x).card = phi P := by
  let _ := residueUnitsFintype P hp
  rw [phi,Nat.card_eq_fintype_card,← card_univ]
  apply card_bij (fun z _ => factorUnit (dvd_mul_left P E) z)
  · exact fun z _ => mem_univ _
  · intro z hz z' hz' he
    have h := (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
    obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective z.val
    obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective z'.val
    apply Units.ext
    rw [← hf,← hg,AdjoinRoot.mk_eq_mk]
    apply hc.mul_dvd
    · rw [← AdjoinRoot.mk_eq_mk,← factor_eval (dvd_mul_right E P) z hf,
        ← factor_eval (dvd_mul_right E P) z' hg,h]
    · rw [← AdjoinRoot.mk_eq_mk,← factor_eval (dvd_mul_left P E) z hf,
        ← factor_eval (dvd_mul_left P E) z' hg,he]
  · intro y _
    obtain ⟨z,hz⟩ := split_onto hc 0 (x,y,1)
    exact ⟨z.1,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hz⟩,
      congrArg (fun v => v.2.1) hz⟩

variable [Fintype (AdjoinRoot (E*P))ˣ]

def lost (P M : Poly) [Fintype (AdjoinRoot (E*P))ˣ] (N j a D W H : ℕ) (x : (AdjoinRoot E)ˣ) :=
  ((liftSet P x).filter fun z => ¬enoughAt (E*P) M N j a D W H z).card

theorem lost_le (hc : IsCoprime E P) (hp : P ∈ primes s)
    (M : Poly) (N j a D W H : ℕ) (x : (AdjoinRoot E)ˣ) :
    lost P M N j a D W H x ≤ 𝓺^s := by
  obtain ⟨hm,hi,he⟩ := mem_primes.mp hp
  refine (card_filter_le _ _).trans ?_
  rw [lift_count hm hc,phi_prime hm hi,he]
  exact Nat.sub_le _ _

theorem lost_sum [Fintype (AdjoinRoot E)ˣ] (hs : Squarefree (E*P))
    (M : Poly) (N j a D W H : ℕ) :
    (∑ x : (AdjoinRoot E)ˣ, lost P M N j a D W H x) ≤
      (insufficient (E*P) M N j a D (D/𝓹) W H).card := by
  let S := univ.filter fun z : (AdjoinRoot (E*P))ˣ => ¬enoughAt (E*P) M N j a D W H z
  trans S.card
  · conv_rhs =>
      rw [card_eq_sum_card_fiberwise (show Set.MapsTo (factorUnit (dvd_mul_right E P))
        ↑S ↑(univ : Finset (AdjoinRoot E)ˣ) from fun _ _ => mem_univ _)]
    refine sum_le_sum fun x _ => card_le_card ?_
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hz).2⟩
  apply card_le_card_of_injOn (fun z => outputKey (E*P) z.val)
  · intro z hz
    exact not_not.mp (mem_filter.mp hz).2
  exact fun _ _ _ _ h => Units.ext (output_inj hs h)

theorem parts_le (B E : Poly) (hd : E ∣ B)
    (z : (AdjoinRoot E)ˣ) (a h : ℕ) (u : BoxData I j)
    (T : Finset (AdjoinRoot B)ˣ) (ht : ∀ w ∈ T, factorUnit hd w = z) :
    (∑ w ∈ T, partCount B B a h u w.val) ≤ partCount B E a h u z.val := by
  let S := (partBox E u z.val h).filter fun Y => regularSample B a (wronskian B Y)
  let F (w : (AdjoinRoot B)ˣ) := (partBox B u w.val h).filter fun Y => regularSample B a (wronskian B Y)
  have hh : (T : Set (AdjoinRoot B)ˣ).PairwiseDisjoint F := by
    intro w _ v _ hn
    rw [Function.onFun,disjoint_left]
    intro Y hy hz
    exact hn (Units.ext (((mem_partBox.mp (mem_filter.mp hy).1).2.2).symm.trans
      (mem_partBox.mp (mem_filter.mp hz).1).2.2))
  change (∑ w ∈ T, (F w).card) ≤ S.card
  rw [← card_biUnion hh]
  apply card_le_card
  intro Y hy
  obtain ⟨w,hw,hY⟩ := mem_biUnion.mp hy
  obtain ⟨hy,hh⟩ := mem_filter.mp hY
  obtain ⟨hm,he,hf⟩ := mem_partBox.mp hy
  exact mem_filter.mpr ⟨mem_partBox.mpr ⟨hm,he,by rw [← factor_eval hd w hf,ht w hw]⟩,hh⟩


theorem lift_floor (hb : (E*P).Monic) (hs : Squarefree (E*P)) (hm : M.Monic)
    (hc : IsCoprime (E*P) (M^𝓹)) (hn : 2*(E*P).natDegree+d=N)
    (hd : 𝓹 ∣ d) (hl : j+(M^𝓹).natDegree+D=d) (hh : h=(E*P).natDegree+d+1)
    (hp : P ∈ primes s) (he : IsCoprime E P) (u : BoxData (M^𝓹) j)
    (x : (AdjoinRoot E)ˣ) (a W H : ℕ) :
    W*𝓺^(D+1)*𝓺^s ≤ H*partCount (E*P) E a h u x.val +
      W*𝓺^(D+1)*(1+lost P M N j a D W H x) := by
  let T := (liftSet P x).filter (enoughAt (E*P) M N j a D W H)
  have hv (z) (hz : z ∈ T) := part_floor hb hs hm hc hn hd hl hh u z (mem_filter.mp hz).2
  have hh' := sum_le_sum hv
  rw [sum_const,smul_eq_mul,← mul_sum,mul_comm T.card] at hh'
  have hg := hh'.trans (Nat.mul_le_mul_left _ (parts_le (E*P) E (dvd_mul_right _ _) x a h u T
    (fun w hw => (mem_filter.mp (mem_filter.mp hw).1).2)))
  have ht : T.card+lost P M N j a D W H x=(liftSet P x).card :=
    card_filter_add_card_filter_not (s := liftSet P x) (enoughAt (E*P) M N j a D W H)
  obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
  rw [lift_count h₁ he,phi_prime h₁ h₂,h₃] at ht
  have h₀ : 0 < 𝓺^s := by positivity
  conv_lhs => rw [show 𝓺^s=T.card+(1+lost P M N j a D W H x) by omega,mul_add]
  exact Nat.add_le_add_right hg _

def missing (P M : Poly) [Fintype (AdjoinRoot (E*P))ˣ]
    (N j a D W H : ℕ) (z : DoubleRay E (M^𝓹) j) :=
  lost P M N j a D W H z.1

theorem missing_sum [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot (M^𝓹))ˣ]
    (hs : Squarefree (E*P)) (hm : M.Monic) (N j a D W H : ℕ) :
    (∑ x : DoubleRay E (M^𝓹) j, missing P M N j a D W H x) ≤
      𝓺^(j+(M^𝓹).natDegree) *
        (insufficient (E*P) M N j a D (D/𝓹) W H).card := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [missing]
  rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_prod,
    cardinalAt,Nat.card_eq_fintype_card (α := 𝓚),order_card,pow_add,mul_comm (𝓺^j)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (phi_le (hm.pow _))) (lost_sum hs M N j a D W H)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The mixing loss only needs the smaller of the available multiplier
length and the difference of the two exterior degrees.
-/

open FqMonicThree.Jet FqMonicThree.RayApprox

variable {E I P B M : Poly} {j u v s r y U R W L C F T H : ℕ}

theorem units_floor [Fintype (AdjoinRoot E)ˣ] (he : monicAt v E)
    (hr : rough y E) (hy : y ≤ v) (hv : 2*v ≤ 𝓺^y) :
    𝓺^v ≤ 2 * Fintype.card (AdjoinRoot E)ˣ := by
  have hm := nonunit_bound he.1 hr (show monics v ⊆ monics v from Subset.rfl)
  have hn := card_filter_add_card_filter_not (s := monics v) (IsCoprime E)
  have hi : ((monics v).filter (IsCoprime E)).card ≤ Fintype.card (AdjoinRoot E)ˣ := by
    rw [← card_univ]
    exact card_le_card_of_injOn (rowSeed E 1) (fun _ _ => mem_univ _)
      (rowSeed_inj 1 he.2.ge)
  rw [he.2] at hm
  rw [card_monics] at hn
  have h := Nat.mul_le_mul_right (𝓺^(v-y)) hv
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hy] at h
  omega

theorem group_floor [Fintype (AdjoinRoot E)ˣ]
    [Fintype ((AdjoinRoot I)ˣ × unitsAt (𝓚) j)]
    (he : monicAt v E) (hr : rough y E) (hy : y ≤ v) (hv : 2*v ≤ 𝓺^y) :
    𝓺^v ≤ 2*Fintype.card (DoubleRay E I j) := by
  rw [Fintype.card_prod]
  exact (units_floor he hr hy hv).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
    Fintype.card_pos))

theorem thin_numeric (hu : 2 ≤ U) (hv : u ≤ v)
    (hl : L ≤ 𝓺^u) (hf : 𝓺^v ≤ 2*F)
    (hc : C ≤ 𝓺^U) (hr : 𝓺^r ≤ 𝓺^(2*U)*R)
    (hw : W ≤ 𝓺^U*T)
    (h : 8*W ≤ 𝓺^s*F → L*(𝓺^s*R^2) ≤ 64*C*𝓺^r*W) :
    L*𝓺^(s+min (v-u) r) ≤ 𝓺^(8*U)*T := by
  have h64 : 64 ≤ 𝓺^(2*U) :=
    (by decide : 64 ≤ 3^4).trans ((Nat.pow_le_pow_left order_ge 4).trans
      (Nat.pow_le_pow_right order_pos (by omega)))
  rcases le_or_gt (8*W) (𝓺^s*F) with ha|ha
  · have h₁ := Nat.mul_le_mul_left (L*𝓺^s) (Nat.pow_le_pow_left hr 2)
    rw [mul_pow,mul_left_comm (L*𝓺^s),mul_assoc L (𝓺^s) (R^2)] at h₁
    have h₂ : L*𝓺^(s+r)*𝓺^r ≤ 𝓺^(8*U)*T*𝓺^r := by
      rw [pow_add 𝓺 s,← mul_assoc L,mul_assoc (L*𝓺^s),← sq]
      refine h₁.trans ((Nat.mul_le_mul_left _ (h ha)).trans ?_)
      calc
        _ ≤ (𝓺^(2*U))^2 * (𝓺^(2*U)*𝓺^U*𝓺^r*(𝓺^U*T)) := by gcongr
        _ = 𝓺^(8*U)*T*𝓺^r := by
          rw [show 8*U = (2*U*2)+(2*U)+U+U by omega]
          simp only [pow_add,pow_mul]
          ring
    exact (Nat.mul_le_mul_left L (Nat.pow_le_pow_right order_pos
      (Nat.add_le_add_left (min_le_right (v-u) r) s))).trans
        (Nat.le_of_mul_le_mul_right h₂ (by positivity))
  · calc
      _ ≤ 𝓺^u*𝓺^(s+(v-u)) := Nat.mul_le_mul hl (Nat.pow_le_pow_right order_pos
        (Nat.add_le_add_left (min_le_left _ _) _))
      _ = 𝓺^s*𝓺^v := by rw [← pow_add,← pow_add,show u+(s+(v-u))=s+v by omega]
      _ ≤ 𝓺^s*(2*F) := Nat.mul_le_mul_left _ hf
      _ = 2*(𝓺^s*F) := by ring
      _ ≤ 2*(8*(𝓺^U*T)) := Nat.mul_le_mul_left _ (ha.le.trans (Nat.mul_le_mul_left _ hw))
      _ = 16*𝓺^U*T := by ring
      _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (show 16 ≤ 𝓺^(2*U) by omega)).trans ?_)
        rw [← pow_add]
        exact Nat.pow_le_pow_right order_pos (by omega)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Transfer the total count of bad residue classes to one exterior
degree, with all the auxiliary digits kept fixed.
-/

open FqMonicThree.Jet FqMonicThree.RayApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {E M P : Poly} {j a h N d k H U y u v s r : ℕ}

theorem wide_thin_bound (F : Poly) (he : monicAt v E) (hr : rough y E)
    (hy : y ≤ v) (hv : 2*v ≤ 𝓺^y) (hm : M.Monic) (hp : P ∈ primes s)
    (hs : Squarefree (E*P)) (he' : IsCoprime E P) (hc : IsCoprime (E*P) (M^𝓹))
    (hn : 2*(v+s)+d=N) (hd : 𝓹 ∣ d) (hl : j+(M^𝓹).natDegree+k=d)
    (hh : h+r=(v+s)+d+1) (ho : u ≤ v) (h₀ : 2 ≤ U)
    (hj : j+(M^𝓹).natDegree ≤ U) (hV : 4 ≤ 𝓺^s)
    (h₁ : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (h₂ : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^𝓹) →
      IsCoprime (slotProduct x) ((E*P)*M^𝓹))
    (h₃ : ∀ i, 0 < D i) (h₄ : (∑ i, D i) = r)
    (h₅ : j+(v+s)+(M^𝓹).natDegree+(𝓹-1)*r ≤ h)
    (hR : 𝓺^r ≤ 𝓺^(2*U)*(unitSlots D (E*M^𝓹)).card)
    (hC : (v+(M^𝓹).natDegree+j+2)^(2*Fintype.card ι) ≤ 𝓺^U)
    (b : BoxData (M^𝓹) j) :
    (thin (E*P) E F D a h H U u b).card * 𝓺^(s+min (v-u) r) ≤
      𝓺^(8*U)*(insufficient (E*P) M N j a k (k/𝓹) U H).card := by
  obtain ⟨hm',-,heq⟩ := mem_primes.mp hp
  have hb := monicAt_mul he (show monicAt s P from ⟨hm',heq⟩)
  let _ := residueUnitsFintype E he.1
  let _ := residueUnitsFintype (M^𝓹) (hm.pow _)
  let _ := residueUnitsFintype (E*P) hb.1
  have hi := (IsCoprime.mul_left_iff.mp hc).1
  have hL : (thin (E*P) E F D a h H U u b).card ≤ 𝓺^u := by
    rw [← card_monics]
    exact (card_filter_le _ _).trans (card_filter_le _ _)
  have hW := (missing_sum hs hm N j a k U H).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right order_pos hj))
  rw [← he.2,← natDegree_mul he.1.ne_zero (hm.pow 𝓹).ne_zero] at hC
  refine thin_numeric h₀ ho hL (group_floor (I := M^𝓹) (j := j) he hr hy hv) hC hR hW fun ha => ?_
  have h₆ := few_large_scores (he.1.mul (hm.pow 𝓹)) (splitRay E (M^𝓹) j) (split_onto hi j)
    D h₃ (by positivity : 0 < 𝓺^s) (missing P M N j a k U H)
    (fun z => lost_le he' hp M N j a k U H z.1) ha
  rw [h₄] at h₆
  refine le_trans (Nat.mul_le_mul_right _ ?_) h₆
  apply card_le_card_of_injOn (fun J => rootRay E (M^𝓹) j (rowSeed E F J))
  · intro J hJ
    have hlt := (mem_filter.mp hJ).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    refine scarce_implies_large (U := U*𝓺^(k+1)) (H := H) hV D _
      (sampleScore (E*P) a (h+r) b) _ (fun z => lift_floor hb.1 hs hm hc
        (by rw [hb.2,hn]) hd hl (by rw [hb.2,hh]) hp he' (applyDigits z.2 b) z.1 a U H) _ ?_
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (multi_score hb.1 hm (dvd_mul_right E P)
      h₁ h₂ h₄ (by rw [hb.2]; exact h₅) (rowSeed E F J) b a)) ?_
    have he₀ : 𝓺^(k+1)*𝓺^s = 𝓺^(h-j-(M^𝓹).natDegree-E.natDegree)*𝓺^r := by
      rw [he.2,← pow_add,← pow_add]
      congr 1
      omega
    rw [mul_assoc U,he₀]
    convert Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 𝓺^r) using 1 <;> ring
  · intro J hJ K hK he''
    exact rowSeed_inj F (ho.trans he.2.ge) (mem_filter.mp hJ).1 (mem_filter.mp hK).1
      (congrArg Prod.fst he'')

end
end OddGoldbach.Critical.Wide

end
