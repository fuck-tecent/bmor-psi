import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ActionX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Slabs
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {a b c n : ℕ}
variable {f : Site I G D → K} {p : I → BiPoly}

lemma Rep.raiseX (hf : Rep G D a b f p) (k : ℕ) :
    Rep G D (a+k) b f (fun i => G^k*p i) := by
  refine hf.by_atoms (BandOp.identity (fun _ => 0)) (fun p => G^k*p) (mul_add _)
    (fun _ _ => mul_smul_comm ..) (fun z hz => ?_)
  have h : ready (a+k) b z := by unfold ready at *; omega
  have he : G^k * term G D a b z = term G D (a+k) b z := by
    obtain ⟨hx,_⟩ := hz
    rw [term,term,show (z.1.1.2+((a+k:ℕ):ℤ)).toNat =
      (z.1.1.2+(a:ℤ)).toNat+k by omega,pow_add]
    ring
  rw [he]
  exact Rep.atom z h

lemma Rep.raiseT (hf : Rep G D a b f p) (k : ℕ) :
    Rep G D a (b+k) f (fun i => C (D^k)*p i) := by
  refine hf.by_atoms (BandOp.identity (fun _ => 0)) (fun p => C (D^k)*p) (mul_add _)
    (fun _ _ => mul_smul_comm ..) (fun z hz => ?_)
  have h : ready a (b+k) z := by unfold ready at *; omega
  have he : C (D^k) * term G D a b z = term G D a (b+k) z := by
    obtain ⟨_,ht⟩ := hz
    rw [term,term,show (z.2+((b+k:ℕ):ℤ)).toNat =
      (z.2+(b:ℤ)).toNat+k by omega,pow_add]
    simp only [map_mul]
    ring
  rw [he]
  exact Rep.atom z h

lemma rep_poly (hm : G.Monic) (he : 0 < G.natDegree) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) (a b : ℕ) (i : I) (q : BiPoly) :
    ∃ f, Rep G D a b f (Pi.single i q) := by
  let z : Site I G D := ((((i,⟨0,he⟩),-(a:ℤ)),⟨0,hd.pos⟩),-(b:ℤ))
  have hz : ready a b z := by simp [ready,z]
  have hh := (Rep.atom (G:=G) z hz).bi he hd hm hG q
  rw [single_prod,show term G D a b z = 1 by simp [term,z],mul_one] at hh
  exact ⟨_,hh⟩

def extendRow {e : ℕ} (z : XCore I e D) : StdCore I e D :=
  ((((z.1.1.1,⟨z.1.1.2.val,by omega⟩),0),z.1.2),z.2)

def restrictRow {e : ℕ} (f : StdCore I e D → K) : XCore I e D → K :=
  fun z => f (extendRow z)

lemma restrict_embed {e : ℕ} (v : XCore I e D → K) :
    restrictRow (embed (e:=e) v) = v := by
  funext z
  exact dite_eq_left ⟨z.1.1.2.isLt,rfl⟩

lemma Cut.restrict (hf : Cut (stdDeg d G.natDegree D) n f) :
    Cut (xDeg d G.natDegree D) n (restrictRow f) := by
  intro z hz
  apply hf
  simpa [stdDeg,uvDeg,frontDeg,outDeg,laurentDeg,extendRow,xDeg] using hz

lemma Cut.embed {e : ℕ} {v : XCore I e D → K} (hv : Cut (xDeg d e D) n v) :
    Cut (stdDeg d e D) n (Affine.embed v) := by
  intro z hz
  rw [Affine.embed]
  split
  · rename_i h
    apply hv
    simpa [stdDeg,uvDeg,frontDeg,outDeg,laurentDeg,h.2,xDeg] using hz
  · rfl

lemma Cut.rep_embed {v : XCore I G.natDegree D → K}
    (hd : Tendsto d cofinite atTop) (hv : Cut (xDeg d G.natDegree D) n v) :
    ∃ p, Rep G D 0 n (Affine.embed v) p := by
  have ht := tendsto_atTop.mp (tail_std hd G.natDegree D) n
  have hs := eventually_cofinite.mp ht
  let s := hs.toFinset.filter (fun z => z.1.1.2 = 0)
  refine rep_finite s (Affine.embed v) (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    rw [Set.Finite.mem_toFinset] at hz
    change ¬n ≤ stdDeg d G.natDegree D z at hz
    unfold ready
    simp only [stdDeg,uvDeg,frontDeg,outDeg,laurentDeg] at hz
    omega
  · by_cases h : n ≤ stdDeg d G.natDegree D z
    · exact hv.embed z h
    have he : z.1.1.2 ≠ 0 := fun h0 => hz (mem_filter.mpr ⟨hs.mem_toFinset.mpr h,h0⟩)
    simp [Affine.embed,he]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter FullMoment.Forms
open scoped Classical
noncomputable section
variable {I ι : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {a b c n : ℕ}
variable {f : Site I G D → K} {p : I → BiPoly}

lemma Rep.embed_degree {v : XCore I G.natDegree D → K}
    (hv : Rep G D 0 b (embed v) p) (hm : G.Monic) (hd : Mono D)
    (he : 1 < G.natDegree) (hG : GoodPoly c (c*G.natDegree) G)
    (i : I) : (p i).natDegree + 1 < G.natDegree := by
  have h : (p i).natDegree ≤ G.natDegree-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro x hx
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [coeff_zero]
    by_contra hh
    obtain ⟨z,hz,hz'⟩ := hv.origin hh
    have hl := (entry_data hm hd hG hz').2.1
    unfold rx at hl
    rw [embed] at hz
    split at hz
    · rename_i h
      rw [h.2] at hl
      simp at hl
      omega
    · exact hz rfl
  omega

lemma Rep.to_embed (hf : Rep G D 0 b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) {T : ℕ}
    (hp : ∀ i, (p i).natDegree+1 < G.natDegree ∧ Height (p i) T) :
    embed (restrictRow f) = f := by
  funext z
  rw [embed]
  split
  · rename_i hh
    change f (extendRow _) = f z
    apply congrArg f
    exact Prod.ext (Prod.ext (Prod.ext rfl hh.2.symm) rfl) rfl
  · rename_i hh
    exact (not_ne_iff.mp (fun h => hh (hf.low hm hd hG hp z h))).symm

lemma constant_control {L : ℝ} (hl : 0 ≤ L) (e n : ℕ) :
    (2*((e*(n+n+1):ℕ):ℝ)+e+1)*((2*((n+1:ℕ):ℝ)+1)*L) ≤
      (3*(5*(e:ℝ)+1))*((n:ℝ)+1)^2*L := by
  push_cast
  calc
    _ ≤ ((5*(e:ℝ)+1)*((n:ℝ)+1)) * ((3*((n:ℝ)+1))*L) := by
      gcongr
      · nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) e]
      · linarith [Nat.cast_nonneg (α:=ℝ) n]
    _ = _ := by ring

lemma control_X [Fintype ι] {u : ι → FullMoment.Poly}
    (hu : Function.Injective u) (he : 1 < G.natDegree)
    (hG : GoodPoly c (c*G.natDegree) G) (hGu : G = biRoots (liftUni ∘ u))
    (hd : Mono D) (h : Tendsto d cofinite atTop) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
      ∀ (f : Site I G D → K) (v : XCore I G.natDegree D → K),
        Cut (stdDeg d G.natDegree D) n f → Cut (xDeg d G.natDegree D) n v →
        Small R (standardDX G (by omega) hd f + embed v) →
          Small (A*((n:ℝ)+1)^2*R) f ∧ Small (A*((n:ℝ)+1)^2*R) v := by
  refine ⟨3*(5*(G.natDegree:ℝ)+1),by positivity,fun n R hR f v hf hv ht => ?_⟩
  have hm : G.Monic := hGu.symm ▸ roots_monic (liftUni ∘ u)
  obtain ⟨q,hq⟩ := hf.rep h
  obtain ⟨w,hw⟩ := hv.rep_embed h
  have hww := hw.raiseX (n+1)
  rw [zero_add] at hww
  have hrep := (hq.standardDX (by omega) hd hm hG).add hww
  have ha (i : I) := (hq.extent hm hd hG hf i).2.1
  have hb (i : I) := hw.embed_degree hm hd he hG i
  have hc : Fintype.card ι = G.natDegree := by rw [hGu,roots_degree]
  let A := 3*(5*(G.natDegree:ℝ)+1)
  have hh (i : I) :
      (∀ x t, ‖((q i).coeff x).coeff t‖ ≤ A*((n:ℝ)+1)^2*R) ∧
      (∀ x t, ‖((w i).coeff x).coeff t‖ ≤ A*((n:ℝ)+1)^2*R) := by
    have heq : kov G (n+1) (q i) + G^(n+1)*w i =
        kov (biRoots (liftUni ∘ u)) (n+1) (q i) + (biRoots (liftUni ∘ u))^(n+1)*w i := by
      exact congrArg (fun P => kov P (n+1) (q i) + P^(n+1)*w i) hGu
    obtain ⟨hq',hw'⟩ := FullMoment.Kummer.t_coefficient_bound_nat hu hc
      (by omega) (ha i) (hb i) heq (hrep.small hd hG hR ht i)
    exact ⟨fun x t => (hq' x t).trans (constant_control hR _ _),
      fun x t => (hw' x t).trans (constant_control hR _ _)⟩
  have hq' := hq.recover hm hd hG (by unfold A; positivity) (fun i => (hh i).1)
  have hw' := hw.recover hm hd hG (by unfold A; positivity) (fun i => (hh i).2)
  refine ⟨hq',fun z => ?_⟩
  simpa only [show embed v (extendRow z) = v z from congrFun (restrict_embed v) z] using hw' (extendRow z)

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D S : RingT} {d : I → ℕ} {M c n : ℕ}

def orderAt {e : ℕ} (z : StdCore I e D) := (-z.1.1.2).toNat

lemma atom_ready {z : Site I G D} (hz : stdDeg d G.natDegree D z < n) :
    ready (orderAt z) n z ∧ orderAt z ≤ n ∧ (z.1.1.2 + (orderAt z:ℤ)).toNat + 1 ≤ n ∧
    (z.2+(n:ℤ)).toNat+1 ≤ 2*n ∧ d z.1.1.1.1 < n := by
  simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg] at hz
  unfold ready orderAt
  omega

lemma atom_shape {z : Site I G D} (hz : stdDeg d G.natDegree D z < n)
    (hm : G.Monic) (hd : Mono D) (hG : GoodPoly c (c*G.natDegree) G) :
    (term G D (orderAt z) n z).natDegree ≤ G.natDegree*n ∧
    (orderAt z ≠ 0 → (term G D (orderAt z) n z).natDegree < G.natDegree) ∧
    Height (term G D (orderAt z) n z) ((2*D.natDegree+c*G.natDegree)*n) := by
  obtain ⟨_,_,h1,h2,_⟩ := atom_ready hz
  have h3 : rx (orderAt z) z ≤ G.natDegree*n := by
    rw [Nat.mul_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h1)
    rw [Nat.succ_mul,rx,add_comm]
    exact Nat.add_le_add_left z.1.1.1.2.isLt.le _
  have h4 : rt n z ≤ 2*D.natDegree*n := by
    rw [mul_right_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h2)
    rw [Nat.succ_mul,rt,add_comm]
    exact Nat.add_le_add_left z.1.2.isLt.le _
  rw [(degree_term hm hd _ _ _).1]
  refine ⟨h3,fun h => ?_,fun x => natDegree_le_iff_coeff_eq_zero.mpr (fun t ht => ?_)⟩
  · have hl : (z.1.1.2+(orderAt z:ℤ)).toNat = 0 := by unfold orderAt at *; omega
    rw [rx,hl,zero_mul,add_zero]
    exact z.1.1.1.2.isLt
  · by_contra hn
    have ha := (term_good hG hd (orderAt z) n z).weight x t hn
    rw [Nat.add_mul,Nat.mul_assoc c] at ht
    have := Nat.mul_le_mul_left c h3
    omega

def heightCost (G : BiPoly) (D : RingT) (c M : ℕ) :=
  (2*D.natDegree+c*G.natDegree) + G.natDegree*M + 2*M

lemma atom_solve (hm : G.Monic) (hd : Mono D) (hG : GoodPoly c (c*G.natDegree) G)
    (hv : Division G S M) {z : Site I G D} (hz : stdDeg d G.natDegree D z < n) :
    ∃ q v : BiPoly,
      C (S^orderAt z) * term G D (orderAt z) n z =
        kov G (orderAt z) q + G^orderAt z * v ∧
      q.natDegree ≤ G.natDegree*n ∧ v.natDegree+1 < G.natDegree ∧
      Height q (heightCost G D c M * n) ∧ Height v (heightCost G D c M * n) := by
  obtain ⟨hp,hneg,hh⟩ := atom_shape hz hm hd hG
  have ha := (atom_ready hz).2.1
  have hn := hv.pos
  cases h : orderAt z with
  | zero =>
    rw [h] at hh hp
    obtain ⟨q,v,he,hq,hv',hq',hv''⟩ := positive_solve hm hn hv.hG _ _ hh
    have hc : (2*D.natDegree+c*G.natDegree)*n+(term G D 0 n z).natDegree*M ≤
        heightCost G D c M * n := by
      unfold heightCost
      conv_rhs => rw [Nat.add_mul,Nat.add_mul,mul_right_comm G.natDegree M]
      have := Nat.mul_le_mul_right M hp
      omega
    simp only [pow_zero,map_one,one_mul]
    exact ⟨q,v,he,by omega,hv',hq'.mono hc,hv''.mono hc⟩
  | succ a =>
    obtain ⟨q,v,he,hq,hv',hq',hv''⟩ := pole_solve hv a _ _ hh (hneg (by omega))
    rw [h] at he
    have hc : (2*D.natDegree+c*G.natDegree)*n+(a+1)*(2*M) ≤ heightCost G D c M * n := by
      unfold heightCost
      conv_rhs => rw [Nat.add_mul,Nat.add_mul,mul_comm (2*M) n]
      have := Nat.mul_le_mul_right (2*M) (show a+1 ≤ n by omega)
      omega
    exact ⟨q,v,he,hq.le.trans (Nat.mul_le_mul_left _ (by omega)),hv',hq'.mono hc,hv''.mono hc⟩

end
end FullMoment.Window

namespace FullMoment.Window
open Finset Filter FullMoment.Affine
open scoped Classical
noncomputable section

variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {T : (I → K) →ₗ[K] (J → K)}

lemma approximate_columns [DecidableEq J] (he : Tendsto e cofinite atTop)
    (h : ∃ L : ℕ, 0 < L ∧ ∀ n z, e z < n → ∃ x, Cut d (L*n) x ∧
      Small ((1/3:ℝ)^n) (Pi.single z 1 - T x)) :
    Approximate T d e := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨L,hL,fun n R hR y hy hy' => ?_⟩
  have hf := eventually_cofinite.mp (tendsto_atTop.mp he n)
  let s := hf.toFinset
  have hs (z : J) : z ∈ s ↔ e z < n := by
    rw [Set.Finite.mem_toFinset]
    exact not_le
  choose! x hx herr using fun z hz => h n z hz
  refine ⟨∑ z ∈ s, y z • x z,?_,?_⟩
  · intro i hi
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [Pi.smul_apply,hx z ((hs z).mp hz) i hi,smul_zero]
  have hsum : (∑ z ∈ s, y z • (Pi.single z 1 : J → K)) = y := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro z _ hz
      simp [hz.symm]
    · intro hi
      simp [hy i (le_of_not_gt (mt (hs i).mpr hi))]
  have hdif : y - T (∑ z ∈ s, y z • x z) =
      ∑ z ∈ s, y z • (Pi.single z 1 - T (x z)) := by
    simp only [map_sum,map_smul,smul_sub,Finset.sum_sub_distrib,hsum]
  rw [hdif]
  intro i
  rw [Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro z hz
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul (hy' z) (herr z ((hs z).mp hz) i) (norm_nonneg _) hR

lemma oc_sum_elim {f : I → K} {g : J → K} (hf : OC d f) (hg : OC e g) :
    OC (Sum.elim d e) (Sum.elim f g) := by
  obtain ⟨r,A,hr,hr',ha,hf⟩ := hf
  obtain ⟨s,B,hs,hs',hb,hg⟩ := hg
  refine ⟨max r s,max A B,lt_max_of_lt_left hr,max_lt hr' hs',le_max_of_le_left ha,?_⟩
  rintro (i | j)
  · exact (hf i).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hr.le
      (le_max_left _ _) _) (by positivity) (le_max_of_le_left ha))
  · exact (hg j).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hs.le
      (le_max_right _ _) _) (by positivity) (le_max_of_le_right hb))

lemma oc_sum_restrict {x : I ⊕ J → K} (h : OC (Sum.elim d e) x) :
    OC d (x ∘ Sum.inl) ∧ OC e (x ∘ Sum.inr) :=
  ⟨h.select Sum.inl 0 (fun _ => le_rfl),h.select Sum.inr 0 (fun _ => le_rfl)⟩

lemma cut_sum_elim {f : I → K} {g : J → K} {n : ℕ} (hf : Cut d n f) (hg : Cut e n g) :
    Cut (Sum.elim d e) n (Sum.elim f g) := by
  rintro (i | j)
  · exact hf i
  · exact hg j

end
end FullMoment.Window

namespace FullMoment.Window
open Finset Filter FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

abbrev PairX (I : Type) (e : ℕ) (D : RingT) :=
  StdCore I e D ⊕ XCore I e D

abbrev pairXDeg {I : Type} (d : I → ℕ) (e : ℕ) (D : RingT) : PairX I e D → ℕ :=
  Sum.elim (stdDeg d e D) (xDeg d e D)

variable {I : Type} {d : I → ℕ} {G : BiPoly} {D : RingT} {c M : ℕ} {e : ℕ}

def xMap (I : Type) (he : 0 < G.natDegree) (hd : Mono D) (hG : GoodPoly c M G) :
    (PairX I G.natDegree D → K) →ₗ[K] (StdCore I G.natDegree D → K) where
  toFun x := standardDX G he hd (x ∘ Sum.inl) + embed (x ∘ Sum.inr)
  map_add' x y := by
    change standardDX G he hd ((x ∘ Sum.inl) + (y ∘ Sum.inl)) +
      embed ((x ∘ Sum.inr) + (y ∘ Sum.inr)) = _
    rw [standardDX_add he hd hG,embed_add]
    abel
  map_smul' a x := by
    change standardDX G he hd (a • (x ∘ Sum.inl)) + embed (a • (x ∘ Sum.inr)) =
      a • (standardDX G he hd (x ∘ Sum.inl) + embed (x ∘ Sum.inr))
    rw [standardDX_smul he hd hG,embed_const,smul_add]

lemma contractive_xMap (I : Type) (he : 0 < G.natDegree) (hd : Mono D) (hG : GoodPoly c M G) :
    Contractive (xMap I he hd hG) := by
  intro R hR x hx z
  change ‖standardDX G he hd (x ∘ Sum.inl) z + embed (x ∘ Sum.inr) z‖ ≤ R
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (standardDX_bound he hd hG _ R hR (fun i => hx (.inl i)) z) ?_)
  rw [embed]
  split
  · exact hx (.inr _)
  simpa using hR

def XControl (d : I → ℕ) (he : 0 < G.natDegree) (hd : Mono D) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ f v,
    Cut (stdDeg d G.natDegree D) n f → Cut (xDeg d G.natDegree D) n v →
    Small R (standardDX G he hd f + embed v) →
      Small (A*((n:ℝ)+1)^2*R) f ∧ Small (A*((n:ℝ)+1)^2*R) v

def XColumns (d : I → ℕ) (he : 0 < G.natDegree) (hd : Mono D) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ (n : ℕ) (z : StdCore I G.natDegree D), stdDeg d G.natDegree D z < n →
    ∃ f v, Cut (stdDeg d G.natDegree D) (L*n) f ∧ Cut (xDeg d G.natDegree D) (L*n) v ∧
      Small ((1/3:ℝ)^n) (Pi.single z 1 - (standardDX G he hd f + embed v))

lemma controlled_xMap (he : 0 < G.natDegree) (hd : Mono D) (hG : GoodPoly c M G)
    (h : XControl d he hd) : Controlled (xMap I he hd hG) (pairXDeg d G.natDegree D) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun n R hR x hx hy => ?_⟩
  obtain ⟨hl,hr⟩ := h n R hR (x ∘ Sum.inl) (x ∘ Sum.inr)
    (fun i => hx (.inl i)) (fun j => hx (.inr j)) hy
  rintro (i | j)
  · exact hl i
  · exact hr j

lemma approximate_xMap (he : 0 < G.natDegree) (hd : Mono D) (hG : GoodPoly c M G)
    (h : Tendsto d cofinite atTop) (ha : XColumns d he hd) :
    Approximate (xMap I he hd hG) (pairXDeg d G.natDegree D) (stdDeg d G.natDegree D) := by
  obtain ⟨L,hL,ha⟩ := ha
  refine approximate_columns (tail_std h _ _) ⟨L,hL,fun n z hz => ?_⟩
  obtain ⟨f,v,hf,hv,hy⟩ := ha n z hz
  exact ⟨Sum.elim f v,cut_sum_elim hf hv,hy⟩

theorem exactX_of_windows (he : 0 < G.natDegree) (hd : Mono D) (hG : GoodPoly c M G)
    (h : Tendsto d cofinite atTop) (hu : XControl d he hd) (ha : XColumns d he hd) :
    ExactX d G he hd := by
  have hT := contractive_xMap I he hd hG
  have hc := controlled_xMap he hd hG hu
  have hp := approximate_xMap he hd hG h ha
  constructor
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := onto hT hc hp y hy
    obtain ⟨hf,hv⟩ := oc_sum_restrict hx
    exact ⟨x ∘ Sum.inl,x ∘ Sum.inr,hf,hv,hxy⟩
  · intro f v hf hv hz
    have hx : Sum.elim f v = 0 := kernel hT hc (oc_sum_elim hf hv) hz
    exact ⟨funext fun i => congrFun hx (.inl i),funext fun i => congrFun hx (.inr i)⟩

end
end FullMoment.Window

namespace FullMoment.Affine
open Dwork Polynomial Finset Function
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ} {π : K}
    {q g : OutForm (I × ℕ) e}

abbrev hPack (q : OutForm (I × ℕ) e) := packForm q ∘ shuffleH

abbrev hForm (π : K) (D : Polynomial K) (M : ℕ) (q : OutForm (I × ℕ) e) :=
  toStd e D (chainVWProj π D M (hPack q))

lemma OC.hPack (hq : OC (outFormDeg (lineDeg d) e) q) :
    OC (srcDeg (lineDeg (outDeg d e)) 1) (hPack q) :=
  hq.packForm.select shuffleH 0 (by intro z; rw [shuffleH_deg,add_zero])

lemma hForm_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (outFormDeg (lineDeg d) e) q) (hg : OC (outFormDeg (lineDeg d) e) g) :
    hForm π D M (q+g) = hForm π D M q + hForm π D M g := by
  unfold hForm
  rw [show hPack (q+g) = hPack q + hPack g from rfl,chainVWProj_add hd hπ M hq.hPack hg.hPack]
  rfl

lemma hForm_sub (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (outFormDeg (lineDeg d) e) q) (hg : OC (outFormDeg (lineDeg d) e) g) :
    hForm π D M (q-g) = hForm π D M q - hForm π D M g := by
  unfold hForm
  rw [show hPack (q-g) = hPack q - hPack g from rfl,chainVWProj_sub hd hπ M hq.hPack hg.hPack]
  rfl

lemma hForm_sum (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {J : Type} {s : Finset J} {f : J → OutForm (I × ℕ) e}
    (h : ∀ j ∈ s, OC (outFormDeg (lineDeg d) e) (f j)) :
    hForm π D M (∑ j ∈ s, f j) = ∑ j ∈ s, hForm π D M (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    have hz := hForm_add hd hπ M (OC.zero (outFormDeg (lineDeg d) e)) (OC.zero _)
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, OC (outFormDeg (lineDeg d) e) (f j) := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,hForm_add hd hπ M (h _ (mem_insert_self ..)) (OC.fsum hs),ih hs]

lemma hForm_local (π : K) (D : Polynomial K) (M : ℕ)
    (q g : OutForm (I × ℕ) e) (i j : Out I e) (a : K)
    (h : ∀ n b t w, hPack q (((i,n),b),t,w) = a * hPack g (((j,n),b),t,w))
    (r : Fin D.natDegree) (n : ℕ) (ℓ : ℤ) :
    hForm π D M q (((((i.1.1,n),i.1.2),i.2),r),ℓ) =
      a * hForm π D M g (((((j.1.1,n),j.1.2),j.2),r),ℓ) :=
  chainVWProj_component π D M (hPack q) (hPack g) (i,r) (j,r) a
    (fun k => toU_const_on D (hPack q) (hPack g) (i,k) (j,k) a (h k) r) n ℓ

lemma hForm_poly (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (outFormDeg (lineDeg d) e) q) (A : Polynomial K) :
    hForm π D M (outMul A q) = plainPoly hd A (hForm π D M q) := by
  change toStd e D (chainVWProj π D M (baseMul A (hPack q))) = _
  rw [chainVWProj_poly hd hπ M hq.hPack,toStd_poly]

end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset
open scoped Classical
noncomputable section
variable {I : Type} {e : ℕ}

lemma hForm_part (π : K) (D : Polynomial K) (M : ℕ) (r s : Fin e) (q : OutForm (I × ℕ) e) :
    hForm π D M (partX r s q) = stdPartX r s (hForm π D M q) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,n⟩,u⟩,b⟩,v⟩,ℓ⟩ := z
  by_cases h : u = r
  · rw [stdPartX,ite_eq_left h,← one_mul (hForm π D M q _)]
    exact hForm_local π D M _ _ ((i,u),b) ((i,s),b) 1
      (by intro k t m w; simp [hPack,shuffleH,packForm,packOut,partX,h]) v n ℓ
  · rw [stdPartX,ite_eq_right h]
    have hh := hForm_local π D M (partX r s q) q ((i,u),b) ((i,s),b) 0
      (by intro k t m w; simp [hPack,shuffleH,packForm,packOut,partX,h]) v n ℓ
    rwa [zero_mul] at hh

lemma hForm_shift (π : K) (D : Polynomial K) (M : ℕ) (q : OutForm (I × ℕ) e) :
    hForm π D M (shiftG q) = stdShiftG (hForm π D M q) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,n⟩,u⟩,b⟩,v⟩,ℓ⟩ := z
  have hh := hForm_local π D M (shiftG q) q ((i,u),b) ((i,u),b-1) 1
    (by intro k t m w; rw [one_mul]; rfl) v n ℓ
  rw [one_mul] at hh
  exact hh

lemma hForm_log (π : K) (D : Polynomial K) (M : ℕ) (q : OutForm (I × ℕ) e) :
    hForm π D M (laurentConn q) = stdLog (hForm π D M q) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,n⟩,u⟩,b⟩,v⟩,ℓ⟩ := z
  exact hForm_local π D M (laurentConn q) q ((i,u),b) ((i,u),b+1) ((b:K)+1/2)
    (fun _ _ _ _ => rfl) v n ℓ

lemma hForm_dx (π : K) (D : Polynomial K) (M : ℕ) (q : OutForm (I × ℕ) e) :
    hForm π D M (outX q) = stdOutX (hForm π D M q) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,n⟩,u⟩,b⟩,v⟩,ℓ⟩ := z
  by_cases h : u.val+1 < e
  · rw [stdOutX,dite_eq_left h]
    exact hForm_local π D M (outX q) q ((i,u),b) ((i,⟨u.val+1,h⟩),b)
      ((u.val+1:ℕ):K) (by intro k t m w; simp [hPack,shuffleH,packForm,packOut,outX,h]) v n ℓ
  · rw [stdOutX,dite_eq_right h]
    have hh := hForm_local π D M (outX q) q ((i,u),b) ((i,u),b) 0
      (by intro k t m w; simp [hPack,shuffleH,packForm,packOut,outX,h]) v n ℓ
    rwa [zero_mul] at hh


end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Function
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K} {P : BiPoly}
    {q : OutForm (I × ℕ) P.natDegree}

lemma hForm_mulXpart (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg (lineDeg d) P.natDegree) q) (r : Fin P.natDegree) :
    hForm π D M (mulXpart P he r q) = stdMulXpart P he hd r (hForm π D M q) := by
  rw [mulXpart,stdMulXpart]
  split
  · exact hForm_part _ _ _ _ _ _
  have hs (s : Fin P.natDegree) (_ : s ∈ univ) :=
    (hq.partX s r).outForm_outMul (P.coeff s.val)
  rw [hForm_sub hd hπ M ((hq.partX (firstX he) r).outForm_shift) (OC.fsum hs),
    hForm_shift,hForm_part,hForm_sum hd hπ M hs]
  congr 1
  exact sum_congr rfl fun s _ => by
    rw [hForm_poly hd hπ M (hq.partX s r),hForm_part]

lemma hForm_mulX (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg (lineDeg d) P.natDegree) q) :
    hForm π D M (mulXcoord P he q) = stdMulX P he hd (hForm π D M q) := by
  rw [mulXcoord,stdMulX,hForm_sum hd hπ M (fun r _ => hq.outForm_mulXpart he r)]
  exact sum_congr rfl fun r _ => hForm_mulXpart hd hπ M he hq r

lemma hForm_iterate (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg (lineDeg d) P.natDegree) q) (n : ℕ) :
    hForm π D M ((mulXcoord P he)^[n] q) =
      (stdMulX P he hd)^[n] (hForm π D M q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',
      hForm_mulX hd hπ M he (hq.outForm_iterate he n),ih]

lemma hForm_bi (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg (lineDeg d) P.natDegree) q) (A : BiPoly) :
    hForm π D M (biAct P he A q) = stdBiAct P he hd A (hForm π D M q) := by
  rw [biAct,stdBiAct,hForm_sum hd hπ M
    (fun r _ => (hq.outForm_iterate he r).outForm_outMul (A.coeff r))]
  exact sum_congr rfl fun r _ => by
    rw [hForm_poly hd hπ M (hq.outForm_iterate he r),hForm_iterate hd hπ M he hq]

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K} {P : BiPoly}
    {c : ℕ} {f : Src (Out (I × ℕ) P.natDegree) → K}

def chainStandard (π : K) (D : Polynomial K) (M : ℕ) {e : ℕ}
    (f : Src (Out (I × ℕ) e) → K) : StdCore (I × ℕ) e D → K :=
  toStd e D (chainVWProj π D M (f ∘ shuffleH))

theorem chainStandard_firstDX (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (outDeg (lineDeg d) P.natDegree) 1) f) :
    chainStandard π D M (firstDX π P he f) =
      standardDX P he hd (chainStandard π D M f) := by
  let q : OutForm (I × ℕ) P.natDegree := f ∘ unpackOut
  have hq : OC (outFormDeg (lineDeg d) P.natDegree) q := hf.unpackForm
  have hl : OC (outFormDeg (lineDeg d) P.natDegree) (laurentConn q) := hq.laurentConn hπ
  change hForm π D M (outX q + redBi π P he (derivative P) (laurentConn q)) = _
  rw [redBi_act hc he hp hP hπ hl,
    hForm_add hd hπ M hq.outForm_dx (hl.outForm_bi he _),
    hForm_dx,hForm_bi hd hπ M he hl,hForm_log]
  rfl

theorem chainStandard_firstDT (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (outDeg (lineDeg d) P.natDegree) 1) f) :
    chainStandard π D M (firstDT π P he D f) =
      standardHDT π P he hd M (chainStandard π D M f) := by
  let q : OutForm (I × ℕ) P.natDegree := f ∘ unpackOut
  have hq : OC (outFormDeg (lineDeg d) P.natDegree) q := hf.unpackForm
  have hl : OC (outFormDeg (lineDeg d) P.natDegree) (laurentConn q) := hq.laurentConn hπ
  change toStd _ D (chainVWProj π D M
    (sourceT π D (hPack q) + hPack (redBi π P he (dt P) (laurentConn q)))) = _
  rw [redBi_act hc he hp hP hπ hl,chainVWProj_add hd hπ M (hq.hPack.sourceT π D)
    ((hl.outForm_bi he (dt P)).hPack),chainVWProj_rational hd hπ M hq.hPack]
  change toStd _ D (rationalT π hd M (chainVWProj π D M (hPack q))) +
    hForm π D M (biAct P he (dt P) (laurentConn q)) = _
  rw [toStd_rational,hForm_bi hd hπ M he hl,hForm_log]
  rfl

end
end FullMoment.Affine
