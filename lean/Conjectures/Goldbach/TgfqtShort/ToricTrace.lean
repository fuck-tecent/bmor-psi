import Conjectures.Goldbach.TgfqtShort.ConeQuotient

/-
Twisted exponential sums as finite traces.

The splitting series gives the Frobenius operator. Its iterates preserve the
relations defining the quotient. For a lattice automorphism of finite order,
orthogonality on the finite cokernel selects precisely the diagonal terms.
This identifies the sum on twisted points with a finite trace up to sign.
-/

noncomputable section
namespace TgfqtShortProof

section
open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

/- Control the coefficients and derivative of the splitting series. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

def thCoeff (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ_[p] :=
  (artinHasseCoeff p k : ℂ_[p]) * (dworkGamma p)^k

def gaCoeff (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ_[p] :=
  ((PowerSeries.coeff k (primePowIndicator p) : ℚ) : ℂ_[p]) * (dworkGamma p)^k

theorem th_cast (k : ℕ) :
    (k : ℂ_[p]) * thCoeff p k = ∑ x ∈ antidiagonal k, gaCoeff p x.1 * thCoeff p x.2 := by
  have h := congrArg (fun z : ℚ => (z : ℂ_[p]))
    (mul_coeff_artinHasse_eq (Fact.out : p.Prime).one_lt k)
  simp only [PowerSeries.coeff_mul,coeff_artinHasseSeries,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_sum] at h
  rw [thCoeff,← mul_assoc,h,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [gaCoeff,thCoeff,← (mem_antidiagonal.mp hx),pow_add]
  ring

theorem th_norm (k : ℕ) : ‖thCoeff p k‖ ≤ ‖dworkGamma p‖ ^ k := by
  rw [thCoeff,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_artinHasseCoeff_le_one _)

theorem ga_norm (k : ℕ) : ‖gaCoeff p k‖ ≤ ‖dworkGamma p‖ ^ k := by
  rw [gaCoeff,coeff_primePowIndicator]
  split <;> simp [norm_pow]

theorem ga_pow (k : ℕ) : gaCoeff p (p^k) = dworkGamma p ^ (p^k) := by
  simp [gaCoeff, coeff_primePowIndicator, Nat.log_pow (Fact.out : p.Prime).one_lt,
    (Fact.out : p.Prime).ne_zero]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

theorem term_mul (i j : ℕ) :
    term R d a c i * term R d a c j = term R d a c (i+j) := by
  rw [term,term,term,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add,add_smul,shift_add]

def thTerm (k : ℕ) := thCoeff p k • term (auxR p) d a c k
def gaTerm (k : ℕ) := gaCoeff p k • term (auxR p) d a c k
def theta := ∑' k, thTerm d a c k
def delta := ∑' k, gaTerm d a c k

theorem weighted_series (ha : d a = 1) (u : ℕ → ℂ_[p])
    (h : ∀ k, ‖u k‖ ≤ ‖dworkGamma p‖ ^ k) :
    Summable fun k => ‖u k • term (auxR p) d a c k‖ := by
  have hs := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (auxR p).property.le)
    (gamma_aux p)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
  rw [norm_smul,mul_pow]
  exact mul_le_mul (h k) (term_norm _ _ _ _ ha _) (norm_nonneg _) (by positivity)

theorem th_series (ha : d a = 1) : Summable fun k => ‖thTerm d a c k‖ :=
  weighted_series d a c ha _ th_norm

theorem ga_series (ha : d a = 1) : Summable fun k => ‖gaTerm d a c k‖ :=
  weighted_series d a c ha _ ga_norm

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

theorem diff_th (f : M →+ ℤ) (ha : d a = 1) :
    diff (auxR p) d f (theta d a c) = (f a : ℂ_[p]) • (delta d a c * theta d a c) := by
  have hg := ga_series d a c ha
  have ht := th_series d a c ha
  rw [theta,delta,diff_tsum _ _ _ ht.of_norm,
    ← smul_mul_assoc,← hg.of_norm.tsum_const_smul,
    (hg.of_norm.const_smul _).tsum_mul_tsum_eq_tsum_sum_antidiagonal ht.of_norm
      ((hg.mul_norm ht).of_norm.const_smul _ |>.congr (fun i => (smul_mul_assoc _ _ _).symm))]
  refine tsum_congr fun k => ?_
  rw [thTerm,diff_smul,diff,euler_term]
  simp only [smul_mul_assoc,← Finset.smul_sum]
  simp only [gaTerm,thTerm,smul_mul_assoc,mul_smul_comm,term_mul,smul_smul,mul_comm (thCoeff p _) (gaCoeff p _)]
  have e : ∀ x ∈ antidiagonal k, (gaCoeff p x.1 * thCoeff p x.2) •
      term (auxR p) d a c (x.1+x.2) = (gaCoeff p x.1 * thCoeff p x.2) •
        term (auxR p) d a c k := fun x hx => by rw [mem_antidiagonal.mp hx]
  rw [sum_congr rfl e,← sum_smul,← th_cast,smul_smul]
  congr 1
  ring

theorem delta_reindex :
    delta d a c = ∑' k : ℕ, dworkGamma p ^ (p^k) • term (auxR p) d a c (p^k) := by
  have hi : Function.Injective (fun k : ℕ => p^k) := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  unfold delta
  rw [← hi.tsum_eq (f:=gaTerm d a c) (fun ⦃n⦄ hn => ?_)]
  · exact tsum_congr fun k => by simp only [gaTerm,ga_pow]
  · by_contra h
    apply hn
    have hn' : ¬(n ≠ 0 ∧ p ^ Nat.log p n = n) := fun z => h ⟨_,z.2⟩
    simp only [gaTerm,gaCoeff,coeff_primePowIndicator,ite_eq_right hn',Rat.cast_zero,zero_mul,zero_smul]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

def tailTerm (k : ℕ) :=
  ((p:ℂ_[p]) * dworkEtaCoeff p k) • term (auxR p) d a c (p^(k+1))

theorem eta_delta (ha : d a = 1) :
    HasSum (tailTerm d a c) (eta (auxR p) d a c - delta d a c) := by
  have hi : Function.Injective (fun k : ℕ => p^k) := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  have hs := (ga_series d a c ha).of_norm.comp_injective hi
  change Summable (fun k : ℕ => gaTerm d a c (p^k)) at hs
  simp only [gaTerm,ga_pow] at hs
  have he := eta_summable (auxR p) d a c ha (radii_lt p).le
  have hh := he.sub hs
  rw [delta_reindex,eta,← he.tsum_sub hs,hh.tsum_eq_zero_add]
  change HasSum _ ((etaTerm _ d a c 0 - dworkGamma p ^ (p^0) • term (auxR p) d a c (p^0)) + _)
  rw [etaTerm,dworkEtaCoeff_zero,pow_zero,pow_one,sub_self,zero_add]
  have h : (fun k : ℕ => (etaTerm (auxR p) d a c (k+1) -
      dworkGamma p ^ (p^(k+1)) • term (auxR p) d a c (p^(k+1)))) = tailTerm d a c := by
    funext k
    rw [tailTerm,etaTerm,← sub_smul,← dworkEtaCoeff_sub,sub_sub_cancel]
  have ht := (summable_nat_add_iff 1).mpr hh
  simp only [h] at ht ⊢
  exact ht.hasSum

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ)
    (a : S → M) (c : S → padicValSubring p)

def multiplier (L : List S) := (L.map (fun e => theta d (a e) (c e))).prod

def deriv (f : M →+ ℤ) (e : S) := (f (a e) : ℂ_[p]) • delta d (a e) (c e)

theorem th_delta (e u : S) :
    Commute (theta d (a e) (c e)) (delta d (a u) (c u)) := by
  unfold theta delta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((term_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

theorem th_eta (e u : S) :
    Commute (theta d (a e) (c e)) (eta (auxR p) d (a u) (c u)) := by
  unfold theta eta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((term_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

theorem deriv_product (L : List S) (f : M →+ ℤ) (ha : ∀ e, d (a e) = 1) :
    diff (auxR p) d f (multiplier d a c L) =
      (L.map (deriv d a c f)).sum * multiplier d a c L := by
  induction L with
  | nil => simp [multiplier,diff]
  | cons e L ih =>
    have hc : Commute (theta d (a e) (c e)) (L.map (deriv d a c f)).sum := by
      apply Commute.list_sum_right
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (th_delta d a c e i).smul_right _
    have h := diff_th d (a e) (c e) f (ha e)
    rw [← smul_mul_assoc] at h
    unfold diff at *
    simp only [multiplier,List.map_cons,List.sum_cons,List.prod_cons,deriv] at *
    rw [← mul_assoc,sub_eq_iff_eq_add.mp h,add_mul,mul_assoc _ (euler _ _ _ _),
      sub_eq_iff_eq_add.mp ih,mul_add,← mul_assoc _ (List.map _ L).sum,hc.eq,
      ← mul_assoc,add_mul,mul_assoc,mul_assoc,mul_assoc]
    abel

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ)
    (a : S → M) (c : S → padicValSubring p)

def splitOp := multiplier d a c univ.toList

def tailCorrection (f : M →+ ℤ) :=
  ∑ e, (f (a e):ℂ_[p]) • (eta (auxR p) d (a e) (c e) - delta d (a e) (c e))

theorem split_rule (f : M →+ ℤ) (ha : ∀ e, d (a e) = 1) :
    splitOp d a c * twisted (auxR p) d a c f =
      (euler p (auxR p) d f + tailCorrection d a c f) * splitOp d a c := by
  have h := deriv_product d a c univ.toList f ha
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  have h' : Commute (splitOp d a c) (corrector (auxR p) d a c f) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Commute.sum_right _ _ _ fun j _ => (th_eta d a c i j).smul_right _
  have e : tailCorrection d a c f =
      corrector (auxR p) d a c f - ∑ i, deriv d a c f i := by
    simp only [tailCorrection,corrector,deriv,smul_sub,sum_sub_distrib]
  rw [twisted,mul_add,h'.eq,e,add_mul,sub_mul,← add_sub_assoc,add_sub_right_comm]
  rw [diff] at h
  rw [splitOp,← h]
  abel

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {w : I → PosReal} {v : J → PosReal}
variable (e : J → I) (he : Function.Injective e) (h : ∀ j, (v j).val ≤ (w (e j)).val)

include he h in
theorem pull_zero (x : Space p w) :
    Tendsto (fun j => ‖x (e j)‖ * (v j).val) cofinite (𝓝 0) :=
  squeeze_zero (fun j => mul_nonneg (norm_nonneg _) (v j).property.le)
    (fun j => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))
    (x.tendsto_zero.comp he.tendsto_cofinite)

def pull (he : Function.Injective e) (h : ∀ j, (v j).val ≤ (w (e j)).val) :
    Space p w →L[ℂ_[p]] Space p v :=
  LinearMap.mkContinuous ⟨⟨fun x => ⟨fun j => x (e j),pull_zero e he h x⟩,
    fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun x => by
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg x)).mpr
    intro j
    exact (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)).trans (WeightedC0.term_le_norm x _)

theorem pull_coord (x : Space p w) (j) : pull e he h x j = x (e j) := rfl

theorem pull_pt (j : J) : pull (p:=p) e he h (pt _ (e j)) = pt _ j := by
  apply WeightedC0.ext
  intro k
  simp only [pull_coord,pt_apply,he.eq_iff]

theorem pull_miss {i : I} (hi : i ∉ Set.range e) :
    pull (p:=p) e he h (pt _ i) = 0 := by
  apply WeightedC0.ext
  intro k
  rw [pull_coord,pt_apply,ite_eq_right (fun h' => hi ⟨k,h'⟩)]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

theorem sat {x : I → ℤ} {n : ℕ} (hn : 0 < n) (hx : n • x ∈ F.cone) : x ∈ F.cone := by
  intro f hf
  have h := hx f hf
  rw [map_nsmul,map_nsmul,nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem mul_inj {n : ℕ} (hn : 0 < n) : Function.Injective (fun x : F.cone => n • x) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hi : n • (x.val i) = n • (y.val i) := congrFun (congrArg Subtype.val h) i
  rw [nsmul_eq_mul,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by positivity) hi

theorem div_add {n : ℕ} (hn : 0 < n) {x y z : F.cone} (h : n • x + y = n • z) :
    ∃ w : F.cone, n • w = y := by
  have e : n • (z.val - x.val) = y.val := by
    rw [smul_sub,sub_eq_iff_eq_add,add_comm]
    exact congrArg Subtype.val h.symm
  have hh : n • (z.val - x.val) ∈ F.cone := e.symm ▸ y.property
  exact ⟨⟨z.val-x.val,F.sat hn hh⟩,Subtype.ext e⟩

theorem cofinal [Fintype S] : Tendsto F.degree cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h : Set.Finite {m | F.degree m ≤ n} := Set.finite_coe_iff.mp (F.sublevel n)
  filter_upwards [h.compl_mem_cofinite] with m hm
  exact (not_le.mp hm).le

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

variable (p : ℕ) [Fact p.Prime]

def shrink : CW p (mainR p) F.degree →L[ℂ_[p]] CW p (auxR p) F.degree :=
  pull id Function.injective_id (fun _ => pow_le_pow_left₀ (auxR p).property.le (radii_lt p).le _)

theorem shrink_pt (x : F.cone) : F.shrink p (pt _ x) = pt _ x :=
  pull_pt _ _ _ _

theorem aux_weight (x : F.cone) :
    (weights (mainR p) F.degree x).val ≤ (weights (auxR p) F.degree (p • x)).val := by
  change (mainR p).val ^ F.degree x ≤ (auxR p).val ^ F.degree (p • x)
  rw [map_nsmul,smul_eq_mul,pow_mul]
  exact pow_le_pow_left₀ (mainR p).property.le (gapR p).le _

def extract : CW p (auxR p) F.degree →L[ℂ_[p]] CW p (mainR p) F.degree :=
  pull (fun x => p • x) (F.mul_inj (Fact.out : p.Prime).pos) (F.aux_weight p)

theorem extract_coord (v : CW p (auxR p) F.degree) (x : F.cone) :
    F.extract p v x = v (p • x) := rfl

theorem extract_pt (x : F.cone) : F.extract p (pt _ (p • x)) = pt _ x :=
  pull_pt _ _ _ _

theorem extract_miss {x : F.cone} (hx : ¬ ∃ z, p • z = x) :
    F.extract p (pt _ x) = 0 :=
  pull_miss _ _ _ hx

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)
variable (p : ℕ) [Fact p.Prime]

theorem nuclear_extract [Fintype S] : IsNuclear (F.extract p) := by
  let t := (mainR p).val / (auxR p).val ^ p
  have h0 : 0 ≤ t := div_nonneg (mainR p).property.le (pow_nonneg (auxR p).property.le _)
  have ht : t < 1 := (div_lt_one (pow_pos (auxR p).property _)).mpr (gapR p)
  refine IsNuclear.of_tendsto_row_bound (b:=fun i => t^F.degree i)
    (fun i => pow_nonneg h0 _) (fun i j => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 ht).comp F.cofinal)
  change ‖F.extract p (pt _ j) i‖ * ((mainR p).val ^ F.degree i / (auxR p).val ^ F.degree j) ≤ _
  rw [F.extract_coord,pt_apply]
  split
  · next h => rw [← h,norm_one,one_mul,map_nsmul,smul_eq_mul,pow_mul];exact (div_pow _ _ _).symm.le
  · rw [norm_zero,zero_mul];exact pow_nonneg h0 _

theorem extract_shift (a : F.cone) :
    (F.extract p).comp (shift p (auxR p) F.degree (p • a)) =
      (shift p (mainR p) F.degree a).comp (F.extract p) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,shift_pt]
  by_cases hx : ∃ z, p • z = x
  · obtain ⟨z,rfl⟩ := hx
    rw [← smul_add,extract_pt,extract_pt,shift_pt]
  · rw [extract_miss _ _ hx,map_zero,extract_miss]
    rintro ⟨z,h⟩
    exact hx (F.div_add (Fact.out : p.Prime).pos h.symm)

theorem extract_euler (f : F.cone →+ ℤ) :
    (F.extract p).comp (euler p (auxR p) F.degree f) =
      (p:ℂ_[p]) • (euler p (mainR p) F.degree f).comp (F.extract p) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.comp_apply,euler_pt,map_smul]
  by_cases hx : ∃ z, p • z = x
  · obtain ⟨z,rfl⟩ := hx
    rw [extract_pt,euler_pt,map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,smul_smul]
  · rw [extract_miss _ _ hx,map_zero,smul_zero,smul_zero]
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {w : I → PosReal} {u : J → PosReal}

theorem applied_sum {X : Type} {A : X → (Space p w →L[ℂ_[p]] Space p u)}
    {T : Space p w →L[ℂ_[p]] Space p u} (h : HasSum A T) (x : Space p w) :
    HasSum (fun k => A k x) (T x) :=
  h.map (ContinuousLinearMap.apply ℂ_[p] (Space p u) x) (ContinuousLinearMap.continuous _)

theorem carry_series {X : Type} (L : Space p w →L[ℂ_[p]] Space p u)
    {A : X → (Space p w →L[ℂ_[p]] Space p w)} {B : X → (Space p u →L[ℂ_[p]] Space p u)}
    {T : Space p w →L[ℂ_[p]] Space p w} {U : Space p u →L[ℂ_[p]] Space p u}
    (ha : HasSum A T) (hb : HasSum B U) (s : ℂ_[p])
    (h : ∀ k x, L (A k x) = s • B k (L x)) (x) :
    L (T x) = s • U (L x) := by
  have h₁ := (applied_sum ha x).map L L.continuous
  simp only [Function.comp_def,h] at h₁
  exact h₁.unique ((applied_sum hb (L x)).const_smul s)

theorem carry_pt (L : Space p w →L[ℂ_[p]] Space p u)
    (T : Space p w →L[ℂ_[p]] Space p w) (U : Space p u →L[ℂ_[p]] Space p u)
    (h : ∀ i, L (T (pt _ i)) = U (L (pt _ i))) (x) :
    L (T x) = U (L x) :=
  DFunLike.congr_fun (show L.comp T = U.comp L from eq_points h) x

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] [AddCommMonoid J] {R V : PosReal} {d : M →+ ℕ} {b : J →+ ℕ}
variable (L : CW p R d →L[ℂ_[p]] CW p V b)

theorem carry_term {a : M} {z : J} (c : padicValSubring p)
    (h : ∀ x, L (shift p R d a x) = shift p V b z (L x)) (n : ℕ) (x) :
    L (term R d a c n x) = term V b z c n (L x) := by
  simp only [term,smul_apply,map_smul,shift_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change L (shift p R d a ((shift p R d a ^ n) x)) =
      shift p V b z ((shift p V b z ^ n) (L x))
    rw [h,ih]

theorem carry_eta {a : M} {z : J} (ha : d a = 1) (hz : b z = 1)
    (hr : R.val ≤ (mainR p).val) (hv : V.val ≤ (mainR p).val) (c : padicValSubring p)
    (h : ∀ x, L (shift p R d a x) = shift p V b z (L x)) (x) :
    L (eta R d a c x) = eta V b z c (L x) := by
  have e := carry_series L (eta_summable R d a c ha hr).hasSum
    (eta_summable V b z c hz hv).hasSum 1
    (fun n y => by simp only [etaTerm,smul_apply,map_smul,one_smul,carry_term L c h]) x
  rwa [one_smul] at e

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

theorem shrink_shift (a x : F.cone) :
    F.shrink p (shift p (mainR p) F.degree a (pt _ x)) =
      shift p (auxR p) F.degree a (F.shrink p (pt _ x)) := by
  rw [shift_pt,shrink_pt,shrink_pt,shift_pt]

theorem shrink_euler (f : F.cone →+ ℤ) (x) :
    F.shrink p (euler p (mainR p) F.degree f x) =
      euler p (auxR p) F.degree f (F.shrink p x) := by
  apply carry_pt
  intro j
  rw [euler_pt,map_smul,shrink_pt,euler_pt]

theorem shrink_pass [Fintype S] (c : S → padicValSubring p) (f : F.cone →+ ℤ) (x) :
    F.shrink p (twisted (mainR p) F.degree F.point c f x) =
      twisted (auxR p) F.degree F.point c f (F.shrink p x) := by
  simp only [twisted,corrector,add_apply,map_add,shrink_euler,
    sum_apply,map_sum,smul_apply,map_smul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [carry_eta (F.shrink p) (F.degree_point i) (F.degree_point i) le_rfl (radii_lt p).le (c i)
    (carry_pt (F.shrink p) _ _ (F.shrink_shift (F.point i)))]
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

theorem extract_tail (a : F.cone) (c : padicValSubring p) (k : ℕ) (x) :
    F.extract p (tailTerm F.degree a c k x) =
      (p:ℂ_[p]) • etaTerm (mainR p) F.degree a (c^p) k (F.extract p x) := by
  have e := DFunLike.congr_fun (F.extract_shift p ((p^k) • a)) x
  simp only [ContinuousLinearMap.comp_apply] at e
  simp only [tailTerm,etaTerm,term,smul_apply,map_smul,Subring.coe_pow,pow_succ' p k,
    mul_smul,← pow_mul,e]

theorem extract_eta (a : F.cone) (ha : F.degree a = 1) (c : padicValSubring p) (x) :
    F.extract p ((eta (auxR p) F.degree a c - delta F.degree a c) x) =
      (p:ℂ_[p]) • eta (mainR p) F.degree a (c^p) (F.extract p x) :=
  carry_series (F.extract p) (eta_delta F.degree a c ha)
    (eta_summable (mainR p) F.degree a (c^p) ha le_rfl).hasSum _ (F.extract_tail a c) x

theorem extract_pass [Fintype S] (c : S → padicValSubring p) (f : F.cone →+ ℤ) (x) :
    F.extract p ((euler p (auxR p) F.degree f + tailCorrection F.degree F.point c f) x) =
      (p:ℂ_[p]) • twisted (mainR p) F.degree F.point (c^p) f (F.extract p x) := by
  have e := DFunLike.congr_fun (F.extract_euler p f) x
  simp only [ContinuousLinearMap.comp_apply,smul_apply] at e
  simp only [twisted,corrector,tailCorrection,add_apply,map_add,e,smul_add,
    sum_apply,map_sum,smul_apply,map_smul,smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [extract_eta _ _ (F.degree_point i),smul_comm,Pi.pow_apply]
end Fan

end

/- One step of Frobenius and the rotation of variables. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

def alpha : Moves p (mainR p) F.degree :=
  (F.extract p).comp ((splitOp F.degree F.point c).comp (F.shrink p))

theorem alpha_nuclear : IsNuclear (F.alpha c) := (F.nuclear_extract p).comp_right _

theorem alpha_twisted (f : F.cone →+ ℤ) (x) :
    F.alpha c (twisted (mainR p) F.degree F.point c f x) =
      (p:ℂ_[p]) • twisted (mainR p) F.degree F.point (c^p) f (F.alpha c x) := by
  have h := DFunLike.congr_fun (split_rule F.degree F.point c f F.degree_point) (F.shrink p x)
  simp only [alpha,ContinuousLinearMap.comp_apply,shrink_pass]
  refine Eq.trans (congrArg (F.extract p) h) ?_
  exact F.extract_pass c f _

theorem alpha_D (i : I) (x) :
    F.alpha c ((F.D c).act i x) =
      (p:ℂ_[p]) • (F.D (c^p)).act i (F.alpha c x) := by
  simp only [D,connection,smul_apply,map_smul,alpha_twisted]
  rw [smul_comm]
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

def iterate : ℕ → Moves p (mainR p) F.degree
  | 0 => 1
  | d+1 => F.alpha (c^(p^d)) * iterate d

theorem iter_add (d e : ℕ) :
    F.iterate c (d+e) = F.iterate (c^(p^d)) e * F.iterate c d := by
  induction e with
  | zero => rw [Nat.add_zero,iterate,one_mul]
  | succ e ih =>
    rw [← Nat.add_assoc,iterate,ih,iterate,← mul_assoc,← pow_mul,pow_add]

theorem iter_nuclear (d : ℕ) (hd : 0 < d) : IsNuclear (F.iterate c d) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [iterate]
  exact (F.alpha_nuclear _).comp_right _

theorem iter_D (d : ℕ) (i : I) (x) :
    F.iterate c d ((F.D c).act i x) =
      (p:ℂ_[p])^d • (F.D (c^(p^d))).act i (F.iterate c d x) := by
  induction d with
  | zero => simp [iterate]
  | succ d ih =>
    rw [iterate]
    change F.alpha _ (F.iterate c d _) = _ • (F.D _).act i (F.alpha _ (F.iterate c d x))
    rw [ih,map_smul,alpha_D,smul_smul,← pow_mul,← pow_succ,← pow_succ]

end Fan

end

end Toric

end

section
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

/- Compute the trace by following monomials around a cycle. -/

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem tsum_by_key {I K : Type} {a : I → ℂ_[p]} (ha : Summable a) (f : I → K) [DecidableEq K] :
    (∑' k : K, ∑' i : I, if f i = k then a i else 0) = ∑' i, a i := by
  refine Eq.trans ?_ (ha.hasSum.tsum_fiberwise f).tsum_eq
  refine tsum_congr fun k => ?_
  rw [tsum_subtype]
  simp [Set.indicator]

variable [AddCommMonoid M]
structure Grid (p : ℕ) [Fact p.Prime] (M : Type) [AddCommMonoid M] where
  I : Type
  a : I → ℂ_[p]
  v : I → M
  sumNorm : Summable (fun i => ‖a i‖)

namespace Grid

def unit (p : ℕ) [Fact p.Prime] (M : Type) [AddCommMonoid M] : Grid p M where
  I := Unit
  a := fun _ => 1
  v := fun _ => 0
  sumNorm := (hasSum_fintype _).summable

def mul (A B : Grid p M) : Grid p M where
  I := A.I × B.I
  a := fun i => A.a i.1 * B.a i.2
  v := fun i => A.v i.1 + B.v i.2
  sumNorm := A.sumNorm.mul_norm B.sumNorm

def stretch (A : Grid p M) (q : ℕ) : Grid p M := {A with v := fun i => q • A.v i}

def entry (A : Grid p M) (q : ℕ) (i j : M) : ℂ_[p] :=
  ∑' u, if q • i = j + A.v u then A.a u else 0

theorem summable_entry (A : Grid p M) (q : ℕ) (i j : M) :
    Summable (fun u => ‖if q • i = j + A.v u then A.a u else 0‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ A.sumNorm
  intro u
  split <;> simp

end Grid

end Toric

end

section
open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M]
namespace Grid
theorem entry_unit (p : ℕ) [Fact p.Prime] (i j : M) :
    (unit p M).entry 1 i j = if i = j then 1 else 0 := by
  simp [unit,entry,tsum_fintype]

theorem two_tests {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h : R ∧ S ↔ P ∧ Q) (a b : ℂ_[p]) :
    (if P then if Q then a*b else 0 else 0) =
      (if R then a else 0) * (if S then b else 0) := by
  simp only [← ite_and, ← h]
  split_ifs <;> simp_all

end Grid

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

def pre (r : ℕ) := Function.invFun (fun k : F.cone => r • k)

theorem balance {r q : ℕ} (hr : 0 < r) (i j a b k : F.cone) :
    q • i = k + a ∧ r • k = j + b ↔
      F.pre r (j+b) = k ∧ (r*q) • i = j + (r • a + b) := by
  have hp (m : F.cone) : F.pre r (r • m) = m :=
    Function.leftInverse_invFun (F.mul_inj hr) m
  rw [mul_smul]
  constructor
  · rintro ⟨h,h'⟩
    rw [h,← h',hp,smul_add]
    exact ⟨rfl,by rw [h']; ac_rfl⟩
  · rintro ⟨rfl,h⟩
    have hh : r • a + (j+b) = r • q • i := by rw [h];ac_rfl
    obtain ⟨m,hm⟩ := F.div_add hr hh
    rw [← hm,hp]
    refine ⟨F.mul_inj hr ?_,rfl⟩
    change r • q • i = r • (m+a)
    rw [← hh,smul_add,hm,add_comm]
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

open Grid

theorem entry_product (A B : Grid p F.cone) {r q : ℕ} (hr : 0 < r) (i j : F.cone) :
    ((A.stretch r).mul B).entry (r*q) i j =
      ∑' k : F.cone, A.entry q i k * B.entry r k j := by
  let w := (A.stretch r).mul B
  let f := fun u : A.I × B.I => F.pre r (j + B.v u.2)
  have h := (w.summable_entry (r*q) i j).of_norm
  rw [entry,← tsum_by_key h f]
  refine tsum_congr fun k => ?_
  rw [entry,entry,tsum_mul_tsum_of_summable_norm (A.summable_entry q i k) (B.summable_entry r k j)]
  refine tsum_congr fun (u : A.I × B.I) => ?_
  convert two_tests (F.balance (q:=q) hr i j (A.v u.1) (B.v u.2) k)
    (A.a u.1) (B.a u.2) using 1 <;> congr!

def dataLink {R : PosReal} (T : Moves p R F.degree) (A : Grid p F.cone) (q : ℕ) : Prop :=
  ∀ i j, matrixEntry T i j = A.entry q i j

theorem data_mul {R : PosReal} {T U : Moves p R F.degree} {A B : Grid p F.cone} {q r : ℕ}
    (h : F.dataLink T A q) (g : F.dataLink U B r) (hr : 0 < r) :
    F.dataLink (T * U) ((A.stretch r).mul B) (r*q) := by
  intro i j
  change matrixEntry (T.comp U) i j = _
  rw [matrixEntry_comp,F.entry_product _ _ hr]
  exact tsum_congr fun k => by rw [h,g]

theorem data_one (p : ℕ) [Fact p.Prime] (R : PosReal) :
    F.dataLink (1 : Moves p R F.degree) (Grid.unit p F.cone) 1 := by
  intro i j
  change pt _ j i = _
  rw [pt_apply,entry_unit]
  congr!
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem th_bound (c : padicValSubring p) :
    Summable fun k : ℕ => ‖thCoeff p k * (c:ℂ_[p])^k‖ := by
  have h : ‖dworkGamma p‖ < 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) (auxR_gt p).le).trans_lt (gamma_aux p)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) h)
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c.property)).trans
    (th_norm k)

def singleGrid [AddCommMonoid M] (a : M) (c : padicValSubring p) : Grid p M where
  I := ℕ
  a k := thCoeff p k * (c:ℂ_[p])^k
  v k := k • a
  sumNorm := th_bound c

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

theorem th_entry (a : F.cone) (ha : F.degree a = 1) (c : padicValSubring p) :
    F.dataLink (theta F.degree a c) (singleGrid a c) 1 := by
  intro i j
  have h := applied_sum (th_series F.degree a c ha).of_norm.hasSum (pt _ j)
  have e := h.map (WeightedC0.coordCLM i) (WeightedC0.coordCLM i).continuous
  refine e.tsum_eq.symm.trans ?_
  rw [Grid.entry,one_smul]
  refine tsum_congr fun k => ?_
  change thTerm F.degree a c k (pt _ j) i =
    @ite _ (i = j + k • a) (Classical.propDecidable _) (thCoeff p k * (c:ℂ_[p])^k) 0
  simp only [thTerm,term,smul_apply,shift_pt,WeightedC0.smul_apply,pt_apply,add_comm _ j]
  split_ifs <;> simp_all
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

variable (c : S → padicValSubring p)

def parts : List S → Grid p F.cone
  | [] => Grid.unit p F.cone
  | e::L => ((singleGrid (F.point e) (c e)).stretch 1).mul (parts L)

theorem data_parts (L : List S) :
    F.dataLink (multiplier F.degree F.point c L) (F.parts c L) 1 := by
  induction L with
  | nil => rw [parts,multiplier,List.map_nil,List.prod_nil];exact F.data_one p _
  | cons e L ih =>
    have h := F.data_mul (F.th_entry (F.point e) (F.degree_point e) (c e)) ih (by decide)
    simp only [multiplier,List.map_cons,List.prod_cons,parts,one_mul] at h ⊢
    exact h

variable [Fintype S]

def block := F.parts c univ.toList

theorem data_alpha : F.dataLink (F.alpha c) (F.block c) p := by
  intro i j
  rw [matrixEntry_def,alpha,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change F.extract p (splitOp F.degree F.point c (F.shrink p (pt _ j))) i = _
  rw [extract_coord,shrink_pt]
  have h := F.data_parts c univ.toList (p • i) j
  rw [block,Grid.entry]
  rw [Grid.entry,one_smul] at h
  exact h

def grid : ℕ → Grid p F.cone
  | 0 => Grid.unit p F.cone
  | d+1 => ((F.block (c^(p^d))).stretch (p^d)).mul (grid d)

theorem data_iterate (d : ℕ) : F.dataLink (F.iterate c d) (F.grid c d) (p^d) := by
  induction d with
  | zero => rw [iterate,grid,pow_zero];exact F.data_one _ _
  | succ d ih =>
    rw [iterate,grid,pow_succ]
    exact F.data_mul (F.data_alpha _) ih (pow_pos (Fact.out : p.Prime).pos _)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M]
namespace Grid
variable (A B : Grid p M) (z : AddChar M ℂ_[p])

def eval := ∑' i, A.a i * z (A.v i)

theorem eval_summable (hz : ∀ j, ‖z j‖ = 1) :
    Summable (fun i => ‖A.a i * z (A.v i)‖) := by
  simp only [norm_mul,hz,mul_one]
  exact A.sumNorm

theorem eval_unit : (unit p M).eval z = 1 := by
  simp [unit,eval,tsum_fintype]

theorem eval_mul (hz : ∀ j, ‖z j‖ = 1) :
    (A.mul B).eval z = A.eval z * B.eval z := by
  rw [eval,eval,eval,tsum_mul_tsum_of_summable_norm (A.eval_summable z hz) (B.eval_summable z hz)]
  exact tsum_congr fun i => by simp only [mul,AddChar.map_add_eq_mul];ring

theorem eval_stretch (q : ℕ) : (A.stretch q).eval z = A.eval (z^q) := by
  simp [eval,stretch,AddChar.map_nsmul_eq_pow]

theorem eval_one (a : M) (c : padicValSubring p) :
    (singleGrid a c).eval z = dworkTheta p ((c:ℂ_[p]) * z a) := by
  rw [eval,dworkTheta_def]
  refine tsum_congr fun (k : ℕ) => ?_
  simp only [singleGrid,thCoeff,AddChar.map_nsmul_eq_pow,mul_pow]
  ring

end Grid

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]
namespace Fan
variable (F : Fan I S)

variable (c : S → padicValSubring p) (z : AddChar F.cone ℂ_[p])

theorem eval_parts (hz : ∀ j, ‖z j‖ = 1) (L : List S) :
    (F.parts c L).eval z =
      (L.map fun e => dworkTheta p ((c e:ℂ_[p]) * z (F.point e))).prod := by
  induction L with
  | nil => rw [parts,Grid.eval_unit,List.map_nil,List.prod_nil]
  | cons i L ih =>
    rw [parts,Grid.eval_mul _ _ _ hz,Grid.eval_stretch,pow_one,Grid.eval_one,ih,
      List.map_cons,List.prod_cons]

variable [Fintype S]

theorem eval_block (hz : ∀ j, ‖z j‖ = 1) :
    (F.block c).eval z = ∏ e, dworkTheta p ((c e:ℂ_[p]) * z (F.point e)) := by
  rw [block,eval_parts _ _ _ hz,← List.prod_toFinset _ (nodup_toList _),toList_toFinset]

theorem eval_grid (hz : ∀ j, ‖z j‖ = 1) (d : ℕ) :
    (F.grid c d).eval z = ∏ i ∈ range d, ∏ e,
      dworkTheta p (((c e:ℂ_[p]) * z (F.point e)) ^ (p^i)) := by
  induction d with
  | zero => rw [grid,Grid.eval_unit,range_zero,prod_empty]
  | succ d ih =>
    rw [grid,Grid.eval_mul _ _ _ hz,Grid.eval_stretch,ih,
      F.eval_block _ _ (fun j => by rw [pow_apply,norm_pow,hz,one_pow]),prod_range_succ,mul_comm]
    simp only [Pi.pow_apply,Subring.coe_pow,pow_apply,mul_pow]
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I] (σ : Equiv.Perm I)

def roundSet (x : I) := (range (Function.minimalPeriod σ x)).image fun j => σ^[j] x

theorem round_pos (x : I) : 0 < Function.minimalPeriod σ x := by
  have h : Function.IsPeriodicPt σ (orderOf σ) x := by
    change σ^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
    rfl
  exact h.minimalPeriod_pos (orderOf_pos _)

omit [Fintype I] in
theorem round_inj (x : I) :
    Set.InjOn (fun j => σ^[j] x) ↑(range (Function.minimalPeriod σ x)) :=
  Function.iterate_injOn_Iio_minimalPeriod.mono (fun _ h => mem_range.mp h)

theorem round_start (x : I) : x ∈ roundSet σ x :=
  mem_image.mpr ⟨0,mem_range.mpr (round_pos σ x),rfl⟩

omit [Fintype I] in
theorem forward_set {s : Finset I} (h : ∀ i ∈ s, σ i ∈ s) (j : I) :
    σ j ∈ s ↔ j ∈ s := by
  have he : s.image σ = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr h) (card_image_of_injective _ σ.injective).ge
  constructor
  · intro hj
    rw [← he] at hj
    obtain ⟨u,hu,heq⟩ := mem_image.mp hj
    rwa [← σ.injective heq]
  · exact h j

omit [Fintype I] in
theorem round_stable (x j : I) (hj : j ∈ roundSet σ x) : σ j ∈ roundSet σ x := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  rw [← Function.iterate_succ_apply' σ]
  rcases (Nat.succ_le_of_lt (mem_range.mp hn)).lt_or_eq with h|h
  · exact mem_image.mpr ⟨n+1,mem_range.mpr h,rfl⟩
  · rw [h,show σ^[Function.minimalPeriod σ x] x = x from Function.isPeriodicPt_minimalPeriod _ _]
    exact mem_image.mpr ⟨0,mem_range.mpr (h ▸ Nat.succ_pos n),rfl⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I] (σ : Equiv.Perm I)

theorem round_induct (P : Finset I → Prop) (h₀ : P ∅)
    (h₁ : ∀ x, P (roundSet σ x))
    (h₂ : ∀ a b, Disjoint a b → P a → P b → P (a ∪ b)) : P univ := by
  suffices h : ∀ s : Finset I, (∀ i ∈ s, σ i ∈ s) → P s from h _ fun _ _ => mem_univ _
  intro s
  induction s using Finset.strongInductionOn
  case _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact h₀
    let t := roundSet σ x
    have ht : t ⊆ s := by
      intro a ha
      obtain ⟨n,hn,he⟩ := mem_image.mp ha
      rw [← he]
      clear ha hn he a
      induction n with
      | zero => exact hx
      | succ n hi => rw [Function.iterate_succ_apply'];exact hs _ hi
    have hsub : s \ t ⊂ s := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (round_start σ x)
    have hp := ih _ hsub (fun i hi => by
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hs i hi,fun h =>
        hj ((forward_set σ (round_stable σ x) i).mp h)⟩)
    have hu := h₂ t _ disjoint_sdiff_self_right (h₁ x) hp
    rwa [union_sdiff_of_subset ht] at hu

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d s : ℕ}

abbrev Bar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev Ext (p d s : ℕ) [Fact p.Prime] := ↥(FqSubfield p d s)
abbrev phaseChar (p d s : ℕ) [Fact p.Prime] : AddChar (Ext p d s) ℂ_[p] :=
  canonicalAddChar p d s (dworkTheta p 1) dworkTheta_one_pow_p

theorem lumps {A : Type} [AddCommMonoid A] (f : ℕ → A) (d s : ℕ) :
    (∑ k ∈ range (d*s), f k) = ∑ r ∈ range s, ∑ i ∈ range d, f (d*r+i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ,Nat.mul_succ,sum_range_add,ih]

theorem lumps_mul {A : Type} [CommMonoid A] (f : ℕ → A) (d s : ℕ) :
    (∏ k ∈ range (d*s), f k) = ∏ r ∈ range s, ∏ i ∈ range d, f (d*r+i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [prod_range_succ,Nat.mul_succ,prod_range_add,ih]

theorem orbit_phase (hd : 1 ≤ d) (hs : 1 ≤ s) {r : ℕ} (hr : 1 ≤ r)
    (x : Ext p (d*s) r) (y : Ext p d s)
    (h : y.val = ∑ j ∈ range r, x.val ^ (p ^ ((d*s)*j))) :
    phaseChar p (d*s) r x = phaseChar p d s y := by
  have he : fqTrace p (d*s) r x = fqTrace p d s y := by
    apply (algebraMap (ZMod p) (Bar p)).injective
    rw [algebraMap_fqTrace,algebraMap_fqTrace,max_eq_right (Nat.mul_pos hd hs),
      max_eq_right hr,max_eq_right hd,max_eq_right hs,h,lumps _ (d*s) r,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_pow_char_pow]
    exact sum_congr rfl fun k _ => by rw [pow_add,pow_mul]
  rw [phaseChar,phaseChar,canonicalAddChar_apply,canonicalAddChar_apply,he]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d s : ℕ} [Fintype I] (σ : Equiv.Perm I) (u : I → Bar p)
variable (h : ∀ i, u (σ i) = (u i) ^ (p^(d*s)))

include h

omit [Fintype I] in
theorem orbit_pow (i : I) (r : ℕ) :
    u (σ^[r] i) = (u i) ^ (p^((d*s)*r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',h,ih,Nat.mul_succ,pow_add,← pow_mul]

omit [Fintype I] in
theorem orbit_fixed (a : Finset I) (ha : ∀ i ∈ a, σ i ∈ a) :
    (∑ i ∈ a, u i) ^ (p^(d*s)) = ∑ i ∈ a, u i := by
  have e : a.image σ = a := eq_of_subset_of_card_le
    (image_subset_iff.mpr ha) (card_image_of_injective _ σ.injective).ge
  rw [sum_pow_char_pow]
  simp only [← h]
  exact (sum_image (f:=u) (s:=a) (g:=σ) (σ.injective.injOn)).symm.trans (by rw [e])

theorem orbit_eq (hd : 1 ≤ d) (hs : 1 ≤ s) (i : I) :
    ∃ y : Ext p d s, y.val = ∑ j ∈ roundSet σ i, u j ∧
      (∏ j ∈ roundSet σ i, ∏ k ∈ range (d*s),
        dworkTheta p (teichLift p (u j) ^ (p^k))) = phaseChar p d s y := by
  let r := Function.minimalPeriod σ i
  have hr : 1 ≤ r := round_pos σ i
  let x : Ext p (d*s) r := ⟨u i,(mem_fqSubfield_of_pos (Nat.mul_pos hd hs) hr).mpr (by
    rw [← orbit_pow σ u h, show σ^[r] i = i from Function.isPeriodicPt_minimalPeriod _ _])⟩
  let y : Ext p d s := ⟨_,(mem_fqSubfield_of_pos hd hs).mpr
    (orbit_fixed σ u h _ (round_stable σ i))⟩
  refine ⟨y,rfl,?_⟩
  have eh : y.val = ∑ j ∈ range r, x.val ^ (p^((d*s)*j)) := by
    change (∑ j ∈ roundSet σ i, u j) = _
    rw [roundSet,sum_image (round_inj σ i)]
    exact sum_congr rfl fun j _ => orbit_pow σ u h i j
  rw [← orbit_phase hd hs hr x y eh,phaseChar,
    ← prod_dworkTheta_teichLift_eq_canonicalAddChar (Nat.mul_pos hd hs) hr,
    lumps_mul _ (d*s) r,roundSet,prod_image (round_inj σ i)]
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  rw [orbit_pow σ u h,teichLift_pow,← pow_mul,← pow_add]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d s : ℕ} [Fintype I] (σ : Equiv.Perm I) (u : I → Bar p)
variable (h : ∀ i, u (σ i) = (u i) ^ (p^(d*s)))

include h in
theorem orbit_sum (hd : 1 ≤ d) (hs : 1 ≤ s) (y : Ext p d s)
    (hy : y.val = ∑ j, u j) :
    (∏ k ∈ range (d*s), ∏ j, dworkTheta p (teichLift p (u j) ^ (p^k))) =
      phaseChar p d s y := by
  let f (j) := ∏ k ∈ range (d*s), dworkTheta p (teichLift p (u j) ^ (p^k))
  have H : ∃ z : Ext p d s, z.val = ∑ j, u j ∧ (∏ j, f j) = phaseChar p d s z := by
    apply round_induct σ (fun a => ∃ z : Ext p d s, z.val = ∑ j ∈ a, u j ∧
      (∏ j ∈ a, f j) = phaseChar p d s z)
    · exact ⟨0,by simp,by simp⟩
    · exact orbit_eq σ u h hd hs
    · rintro a b hab ⟨z,hz,ez⟩ ⟨w,hw,ew⟩
      refine ⟨z+w,?_,?_⟩
      · rw [sum_union hab,← hz,← hw];rfl
      · rw [prod_union hab,ez,ew,AddChar.map_add_eq_mul]
  obtain ⟨z,hz,ez⟩ := H
  have he : y = z := Subtype.ext (hy.trans hz.symm)
  rw [he,Finset.prod_comm]
  exact ez

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I]

structure Spin (F : Fan I S) where
  l : End ℤ (I → ℤ)
  e : Equiv.Perm S
  ray : ∀ i, l (F.ray i) = F.ray (e i)

variable {F : Fan I S}

def promote (A : End ℤ (I → ℤ)) : End ℚ (I → ℚ) :=
  ((LinearMap.toMatrix' A).map (Int.castRingHom ℚ)).mulVecLin

theorem promoted (A : End ℤ (I → ℤ)) (x : I → ℤ) :
    promote A (castQ I x) = castQ I (A x) := by
  funext i
  have h := (Int.castRingHom ℚ).map_mulVec (LinearMap.toMatrix' A) x i
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h.symm

theorem span_int (F : Fan I S) {A B : End ℤ (I → ℤ)}
    (h : ∀ i, A (F.ray i) = B (F.ray i)) : A = B := by
  have he : promote A = promote B := by
    apply LinearMap.ext_on_range F.full
    intro e
    rw [Function.comp_apply,promoted,promoted,h]
  apply LinearMap.ext
  intro x
  apply cast_inj
  rw [← promoted,← promoted,he]

namespace Spin
variable (R : Spin F)

def neutral (F : Fan I S) : Spin F := ⟨1,1,fun _ => rfl⟩

def power (s : ℕ) : Spin F where
  l := R.l ^ s
  e := R.e ^ s
  ray i := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ',pow_succ' R.e,mul_apply_eq_comp,ih,R.ray];rfl

theorem pow_ray (s : ℕ) (i : S) :
    (R.l ^ s) (F.ray i) = F.ray ((R.e ^ s) i) := (R.power s).ray i

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)

theorem in_cone {x : I → ℤ} (hx : x ∈ F.cone) : R.l x ∈ F.cone := by
  intro f hf
  rw [← promoted]
  apply hx (f.comp (promote R.l))
  intro i
  rw [LinearMap.comp_apply,Fan.vectors,Function.comp_apply,promoted,R.ray]
  exact hf (R.e i)

theorem height (x : I → ℤ) : F.height (R.l x) = F.height x := by
  have he : F.realDeg.comp (promote R.l) = F.realDeg := by
    apply LinearMap.ext_on_range F.full
    intro e
    rw [LinearMap.comp_apply,Function.comp_apply,promoted,R.ray,F.real_height,F.real_height,
      F.height_ray,F.height_ray]
  apply Int.cast_injective (α:=ℚ)
  rw [← F.real_height,← F.real_height,← promoted,← LinearMap.comp_apply,he]

def turn : F.cone →+ F.cone where
  toFun x := ⟨R.l x.val,R.in_cone x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem turn_val (x : F.cone) : (R.turn x).val = R.l x.val := rfl
theorem turn_degree (x : F.cone) : F.degree (R.turn x) = F.degree x := by
  apply Nat.cast_injective (R:=ℤ)
  rw [F.cast_degree,F.cast_degree,R.turn_val,R.height]

theorem turn_point (i : S) : R.turn (F.point i) = F.point (R.e i) := Subtype.ext (R.ray i)

theorem periodic [Fintype S] : R.l ^ (orderOf R.e) = 1 := by
  refine span_int F fun i => ?_
  rw [R.pow_ray,pow_orderOf_eq_one]
  rfl

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)

variable [Fintype S]

theorem rev : ∃ R' : Spin F, (∀ x, R'.turn (R.turn x) = x) ∧ ∀ x, R.turn (R'.turn x) = x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos R.e).ne'
  have h := R.periodic
  rw [hn] at h
  refine ⟨R.power n,fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩
  · change (R.l^n * R.l) x.val = x.val
    rw [← pow_succ,h];rfl
  · change (R.l * R.l^n) x.val = x.val
    rw [← pow_succ',h];rfl

theorem turn_bij : Function.Bijective R.turn := by
  obtain ⟨T,h,g⟩ := R.rev
  exact ⟨Function.LeftInverse.injective (f:=R.turn) (g:=T.turn) h,
    Function.RightInverse.surjective (f:=R.turn) (g:=T.turn) g⟩

def roll (p : ℕ) [Fact p.Prime] (r : PosReal) : Moves p r F.degree :=
  pull R.turn R.turn_bij.1 (fun x => by rw [weights,weights,R.turn_degree])

theorem roll_coord (r : PosReal) (x : CW p r F.degree) (j : F.cone) :
    R.roll p r x j = x (R.turn j) := rfl

theorem roll_pt (r : PosReal) (x : F.cone) :
    R.roll p r (pt _ (R.turn x)) = pt _ x := pull_pt _ _ _ _

theorem roll_pow (s : ℕ) (r : PosReal) :
    (R.power s).roll p r = R.roll p r ^ s := by
  induction s with
  | zero =>
    rw [pow_zero]
    apply ContinuousLinearMap.ext
    intro x
    apply WeightedC0.ext
    intro j
    rfl
  | succ s ih =>
    rw [pow_succ,← ih]
    apply ContinuousLinearMap.ext
    intro x
    apply WeightedC0.ext
    intro j
    change x ((R.power (s+1)).turn j) = x (R.turn ((R.power s).turn j))
    congr 1
    apply Subtype.ext
    change (R.l^(s+1)) j.val = R.l ((R.l^s) j.val)
    rw [pow_succ',mul_apply_eq_comp]
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] [AddCommMonoid J] {d : M →+ ℕ} {b : J →+ ℕ}

theorem carry_theta (L : CW p (auxR p) d →L[ℂ_[p]] CW p (auxR p) b)
    {a : M} {z : J} (ha : d a = 1) (hz : b z = 1) (c : padicValSubring p)
    (h : ∀ x, L (shift p (auxR p) d a x) = shift p (auxR p) b z (L x)) (x) :
    L (theta d a c x) = theta b z c (L x) := by
  have e := carry_series L (th_series d a c ha).of_norm.hasSum
    (th_series b z c hz).of_norm.hasSum 1
    (fun n y => by simp only [thTerm,smul_apply,map_smul,one_smul,carry_term L c h]) x
  rwa [one_smul] at e

theorem multiplier_perm {S : Type} (a : S → M) (c : S → padicValSubring p)
    {L K : List S} (he : L.Perm K) :
    multiplier d a c L = multiplier d a c K := by
  refine (he.map _).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall ?_))
  intro e u
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((term_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

theorem enum_perm {S : Type} [Fintype S] (e : Equiv.Perm S) :
    (univ.toList.map e).Perm univ.toList := by
  rw [List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective) (nodup_toList _)]
  intro a
  simp only [List.mem_map,mem_toList,mem_univ,true_and,iff_true]
  exact e.surjective a

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] (c : S → padicValSubring p)

theorem roll_shift (r : PosReal) (i : S) (x) :
    R.roll p r (shift p r F.degree (F.point (R.e i)) x) =
      shift p r F.degree (F.point i) (R.roll p r x) := by
  apply carry_pt
  intro z
  obtain ⟨j,rfl⟩ := R.turn_bij.2 z
  rw [shift_pt,← R.turn_point,← map_add,roll_pt,roll_pt,shift_pt]

theorem roll_theta (i : S) (x) :
    R.roll p (auxR p) (theta F.degree (F.point (R.e i)) (c (R.e i)) x) =
      theta F.degree (F.point i) (c (R.e i)) (R.roll p (auxR p) x) :=
  carry_theta (R.roll p _) (F.degree_point _) (F.degree_point _) _ (R.roll_shift _ _) x

theorem roll_parts (L : List S) (x) :
    R.roll p (auxR p) (multiplier F.degree F.point c (L.map R.e) x) =
      multiplier F.degree F.point (c ∘ R.e) L (R.roll p (auxR p) x) := by
  induction L with
  | nil => simp [multiplier]
  | cons e L ih =>
    simp only [multiplier,List.map_cons,List.prod_cons,mul_apply_eq_comp,roll_theta] at ih ⊢
    rw [ih]
    rfl

theorem roll_split (x) :
    R.roll p (auxR p) (splitOp F.degree F.point c x) =
      splitOp F.degree F.point (c ∘ R.e) (R.roll p (auxR p) x) := by
  rw [splitOp,← multiplier_perm _ _ (enum_perm R.e),roll_parts]
  rfl
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] (c : S → padicValSubring p)

theorem roll_alpha :
    R.roll p (mainR p) * F.alpha c = F.alpha (c ∘ R.e) * R.roll p (mainR p) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : R.roll p (auxR p) (F.shrink p x) = F.shrink p (R.roll p (mainR p) x) := by
    apply WeightedC0.ext
    intro i
    rfl
  apply WeightedC0.ext
  intro j
  simp only [mul_apply_eq_comp, Fan.alpha,ContinuousLinearMap.comp_apply,roll_coord,
    Fan.extract_coord,← map_nsmul]
  have e := R.roll_split c (F.shrink p x)
  rw [h] at e
  exact DFunLike.congr_fun e (p • j)

theorem roll_iterate (d : ℕ) :
    R.roll p (mainR p) * F.iterate c d = F.iterate (c ∘ R.e) d * R.roll p (mainR p) := by
  induction d with
  | zero => rw [Fan.iterate,Fan.iterate,mul_one,one_mul]
  | succ d ih =>
    rw [Fan.iterate,Fan.iterate,← mul_assoc,roll_alpha,mul_assoc,ih,← mul_assoc]
    rfl

def operator (d : ℕ) := R.roll p (mainR p) * F.iterate c d

def consistent (d : ℕ) : Prop := (c ^ (p^d)) ∘ R.e = c

theorem operator_pow (d s : ℕ) (hc : R.consistent c d) :
    R.operator c d ^ s = (R.power s).operator c (d*s) := by
  rw [operator,operator,roll_pow]
  induction s with
  | zero => simp [Fan.iterate]
  | succ s ih =>
    have he := R.roll_iterate (c^(p^d)) (d*s)
    rw [show (c^(p^d)) ∘ R.e = c from hc] at he
    rw [pow_succ,ih,pow_succ,Nat.mul_succ,add_comm,F.iter_add,
      mul_assoc,← mul_assoc (F.iterate c (d*s)),← he]
    simp only [mul_assoc]

theorem nuclear {d : ℕ} (hd : 1 ≤ d) : IsNuclear (R.operator c d) :=
  IsNuclear.comp_left _ (F.iter_nuclear c d hd)
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I]

def pairing (a : I → ℂ_[p]) (x : I → ℤ) := ∑ i, a i * (x i:ℂ_[p])

def mirror (p : ℕ) [Fact p.Prime] (A : End ℤ (I → ℤ)) : End ℂ_[p] (I → ℂ_[p]) :=
  Matrix.toLin' ((LinearMap.toMatrix' A).map (Int.castRingHom ℂ_[p])).transpose

theorem mirror_pair (A : End ℤ (I → ℤ)) (a : I → ℂ_[p]) (x : I → ℤ) :
    pairing (mirror p A a) x = pairing a (A x) := by
  rw [pairing,pairing,mirror,Matrix.toLin'_apply,← LinearMap.toMatrix'_mulVec A x]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,
    Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mirror_pow (A : End ℤ (I → ℤ)) (n : ℕ) :
    mirror p (A^n) = mirror p A ^ n := by
  have he : LinearMap.toMatrix' (A ^ n) = LinearMap.toMatrix' A ^ n :=
    map_pow LinearMap.toMatrixAlgEquiv' A n
  rw [mirror,mirror,he,Matrix.map_pow,Matrix.transpose_pow,Matrix.toLin'_pow]

theorem mirror_one (p : ℕ) [Fact p.Prime] :
    mirror p (1 : End ℤ (I → ℤ)) = 1 := by
  rw [mirror,LinearMap.toMatrix'_one,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.transpose_one,Matrix.toLin'_one]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

theorem along_pt (a : I → ℂ_[p]) (x : F.cone) :
    along (F.D c) a (pt _ x) =
      (dworkGamma p)⁻¹ •
        (pairing a x.val • pt _ x +
          ∑ e, pairing a (F.ray e) • eta (mainR p) F.degree (F.point e) (c e) (pt _ x)) := by
  rw [along,Fintype.linearCombination_apply,sum_apply]
  simp only [D,connection,twisted,corrector,smul_apply,add_apply,euler_pt,
    sum_apply,smul_add,smul_sum,sum_add_distrib]
  rw [sum_comm (γ:=I) (α:=S)]
  simp only [pairing,sum_smul,smul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [smul_comm (a i),mul_smul]; rfl
  · exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => by rw [smul_comm (a i),mul_smul];rfl
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] (c : S → padicValSubring p)

theorem roll_eta (e : S) (x) :
    R.roll p (mainR p) (eta (mainR p) F.degree (F.point (R.e e)) (c (R.e e)) x) =
      eta (mainR p) F.degree (F.point e) (c (R.e e)) (R.roll p (mainR p) x) :=
  carry_eta (R.roll p _) (F.degree_point _) (F.degree_point _) le_rfl le_rfl _ (R.roll_shift _ _) x

theorem roll_along (a : I → ℂ_[p]) (x) :
    R.roll p (mainR p) (along (F.D c) a x) =
      along (F.D (c ∘ R.e)) (mirror p R.l a) (R.roll p (mainR p) x) := by
  apply carry_pt
  intro z
  obtain ⟨j,rfl⟩ := R.turn_bij.2 z
  rw [Fan.along_pt,roll_pt,Fan.along_pt,map_smul,map_add,map_smul,roll_pt,turn_val,
    mirror_pair,map_sum]
  rw [← Equiv.sum_comp R.e (fun e => R.roll p (mainR p)
      (pairing a (F.ray e) • eta (mainR p) F.degree (F.point e) (c e) (pt _ (R.turn j))))]
  congr 2
  exact sum_congr rfl fun e _ => by
    rw [map_smul,R.roll_eta,roll_pt,mirror_pair,R.ray,Function.comp_apply]

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] (c : S → padicValSubring p)

omit [Fintype S] in
theorem power_consistent {d : ℕ} (h : R.consistent c d) (s : ℕ) :
    (R.power s).consistent c (d*s) := by
  unfold consistent
  funext i
  change (c ((R.e ^ s) i)) ^ (p^(d*s)) = c i
  induction s with
  | zero => simp
  | succ s ih =>
    have he : c (R.e ((R.e ^ s) i)) ^ (p^d) = c ((R.e ^ s) i) :=
      congrFun h ((R.e ^ s) i)
    rw [pow_succ',Equiv.Perm.mul_apply,Nat.mul_succ,add_comm,pow_add,pow_mul,he,ih]

theorem iter_along (d : ℕ) (a : I → ℂ_[p]) (x) :
    F.iterate c d (along (F.D c) a x) =
      (p:ℂ_[p])^d • along (F.D (c^(p^d))) a (F.iterate c d x) := by
  simp only [along,Fintype.linearCombination_apply,sum_apply,smul_apply,map_sum,map_smul,
    Fan.iter_D,smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem transport {d : ℕ} (h : R.consistent c d) :
    transports (F.D c) (R.operator c d) ((p:ℂ_[p])^d • mirror p R.l) := by
  intro a x
  rw [operator,mul_apply_eq_comp,iter_along,map_smul,roll_along,
    show (c^(p^d)) ∘ R.e = c from h,LinearMap.smul_apply,map_smul,smul_apply,mul_apply_eq_comp]

theorem period : mirror p R.l ^ (orderOf R.e) = 1 := by
  rw [← mirror_pow,R.periodic,mirror_one]

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I]

theorem det_mirror (A : End ℤ (I → ℤ)) (q : ℕ) :
    LinearMap.det (1 - (q:ℂ_[p]) • mirror p A) =
      ((LinearMap.det (1 - q • A) : ℤ) : ℂ_[p]) := by
  let g := Int.castRingHom ℂ_[p]
  rw [← LinearMap.det_toMatrix',← LinearMap.det_toMatrix']
  change _ = g (Matrix.det _)
  rw [g.map_det,mirror,map_sub,map_sub,map_smul,LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_one,LinearMap.toMatrix'_one,map_nsmul,map_sub,map_nsmul,map_one]
  rw [← Matrix.det_transpose,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_transpose,Nat.cast_smul_eq_nsmul]
  rfl

theorem norm_p_power {d : ℕ} (hd : 1 ≤ d) : ‖(p:ℂ_[p])^d‖ < 1 := by
  rw [norm_pow,teich_norm_p]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (prime_gt_one _)) (Nat.ne_of_gt hd)

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] (c : S → padicValSubring p)

variable {B : Type} [Fintype B] (N : Model (F.D c) B)

def matrix (d : ℕ) : End ℂ_[p] (B → ℂ_[p]) := N.induced (R.operator c d)

theorem mat_pow {d : ℕ} (h : R.consistent c d) (s : ℕ) :
    R.matrix c N d ^ s = (R.power s).matrix c N (d*s) := by
  rw [matrix,matrix,← N.power (R.transport c h),R.operator_pow _ _ _ h]

def defect (q : ℕ) := (1 - q • R.l : End ℤ (I → ℤ))

theorem trace {d : ℕ} (hd : 1 ≤ d) (h : R.consistent c d) :
    LinearMap.trace ℂ_[p] _ (R.matrix c N d) =
      ((LinearMap.det (R.defect (p^d)) : ℤ) : ℂ_[p]) * nuclearTrace (R.operator c d) := by
  rw [matrix,N.trace (R.nuclear c hd) (orderOf_pos R.e) R.period _
    (norm_p_power hd) (R.transport c h),← Nat.cast_pow,det_mirror]
  rfl

theorem diag_op (d : ℕ) :
    nuclearTrace (R.operator c d) = ∑' j, (F.grid c d).entry (p^d) (R.turn j) j := by
  rw [nuclearTrace]
  exact tsum_congr fun j => F.data_iterate c d (R.turn j) j

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)

theorem defect_apply (q : ℕ) (x : I → ℤ) : R.defect q x = x - q • R.l x := by
  rw [defect,LinearMap.sub_apply,one_apply_eq_self,LinearMap.smul_apply]

theorem pos_iter {x : I → ℤ} {q : ℕ} (hx : q • R.l x - x ∈ F.cone) (n : ℕ) :
    (q^n) • (R.l^n) x - x ∈ F.cone := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.cone.add_mem (F.cone.nsmul_mem (R.in_cone ih) q) hx
    rw [map_sub,map_nsmul,smul_sub,sub_add_sub_cancel,← mul_smul,← pow_succ'] at h
    rw [pow_succ' R.l,mul_apply_eq_comp]
    exact h

variable [Fintype S]

theorem pos_lift {x : I → ℤ} {q : ℕ} (hq : 1 < q) (hx : q • R.l x - x ∈ F.cone) :
    x ∈ F.cone := by
  have he := R.pos_iter hx (orderOf R.e)
  rw [R.periodic,one_apply_eq_self] at he
  have hn := one_lt_pow₀ hq (orderOf_pos R.e).ne'
  apply F.sat (Nat.sub_pos_of_lt hn)
  have e : (q^orderOf R.e - 1) • x = (q^orderOf R.e) • x - x := by
    rw [eq_sub_iff_add_eq,← succ_nsmul,Nat.sub_add_cancel hn.le]
  rwa [e]

theorem zero_height (x : F.cone) (hx : F.degree x = 0) : x.val = 0 := by
  funext i
  have h := F.below x i
  rw [hx,Nat.cast_zero,mul_zero,neg_zero] at h
  exact le_antisymm h.2 h.1

theorem defect_inj {q : ℕ} (hq : 1 < q) : Function.Injective (R.defect q) := by
  rw [← LinearMap.ker_eq_bot]
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  rw [defect_apply,sub_eq_zero] at h
  have hx : x ∈ F.cone := R.pos_lift hq (by rw [← h,sub_self];exact F.cone.zero_mem)
  have he : F.height x = q • F.height x := by
    simpa only [map_nsmul,R.height] using congrArg F.height h
  refine zero_height (F:=F) ⟨x,hx⟩ ?_
  change (F.height x).toNat = _
  rw [nsmul_eq_mul] at he
  have he' : ((q:ℤ)-1) * F.height x = 0 := by rw [sub_mul,one_mul,← he,sub_self]
  rw [(mul_eq_zero.mp he').resolve_left (by omega)]
  rfl
end Spin

end

/- The lattice cokernel parametrizes twisted characters. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)

abbrev Group (q : ℕ) := (I → ℤ) ⧸ LinearMap.range (R.defect q)
abbrev proj (q : ℕ) : (I → ℤ) →ₗ[ℤ] R.Group q := (R.defect q).range.mkQ

theorem onto (q : ℕ) : Function.Surjective (R.proj q) :=
  Submodule.Quotient.mk_surjective _

theorem proj_zero {q : ℕ} (x : I → ℤ) :
    R.proj q x = 0 ↔ ∃ y, R.defect q y = x := Submodule.Quotient.mk_eq_zero _

theorem proj_rule (q : ℕ) (x : I → ℤ) : R.proj q x = q • R.proj q (R.l x) := by
  have he := (R.proj_zero (q:=q) (R.defect q x)).mpr ⟨x,rfl⟩
  rwa [defect_apply,map_sub,map_nsmul,sub_eq_zero] at he

theorem proj_pow (q n : ℕ) (x : I → ℤ) :
    R.proj q x = q^n • R.proj q ((R.l^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact ih.trans (by rw [R.proj_rule q ((R.l^n) x),← mul_smul,← pow_succ,
      pow_succ' R.l,mul_apply_eq_comp])

variable [Fintype S]
theorem killed (q : ℕ) (z : R.Group q) : q^(orderOf R.e) • z = z := by
  obtain ⟨x,rfl⟩ := R.onto q z
  have h := R.proj_pow q (orderOf R.e) x
  rwa [R.periodic,one_apply_eq_self,eq_comm] at h

theorem group_size {q : ℕ} (hq : 1 < q) :
    Nat.card (R.Group q) = (LinearMap.det (R.defect q)).natAbs :=
  ((R.defect q).range.natAbs_det_equiv (LinearEquiv.ofInjective _ (R.defect_inj hq))).symm

theorem det_ne {q : ℕ} (hq : 1 < q) : LinearMap.det (R.defect q) ≠ 0 := by
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr (R.defect_inj hq))

theorem finite_group {q : ℕ} (hq : 1 < q) : Finite (R.Group q) := by
  apply Nat.finite_of_card_ne_zero
  rw [R.group_size hq]
  exact Int.natAbs_ne_zero.mpr (R.det_ne hq)

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {G : Type} [AddCommGroup G]

theorem char_nz {K : Type} [Field K] (x : AddChar G K) (a : G) : x a ≠ 0 := by
  intro h
  have e := x.map_add_eq_mul a (-a)
  rw [add_neg_cancel,AddChar.map_zero_eq_one,h,zero_mul] at e
  exact one_ne_zero e

theorem teich_one (p : ℕ) [Fact p.Prime] : teichLift p 1 = 1 := by
  simp

def liftedChar (x : AddChar G (Bar p)) : AddChar G ℂ_[p] where
  toFun a := teichLift p (x a)
  map_zero_eq_one' := by rw [x.map_zero_eq_one,teich_one]
  map_add_eq_mul' a b := by rw [x.map_add_eq_mul,teichLift_mul]

variable (ι : ℂ_[p] ≃+* ℂ)

def charComplex (x : AddChar G (Bar p)) : AddChar G ℂ where
  toFun a := ι (teichLift p (x a))
  map_zero_eq_one' := by rw [x.map_zero_eq_one,teich_one,map_one]
  map_add_eq_mul' a b := by rw [x.map_add_eq_mul,teichLift_mul,map_mul]

theorem charComplex_inj :
    Function.Injective (charComplex (G:=G) ι) := by
  intro x y h
  apply AddChar.ext
  intro a
  exact teichLift_injective (ι.injective (DFunLike.congr_fun h a))

theorem teich_pre {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (hz : z^(p^k) = z) (h0 : z ≠ 0) :
    ∃ a : Bar p, ι (teichLift p a) = z := by
  have hp := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hk)
  let _ : NeZero (p^k-1) := ⟨by omega⟩
  have h := (Complex.isPrimitiveRoot_exp (p^k-1) (by omega)).map_of_injective ι.symm.injective
  have h1 : ι.symm z ^ (p^k-1) = 1 := by
    rw [← map_pow,← map_one ι.symm]
    apply congrArg ι.symm
    apply mul_right_cancel₀ h0
    rw [← pow_succ,Nat.sub_add_cancel hp.le,hz,one_mul]
  obtain ⟨i,hi,he⟩ := h.eq_pow_of_pow_eq_one h1
  obtain ⟨e,heq⟩ := exists_teichLift_units_equiv (p:=p) hk (m:=1) le_rfl (by simpa using h)
  let a := e.symm ⟨i,by simpa using hi⟩
  have ha := heq a
  rw [show e a = _ from e.apply_symm_apply _] at ha
  exact ⟨_,by rw [ha,show _ = ι.symm z from he,ι.apply_symm_apply]⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {G : Type} [AddCommGroup G] (ι : ℂ_[p] ≃+* ℂ)
variable {k : ℕ} (hk : 1 ≤ k) (hg : ∀ z : G, p^k • z = z)

include hk hg in
theorem charComplex_surj : Function.Surjective (charComplex (G:=G) ι) := by
  intro χ
  have hp (a : G) : χ a ^ (p^k) = χ a := by rw [← χ.map_nsmul_eq_pow,hg]
  choose x hx using fun a => teich_pre ι hk (χ a) (hp a) (char_nz χ a)
  have h0 : x 0 = 1 := by
    apply teichLift_injective (p:=p)
    apply ι.injective
    rw [hx,teich_one,χ.map_zero_eq_one,map_one]
  have h1 (a b : G) : x (a+b) = x a * x b := by
    apply teichLift_injective (p:=p)
    apply ι.injective
    rw [hx,χ.map_add_eq_mul,teichLift_mul,map_mul,hx,hx]
  exact ⟨⟨x,h0,h1⟩,AddChar.ext _ _ hx⟩

def charEquivalence (hk : 1 ≤ k) (hg : ∀ z : G, p^k • z = z) :
    AddChar G (Bar p) ≃ AddChar G ℂ :=
  Equiv.ofBijective (charComplex ι) ⟨charComplex_inj ι,charComplex_surj ι hk hg⟩

include ι hk hg in
theorem char_orthogonal [Fintype G] [Fintype (AddChar G (Bar p))] (a : G) :
    (∑ χ : AddChar G (Bar p), teichLift p (χ a)) =
      if a = 0 then (Nat.card G:ℂ_[p]) else 0 := by
  apply ι.injective
  rw [map_sum]
  have h := Equiv.sum_comp (charEquivalence ι hk hg) (fun χ => χ a)
  refine h.trans ?_
  rw [AddChar.sum_apply_eq_ite,Nat.card_eq_fintype_card]
  split <;> simp

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable {q d s : ℕ}

abbrev Points (p q : ℕ) [Fact p.Prime] := AddChar (R.Group q) (Bar p)

def value (x : R.Points p q) : AddChar (I → ℤ) (Bar p) :=
  x.compAddMonoidHom (R.proj q).toAddMonoidHom

theorem value_eq (x : R.Points p q) (v : I → ℤ) : R.value x v = x (R.proj q v) := rfl

theorem value_twisted (x : R.Points p q) (v : I → ℤ) :
    R.value x (R.l v) ^ q = R.value x v := by
  rw [value_eq,value_eq,← x.map_nsmul_eq_pow,← R.proj_rule]

def zed (x : R.Points p q) := (liftedChar (R.value x)).compAddMonoidHom F.cone.subtype

theorem zed_unit (x : R.Points p q) (v : F.cone) : ‖R.zed x v‖ = 1 :=
  norm_teichLift_eq_one (char_nz x _)

variable [Fintype S]

theorem killed_pow (p d : ℕ) (z : R.Group (p^d)) :
    p^(d*orderOf R.e) • z = z := by rw [pow_mul];exact R.killed (p^d) z

abbrev enumerate (ι : ℂ_[p] ≃+* ℂ) (hd : 1 ≤ d) : Fintype (R.Points p (p^d)) := by
  let _ := R.finite_group (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hd))
  exact Fintype.ofEquiv _ (charEquivalence ι (Nat.mul_pos hd (orderOf_pos R.e))
    (R.killed_pow p d)).symm

theorem orth (ι : ℂ_[p] ≃+* ℂ) (hd : 1 ≤ d) [Fintype (R.Points p (p^d))] (v : F.cone) :
    (∑ x : R.Points p (p^d), R.zed x v) = if R.proj (p^d) v.val = 0 then
      (Nat.card (R.Group (p^d)):ℂ_[p]) else 0 := by
  let _ := R.finite_group (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hd))
  let _ := Fintype.ofFinite (R.Group (p^d))
  exact char_orthogonal ι (Nat.mul_pos hd (orderOf_pos R.e)) (R.killed_pow p d) _
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] {q d s : ℕ}

def code (q : ℕ) (m : F.cone) := -(R.defect q m.val)

theorem code_inj (hq : 1 < q) : Function.Injective (R.code q) := by
  intro m n e
  exact Subtype.ext (R.defect_inj hq (neg_injective e))

theorem has_code (hq : 1 < q) (v : F.cone) :
    R.proj q v.val = 0 ↔ ∃ m, R.code q m = v.val := by
  rw [R.proj_zero]
  constructor
  · rintro ⟨y,hy⟩
    have he : q • R.l (-y) - (-y) = v.val := by
      rw [map_neg,smul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg,← defect_apply,hy]
    have hm : -y ∈ F.cone := R.pos_lift hq (he.symm ▸ v.property)
    exact ⟨⟨-y,hm⟩,by rw [code];change -(R.defect q (-y)) = _;rw [map_neg,neg_neg,hy]⟩
  · rintro ⟨m,hm⟩
    exact ⟨-m.val,by rw [map_neg];exact hm⟩

def restore (q : ℕ) (v : F.cone) := Function.invFun (R.code q) v.val

theorem test (hq : 1 < q) (j v : F.cone) :
    q • R.turn j = j + v ↔ R.restore q v = j ∧ R.proj q v.val = 0 := by
  have he : q • R.turn j = j + v ↔ R.code q j = v.val := by
    rw [code,defect_apply,neg_sub,sub_eq_iff_eq_add,add_comm]
    exact Subtype.ext_iff
  rw [he,R.has_code hq]
  have hr := Function.leftInverse_invFun (R.code_inj hq)
  constructor
  · intro hv
    exact ⟨show Function.invFun (R.code q) v.val = j by rw [← hv,hr],j,hv⟩
  · rintro ⟨rfl,m,hm⟩
    rw [restore,← hm,hr]
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable [Fintype S] {q d s : ℕ}

theorem diagonal (hq : 1 < q) (A : Grid p F.cone) :
    (∑' j, A.entry q (R.turn j) j) =
      ∑' u, if R.proj q (A.v u).val = 0 then A.a u else 0 := by
  have hs : Summable (fun u => if R.proj q (A.v u).val = 0 then A.a u else 0) := by
    refine Summable.of_norm_bounded A.sumNorm fun u => ?_
    split <;> simp
  rw [← tsum_by_key hs (fun u => R.restore q (A.v u))]
  refine tsum_congr fun j => tsum_congr fun u => ?_
  simp only [← ite_and]
  rw [R.test hq j (A.v u)]
  congr!

theorem grid_orth (ι : ℂ_[p] ≃+* ℂ) (hd : 1 ≤ d) [Fintype (R.Points p (p^d))]
    (A : Grid p F.cone) :
    (∑ x : R.Points p (p^d), A.eval (R.zed x)) =
      (Nat.card (R.Group (p^d)):ℂ_[p]) * ∑' j, A.entry (p^d) (R.turn j) j := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hd)
  rw [R.diagonal hq,← tsum_mul_left]
  have hs (x : R.Points p (p^d)) (_ : x ∈ univ) :
      Summable (fun i => A.a i * R.zed x (A.v i)) :=
    (A.eval_summable _ (R.zed_unit x)).of_norm
  simp only [Grid.eval]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun u => ?_
  rw [← Finset.mul_sum,R.orth ι hd]
  split <;> simp [mul_comm]
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type}

def ink (b : S → Bar p) (e : S) : padicValSubring p :=
  ⟨teichLift p (b e),norm_teichLift_le_one _⟩

theorem residue_ink (b : S → Bar p) (e : S) :
    Fan.residue (ink b) e = padicResidueLift p (b e) := padicRed_teichLift _

variable [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F) {q d s : ℕ} (b : S → Bar p)

def valid (q : ℕ) : Prop := ∀ e, (b (R.e e)) ^ q = b e

theorem ink_good (h : R.valid b (p^d)) : R.consistent (ink b) d := by
  funext e
  apply Subtype.ext
  change ((ink b (R.e e))^ (p^d) : padicValSubring p).val = _
  rw [Subring.coe_pow]
  exact (teichLift_pow (b (R.e e)) (p^d)).symm.trans (congrArg (teichLift p) (h e))

theorem valid_power (h : R.valid b (p^d)) (s : ℕ) : (R.power s).valid b (p^(d*s)) := by
  intro e
  have he := congrFun (R.power_consistent _ (R.ink_good b h) s) e
  apply teichLift_injective (p:=p)
  rw [teichLift_pow]
  change (ink b ((R.power s).e e) ^ (p^(d*s)) : padicValSubring p) = _ at he
  have he' := congrArg (fun a : padicValSubring p => (a:ℂ_[p])) he
  simp only [Subring.coe_pow] at he'
  exact he'

def strand (x : R.Points p q) (e : S) := b e * R.value x (F.ray e)

theorem strand_cycle (h : R.valid b q) (x : R.Points p q) (e : S) :
    R.strand b x (R.e.symm e) = R.strand b x e ^ q := by
  obtain ⟨e,rfl⟩ := R.e.surjective e
  rw [Equiv.symm_apply_apply,strand,strand,mul_pow,h,← R.ray,R.value_twisted]

variable [Fintype S]

def phasePt (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (x : R.Points p (p^(d*s))) : Ext p d s :=
  ⟨∑ e, R.strand b x e,(mem_fqSubfield_of_pos hd hs).mpr
    (orbit_fixed R.e.symm (R.strand b x) (R.strand_cycle b h x) _ (fun _ _ => mem_univ _))⟩

theorem grid_at (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (x : R.Points p (p^(d*s))) :
    (F.grid (ink b) (d*s)).eval (R.zed x) = phaseChar p d s (R.phasePt b hd hs h x) := by
  rw [F.eval_grid _ _ (R.zed_unit x),← orbit_sum R.e.symm (R.strand b x)
    (R.strand_cycle b h x) hd hs _ rfl]
  refine prod_congr rfl fun j _ => prod_congr rfl fun e _ => ?_
  rw [strand,teichLift_mul]
  rfl

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable {q d s : ℕ} (b : S → Bar p)
variable [Fintype S] (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B] (N : Model (F.D (ink b)) B)

def phaseSum (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s))) : ℂ_[p] :=
  ∑ᶠ x : R.Points p (p^(d*s)), phaseChar p d s (R.phasePt b hd hs h x)

include ι in
theorem phase_trace (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s))) :
    R.phaseSum b hd hs h =
      ((LinearMap.det (R.defect (p^(d*s)))).natAbs:ℂ_[p]) *
        nuclearTrace (R.operator (ink b) (d*s)) := by
  let _ := R.enumerate ι (Nat.mul_pos hd hs)
  rw [phaseSum,finsum_eq_sum_of_fintype,diag_op,
    ← R.group_size (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hd hs).ne'),
    ← R.grid_orth ι (Nat.mul_pos hd hs)]
  exact sum_congr rfl fun x _ => (R.grid_at b hd hs h x).symm

theorem op_trace (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s))) :
    LinearMap.trace ℂ_[p] _ (R.matrix (ink b) N (d*s)) =
      ((LinearMap.det (R.defect (p^(d*s))) : ℤ):ℂ_[p]) *
        nuclearTrace (R.operator (ink b) (d*s)) :=
  R.trace _ N (Nat.mul_pos hd hs) (R.ink_good _ h)

theorem phase_norm (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s))) :
    ‖ι (R.phaseSum b hd hs h)‖ =
      ‖ι (LinearMap.trace ℂ_[p] _ (R.matrix (ink b) N (d*s)))‖ := by
  rw [R.phase_trace b ι hd hs h,R.op_trace b N hd hs h,map_mul,map_mul,
    map_natCast,map_intCast,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_intCast]
  simp

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable {q d s : ℕ} (b : S → Bar p)
variable [Fintype S] (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B] (N : Model (F.D (ink b)) B)

omit [Fintype S] in
theorem trivial_defect (hl : R.l = 1) (q : ℕ) :
    LinearMap.det (R.defect q) = (1 - (q : ℤ)) ^ Fintype.card I := by
  have he : R.defect q = (1 - (q:ℤ)) • (1 : End ℤ (I → ℤ)) := by
    rw [defect,hl,sub_smul,one_smul,natCast_zsmul]
  rw [he,LinearMap.det_smul,map_one,mul_one,Module.finrank_pi]

omit [Fintype S] in
theorem sign (hl : R.l = 1) (hq : 1 < q) :
    (LinearMap.det (R.defect q) : ℤ) =
      (-1 : ℤ) ^ Fintype.card I * (LinearMap.det (R.defect q)).natAbs := by
  rw [R.trivial_defect hl,Int.natAbs_pow,Nat.cast_pow,Int.natCast_natAbs,← mul_pow,
    abs_of_nonpos (by omega : (1:ℤ) - q ≤ 0)]
  ring

include ι in
theorem signed_trace (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s))) (hl : R.l = 1) :
    LinearMap.trace ℂ_[p] _ (R.matrix (ink b) N (d*s)) =
      (-1:ℂ_[p])^Fintype.card I * R.phaseSum b hd hs h := by
  rw [R.phase_trace b ι hd hs h,R.op_trace b N hd hs h]
  conv_lhs => rw [R.sign hl (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hd hs).ne')]
  rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,mul_assoc]

include ι in
theorem signed_power (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^d))
    (hl : (R.l^s) = 1) :
    LinearMap.trace ℂ_[p] _ (R.matrix (ink b) N d ^ s) =
      (-1:ℂ_[p])^Fintype.card I * (R.power s).phaseSum b hd hs (R.valid_power b h s) := by
  rw [R.mat_pow _ _ (R.ink_good b h)]
  exact (R.power s).signed_trace b ι N hd hs _ hl

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)

variable {q : ℕ}

def twisted (q : ℕ) (z : AddChar (I → ℤ) (Bar p)) := ∀ x, z (R.l x)^q = z x

theorem value_inj (p q : ℕ) [Fact p.Prime] :
    Function.Injective (R.value (p:=p) (q:=q)) := by
  intro x y h
  apply AddChar.ext
  intro v
  obtain ⟨m,rfl⟩ := R.onto q v
  exact DFunLike.congr_fun h m

theorem value_pre (z : AddChar (I → ℤ) (Bar p)) (hz : R.twisted q z) :
    ∃ x : R.Points p q, R.value x = z := by
  have ht (u v) (h : R.proj q u = R.proj q v) : z u = z v := by
    have h0 : R.proj q (u-v) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨m,hm⟩ := (R.proj_zero _).mp h0
    rw [defect_apply,sub_eq_sub_iff_add_eq_add] at hm
    have he := congrArg z hm
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow,hz,mul_comm] at he
    exact (mul_right_cancel₀ (char_nz z _) he).symm
  choose f hf using R.onto q
  have h0 : z (f 0) = 1 := (ht _ 0 (by rw [hf,map_zero])).trans z.map_zero_eq_one
  have h1 (a b) : z (f (a+b)) = z (f a) * z (f b) := by
    rw [← z.map_add_eq_mul]
    exact ht _ _ (by rw [hf,map_add,hf,hf])
  exact ⟨⟨z ∘ f,h0,h1⟩, AddChar.ext _ _ (fun m => ht _ _ (hf _))⟩

def torusEquiv (p q : ℕ) [Fact p.Prime] :
    R.Points p q ≃ {z : AddChar (I → ℤ) (Bar p) // R.twisted q z} :=
  Equiv.ofBijective (fun x => ⟨R.value x,R.value_twisted x⟩)
    ⟨fun _ _ he => R.value_inj p q (congrArg Subtype.val he),
      fun ⟨y,hy⟩ => by obtain ⟨x,hx⟩ := R.value_pre y hy;exact ⟨x,Subtype.ext hx⟩⟩
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {K : Type} [Field K] [Fintype I]

def singleZ (i : I) : I → ℤ := Pi.single i 1

omit [Fintype I] in
theorem basis_sum {G : Type} [AddCommMonoid G] (χ : AddChar G K) (x : I → G) (s : Finset I) :
    χ (∑ i ∈ s, x i) = ∏ i ∈ s, χ (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem z_expansion (m : I → ℤ) : (∑ i, m i • singleZ i) = m := by
  funext j
  simp [singleZ,Pi.single_apply]

theorem char_expansion (z : AddChar (I → ℤ) K) (m : I → ℤ) :
    z m = ∏ i, z (singleZ i) ^ m i := by
  conv_lhs => rw [← z_expansion m,basis_sum]
  exact prod_congr rfl fun i _ => z.map_zsmul_eq_zpow _ _

def monom (x : I → Kˣ) : AddChar (I → ℤ) K where
  toFun m := ∏ i, (x i:K) ^ m i
  map_zero_eq_one' := by simp
  map_add_eq_mul' m n := by
    simp only [Pi.add_apply,zpow_add₀ (Units.ne_zero _) ]
    rw [prod_mul_distrib]

theorem monom_single (x : I → Kˣ) (i : I) :
    monom x (singleZ i) = x i := by
  change (∏ j, (x j:K) ^ ((Pi.single i 1 : I → ℤ) j)) = _
  rw [prod_eq_single i,Pi.single_eq_same,zpow_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zpow_zero]
  · simp

theorem monom_inj :
    Function.Injective (monom (I:=I) (K:=K)) := by
  intro x y h
  exact funext fun i => Units.ext (by rw [← monom_single x,← monom_single y,h])

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d s : ℕ} [Fintype I]

abbrev Tor (I : Type) (p d s : ℕ) [Fact p.Prime] := I → (Ext p d s)ˣ

def torChar (x : Tor I p d s) : AddChar (I → ℤ) (Bar p) where
  toFun m := (monom x m).val
  map_zero_eq_one' := by rw [AddChar.map_zero_eq_one];rfl
  map_add_eq_mul' a b := by rw [AddChar.map_add_eq_mul];rfl

theorem torChar_single (x : Tor I p d s) (i : I) :
    torChar x (singleZ i) = (x i:Ext p d s).val := by
  change (monom x _).val = _
  rw [monom_single]

theorem torChar_inj : Function.Injective (torChar (I:=I) (p:=p) (d:=d) (s:=s)) := by
  intro x y he
  apply monom_inj
  exact AddChar.ext _ _ (fun m => Subtype.ext (DFunLike.congr_fun he m))

theorem torChar_pre (hd : 1 ≤ d) (hs : 1 ≤ s) (z : AddChar (I → ℤ) (Bar p))
    (h : ∀ m, z m ^ (p^(d*s)) = z m) : ∃ x : Tor I p d s, torChar x = z := by
  let y (i) : Ext p d s := ⟨z (singleZ i),(mem_fqSubfield_of_pos hd hs).mpr (h _)⟩
  have hy (i) : y i ≠ 0 := fun he => char_nz z _ (congrArg Subtype.val he)
  let x := fun i => Units.mk0 (y i) (hy i)
  refine ⟨x,AddChar.ext _ _ (fun m => ?_)⟩
  rw [char_expansion (torChar x),char_expansion z]
  exact prod_congr rfl fun i _ => by rw [torChar_single];rfl

variable {S : Type} {F : Fan I S}
namespace Spin
variable (R : Spin F)

def splitMap (hd : 1 ≤ d) (hs : 1 ≤ s) (hl : R.l = 1)
    (x : Tor I p d s) : R.Points p (p^(d*s)) :=
  (R.torusEquiv _ _).symm ⟨torChar x,fun m => by
    rw [hl,one_apply_eq_self]
    exact (mem_fqSubfield_of_pos hd hs).mp (monom x m).property⟩

theorem split_val (hd : 1 ≤ d) (hs : 1 ≤ s) (hl : R.l = 1) (x : Tor I p d s) :
    R.value (R.splitMap hd hs hl x) = torChar x :=
  congrArg Subtype.val ((R.torusEquiv _ _).apply_symm_apply _)

theorem split_bij (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hs : 1 ≤ s) (hl : R.l = 1) :
    Function.Bijective (R.splitMap (p:=p) hd hs hl) := by
  constructor
  · intro x y h
    apply torChar_inj
    rw [← R.split_val hd hs hl,← R.split_val hd hs hl y,h]
  · intro x
    have h (m) := R.value_twisted x m
    simp only [hl,one_apply_eq_self] at h
    obtain ⟨y,hy⟩ := torChar_pre hd hs _ h
    exact ⟨y,R.value_inj _ _ ((R.split_val hd hs hl y).trans hy)⟩

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable {q d s : ℕ} (b : S → Bar p)
variable [Fintype S] (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B] (N : Model (F.D (ink b)) B)

def splitValue (x : Tor I p d s) : Bar p := ∑ e, b e * torChar x (F.ray e)

theorem phase_split (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hl : R.l = 1) (x : Tor I p d s) :
    (R.phasePt b hd hs h (R.splitMap hd hs hl x)).val =
      splitValue (F:=F) b x := by
  change (∑ e, R.strand b (R.splitMap hd hs hl x) e) = _
  simp only [splitValue,strand,R.split_val]

include ι in
theorem trace_sum (hd : 1 ≤ d) (hs : 1 ≤ s) (h : R.valid b (p^d))
    (hl : (R.l^s) = 1) (f : Tor I p d s → Ext p d s)
    (hf : ∀ x, (f x).val = splitValue (F:=F) b x) :
    LinearMap.trace ℂ_[p] _ (R.matrix (ink b) N d ^ s) =
      (-1:ℂ_[p])^Fintype.card I * ∑ x, phaseChar p d s (f x) := by
  let L := R.power s
  let _ := L.enumerate ι (Nat.mul_pos hd hs)
  rw [R.signed_power b ι N hd hs h hl,phaseSum,finsum_eq_sum_of_fintype]
  congr 1
  symm
  apply Fintype.sum_bijective _ (L.split_bij p hd hs hl)
  intro x
  apply congrArg
  exact Subtype.ext ((hf x).trans (L.phase_split b hd hs _ hl x).symm)

end Spin

end

end Toric

end

end TgfqtShortProof
