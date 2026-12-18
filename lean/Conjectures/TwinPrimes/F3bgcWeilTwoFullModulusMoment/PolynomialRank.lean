import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Germ Module
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module K V]

lemma stab_sub (F : ℕ → Submodule K V) (h : Monotone F)
    (hfd : ∀ j, FiniteDimensional K (F j)) (b : ℕ) (hb : ∀ j, finrank K (F j) ≤ b) :
    ∃ j, ∀ k, F k ≤ F j := by
  let r := fun j => finrank K (F j)
  have bd : BddAbove (Set.range r) := ⟨b,by rintro _ ⟨i,rfl⟩; exact hb i⟩
  obtain ⟨j,hj⟩ := Nat.sSup_mem (Set.range_nonempty r) bd
  refine ⟨j,fun k => ?_⟩
  rcases Nat.le_total k j with hkj|hjk
  · exact h hkj
  have hf := hfd k
  have hle : r k ≤ r j := hj.symm ▸ (le_csSup bd (Set.mem_range_self k))
  exact (Submodule.eq_of_le_of_finrank_eq (h hjk)
    (le_antisymm (Submodule.finrank_mono (h hjk)) hle)).ge

lemma saturation (D : RingT) (hD : D ≠ 0) {s : ℕ} (hd : D.natDegree ≤ s)
    (p : ℕ → (ι → RingT) →ₗ[K] V)
    (hw : ∀ j f, p (j+1) (D • f) = p j f)
    (A : ℕ → Module.End RingT (ι → RingT)) (ha : ∀ j, bounded (A j) s)
    (ht : ∀ j f, p j (diff D (A j) f) = 0) :
    ∃ T : Submodule K V, FiniteDimensional K T ∧ finrank K T ≤ Fintype.card ι * (s+1) ∧
      ∀ j f, p j f ∈ T := by
  let F (j : ℕ) := LinearMap.range ((p j).domRestrict (band ι (j*(s+1)+s)))
  have hF : Monotone F := by
    apply monotone_nat_of_le_succ
    rintro j _ ⟨f,rfl⟩
    have hm : D • f.val ∈ band ι ((j+1)*(s+1)+s) := by
      apply band_iff.mpr
      intro i
      rw [Pi.smul_apply,smul_eq_mul]
      refine natDegree_mul_le.trans ?_
      have hi := band_iff.mp f.property i
      rw [Nat.add_mul,one_mul]
      omega
    exact ⟨⟨D • f.val,hm⟩,hw j _⟩
  have hf (j : ℕ) : FiniteDimensional K (F j) := by
    have := band_finite ι (j*(s+1)+s)
    exact Module.Finite.range _
  have hb (j : ℕ) : finrank K (F j) ≤ Fintype.card ι * (s+1) :=
    ode_range D hD hd (A j) (ha j) _ (p j) (ht j)
  obtain ⟨l,hl⟩ := stab_sub F hF hf _ hb
  refine ⟨F l,hf l,hb l,fun j f => ?_⟩
  have hp (m : ℕ) : p (j+m) (D^m • f) = p j f := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_smul,← Nat.add_assoc,hw,ih]
  let m := ∑ i, (f i).natDegree
  have hm : D^m • f ∈ band ι ((j+m)*(s+1)+s) := by
    apply band_iff.mpr
    intro i
    rw [Pi.smul_apply,smul_eq_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow, Nat.add_mul, Nat.mul_add m, mul_one]
    have hi : (f i).natDegree ≤ m :=
      Finset.single_le_sum (f := fun i => (f i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hds := Nat.mul_le_mul_left m hd
    omega
  exact hl (j+m) ⟨⟨_,hm⟩,hp m⟩

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine Dwork
open scoped Classical
noncomputable section

def step (G q : BiPoly) := derivative (G*q) + G*derivative q

lemma step_bounds {G : BiPoly} (hm : G.Monic) (k : ℕ) (a : RingT) :
    (step G (C a * X^(k+1))).natDegree ≤ G.natDegree + k ∧
    (step G (C a * X^(k+1))).coeff (G.natDegree + k) =
      a * (↑(G.natDegree + k + 1 : ℕ) + ↑(k + 1 : ℕ)) := by
  have h := natDegree_C_mul_X_pow_le a (k+1)
  have hv : (derivative (C a * X^(k+1))).natDegree ≤ k :=
    (natDegree_derivative_le _).trans (by omega)
  have hw : (G*(C a * X^(k+1))).natDegree ≤ G.natDegree + (k+1) :=
    natDegree_mul_le.trans (Nat.add_le_add_left h _)
  constructor
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_derivative_le _).trans (by omega)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left hv _)
  · rw [step, coeff_add,coeff_derivative,Nat.add_assoc _ k 1,
      coeff_mul_add_eq_of_natDegree_le le_rfl h,
      coeff_mul_add_eq_of_natDegree_le le_rfl hv,coeff_derivative,coeff_C_mul_X_pow,
      ite_eq_left rfl, hm.coeff_natDegree]
    push_cast
    ring

lemma step_descend {G q : BiPoly} (hm : G.Monic) (hg : 0 < G.natDegree)
    (h : G.natDegree ≤ q.natDegree) :
    ∃ u : BiPoly, (q - step G u).natDegree < q.natDegree := by
  let k := q.natDegree - G.natDegree
  let N := (G.natDegree + k + 1) + (k+1)
  have hN : (N : K) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by unfold N; omega)
  let a := q.coeff q.natDegree * C ((N : K)⁻¹)
  have hq : G.natDegree + k = q.natDegree := Nat.add_sub_of_le h
  obtain ⟨h1,h2⟩ := step_bounds hm k a
  rw [hq] at h1
  rw [← Nat.cast_add,show G.natDegree + k + 1 + (k+1) = N from rfl,hq] at h2
  have he : a * (N : RingT) = q.coeff q.natDegree := by
    unfold a
    rw [mul_assoc,← map_natCast (C : K →+* RingT),← map_mul,inv_mul_cancel₀ hN,map_one,mul_one]
  rw [he] at h2
  refine ⟨C a * X^(k+1),lt_of_le_of_lt ?_ (Nat.sub_lt (hg.trans_le h) (by decide : 0 < 1))⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub]
  rcases (show q.natDegree ≤ n by omega).eq_or_lt with hh|hh
  · rw [← hh,h2,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt hh,coeff_eq_zero_of_natDegree_lt (h1.trans_lt hh),sub_self]

lemma gamma_ne_zero : dworkGamma 3 ≠ 0 := by
  intro he
  have h := gamma_norm_three
  rw [he,norm_zero] at h
  norm_num at h

variable {V : Type} [AddCommGroup V] [Module K V] {Φ : ℕ → ℕ → BiPoly →ₗ[K] V}
    {G : BiPoly} {D : RingT}

lemma step_zero (hp : PhiRelations Φ G D) (j : ℕ) (q : BiPoly) :
    Φ j 0 (step G q) = 0 := by
  have hx := hp.x j 0 (G*q)
  rw [show derivative G * (G*q) = G * (derivative G * q) by ring,
    hp.y,smul_smul, mul_div_cancel₀ _ gamma_ne_zero] at hx
  rw [step,map_add]
  rw [derivative_mul,map_add] at hx ⊢
  push_cast at hx
  linear_combination (norm := module) (2:K) • hx

lemma reduce_degree (hp : PhiRelations Φ G D) (hm : G.Monic) (hg : 0 < G.natDegree)
    (j : ℕ) (q : BiPoly) :
    ∃ u : BiPoly, u.natDegree < G.natDegree ∧ Φ j 0 u = Φ j 0 q := by
  by_cases h : q.natDegree < G.natDegree
  · exact ⟨q,h,rfl⟩
  obtain ⟨u,hu⟩ := step_descend hm hg (le_of_not_gt h)
  obtain ⟨w,hw,he⟩ := reduce_degree hp hm hg j (q - step G u)
  exact ⟨w,hw,he.trans (by rw [map_sub,step_zero hp,sub_zero])⟩
termination_by q.natDegree

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section

lemma dtBi_mul (p q : BiPoly) : dtBi (p*q) = dtBi p * q + p * dtBi q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  simp only [dtBi_coeff,coeff_mul,coeff_add,map_sum,derivative_mul,Finset.sum_add_distrib]

lemma dtBi_add (p q : BiPoly) : dtBi (p+q) = dtBi p + dtBi q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  simp only [dtBi_coeff,coeff_add,map_add]

lemma dtBi_C (a : RingT) : dtBi (C a) = C (derivative a) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  by_cases h : n = 0 <;> simp [dtBi_coeff,coeff_C,h]

lemma dtBi_X : dtBi X = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  by_cases h : 1 = n <;> simp [dtBi_coeff,coeff_X,h]

variable {ι : Type} (B : ι → RingT)
lemma dtBi_prod (s : Finset ι) :
    dtBi (∏ i ∈ s, (X + C (B i))) =
      ∑ i ∈ s, C (derivative (B i)) * (∏ j ∈ s.erase i, (X + C (B j))) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty]; simpa using dtBi_C (1 : RingT)
  | @insert i s hi ih =>
    rw [prod_insert hi,dtBi_mul,dtBi_add,dtBi_C,dtBi_X,zero_add,ih,
      sum_insert hi, erase_insert hi,mul_sum]
    apply congrArg ((C (derivative (B i)) * (∏ j ∈ s, (X + C (B j)))) + ·)
    apply Finset.sum_congr rfl
    intro l hl
    have hli : l ≠ i := ne_of_mem_of_not_mem hl hi
    have hn : i ∉ s.erase l := fun hh => hi (mem_of_mem_erase hh)
    rw [erase_insert_of_ne hli.symm,prod_insert hn]
    ring

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Germ FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] (B : ι → RingT)

def omitOne (i : ι) : BiPoly := ∏ l ∈ univ.erase i, (X + C (B l))
def omitTwo (i l : ι) : BiPoly := ∏ u ∈ (univ.erase i).erase l, (X + C (B u))
def delta (i : ι) := ∏ l ∈ univ.erase i, (B l - B i)

lemma roots_factor (i : ι) : (X + C (B i)) * omitOne B i = biRoots B :=
  Finset.mul_prod_erase univ (fun l => X + C (B l)) (mem_univ i)

lemma omit_factor (i l : ι) (hl : l ≠ i) :
    (X + C (B l)) * omitTwo B i l = omitOne B i :=
  Finset.mul_prod_erase (univ.erase i) (fun l => X + C (B l)) (mem_erase.mpr ⟨hl,mem_univ l⟩)

lemma omit_symm (i l : ι) : omitTwo B i l = omitTwo B l i := by
  rw [omitTwo,omitTwo,Finset.erase_right_comm]

lemma omit_diff (i l : ι) (hl : l ≠ i) :
    C (B l - B i) * omitTwo B i l = omitOne B i - omitOne B l := by
  rw [← omit_factor B i l hl,← omit_factor B l i hl.symm,omit_symm B l i,map_sub]
  ring

lemma omit_mul (i l : ι) (hl : l ≠ i) :
    omitOne B i * omitOne B l = biRoots B * omitTwo B i l := by
  rw [← omit_factor B i l hl,← roots_factor B l]
  ring

lemma roots_monic : (biRoots B).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

lemma roots_degree : (biRoots B).natDegree = Fintype.card ι := by
  rw [biRoots,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

lemma omit_degree (i : ι) : (omitOne B i).natDegree = Fintype.card ι - 1 := by
  rw [omitOne,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

lemma omit_eval_same (i : ι) : eval (-B i) (omitOne B i) = delta B i := by
  rw [omitOne,delta,eval_prod]
  apply Finset.prod_congr rfl
  intro l _
  rw [eval_add,eval_C,eval_X,sub_eq_add_neg,add_comm]

lemma omit_eval_other (i l : ι) (hl : l ≠ i) : eval (-B i) (omitOne B l) = 0 := by
  rw [← omit_factor B l i hl.symm,eval_mul,eval_add,eval_C,eval_X,neg_add_cancel,zero_mul]

lemma delta_ne (hb : Function.Injective B) (i : ι) : delta B i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun l hl => sub_ne_zero.mpr (hb.ne (mem_erase.mp hl).1)

lemma dx_roots : derivative (biRoots B) = ∑ i, omitOne B i := by
  rw [biRoots, derivative_prod_finset]
  simp [omitOne]

lemma dx_omit (i : ι) : derivative (omitOne B i) = ∑ l ∈ univ.erase i, omitTwo B i l := by
  rw [omitOne, derivative_prod_finset]
  simp [omitTwo]

lemma interp (hb : Function.Injective B) (q : BiPoly) (hq : q.natDegree < Fintype.card ι)
    (D : RingT) (u : ι → RingT) (hu : ∀ i, delta B i * u i = D) :
    C D * q = ∑ i, C (u i * eval (-B i) q) * omitOne B i := by
  have hi : Function.Injective (fun i => -B i) := fun i l h => hb (neg_injective h)
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ hi (fun i => ?_) (max_lt ?_ ?_)
  · rw [eval_mul, eval_C,eval_finsetSum,Finset.sum_eq_single i]
    · rw [eval_mul,eval_C,omit_eval_same,← hu i]
      ring
    · intro l _ hn
      rw [eval_mul,omit_eval_other B i l hn,mul_zero]
    · simp
  · exact (natDegree_C_mul_le _ _).trans_lt hq
  · have hp : 0 < Fintype.card ι := Nat.zero_lt_of_lt hq
    apply lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0 < 1))
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_le _ _).trans (omit_degree B i).le

lemma dvd_line {A : Type} [CommRing A] [IsDomain A] (a c : A) (f g : A[X])
    (h : eval (-a) f = c) (P : A[X]) (hp : (X+C a)*g = P) :
    P ∣ f*g-C c*g := by
  have he : X - C (-a) ∣ f - C c := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,h,eval_C,sub_self]
  rw [map_neg,sub_neg_eq_add] at he
  rw [← hp,← sub_mul]
  exact mul_dvd_mul_right he _

lemma dx_delta (i : ι) :
    biRoots B ∣ derivative (biRoots B) * omitOne B i - C (delta B i) * omitOne B i := by
  refine dvd_line (B i) _ _ _ ?_ _ (roots_factor B i)
  rw [dx_roots,eval_finsetSum,Finset.sum_eq_single i]
  · exact omit_eval_same B i
  · exact fun l _ hl => omit_eval_other B i l hl
  · simp

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine Dwork
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {B : ι → RingT} {V : Type} [AddCommGroup V] [Module K V]
    {Φ : ℕ → ℕ → BiPoly →ₗ[K] V} {D : RingT}

def gen (B : ι → RingT) (Φ : ℕ → ℕ → BiPoly →ₗ[K] V) (j : ℕ) :
    (ι → RingT) →ₗ[K] V where
  toFun f := ∑ i, Φ j 0 (C (f i) * omitOne B i)
  map_add' f g := by simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' a f := by
    simp only [RingHom.id_apply,Pi.smul_apply,← smul_C,smul_mul_assoc,map_smul,smul_sum]

lemma gen_w (hp : PhiRelations Φ (biRoots B) D) (j : ℕ) (f : ι → RingT) :
    gen B Φ (j+1) (D • f) = gen B Φ j f := by
  change (∑ i, Φ (j+1) 0 (C (D * f i) * omitOne B i)) = ∑ i, Φ j 0 (C (f i) * omitOne B i)
  simp only [map_mul,mul_assoc,hp.w]

lemma gen_zero (hp : PhiRelations Φ (biRoots B) D) (hb : Function.Injective B)
    (he : 0 < Fintype.card ι) (hd : ∀ i, delta B i ∣ D)
    (j : ℕ) (q : BiPoly) : ∃ f, Φ j 0 q = gen B Φ (j+1) f := by
  choose u hu using hd
  obtain ⟨v,hv,hq⟩ := reduce_degree hp (roots_monic B) ((roots_degree B).symm ▸ he) j q
  rw [roots_degree] at hv
  refine ⟨fun i => u i * eval (-B i) v, ?_⟩
  rw [← hq,← hp.w,interp B hb v hv D u (fun i => (hu i).symm),map_sum]
  rfl

lemma bezout (hb : Function.Injective B) (he : 0 < Fintype.card ι)
    (hd : ∀ i, delta B i ∣ D) :
    ∃ u v : BiPoly, C D * C D = derivative (biRoots B) * u + biRoots B * v := by
  choose a ha using hd
  let u := ∑ i, C (a i) * C (a i) * omitOne B i
  have hu : biRoots B ∣ derivative (biRoots B) * u - C D * C D := by
    have heq : C D = ∑ i, C (a i) * omitOne B i := by
      simpa using interp B hb 1 (by simpa using he) D a (fun i => (ha i).symm)
    unfold u
    nth_rw 2 [heq]
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have heq' : C D = C (delta B i) * C (a i) := by rw [← map_mul,← ha i]
    rw [heq']
    convert dvd_mul_of_dvd_right (dx_delta B i) (C (a i) * C (a i)) using 1
    ring
  obtain ⟨v,hv⟩ := hu
  refine ⟨u,-v,?_⟩
  rw [show biRoots B * -v = -(biRoots B * v) by ring,← hv]
  ring

lemma gen_all (hp : PhiRelations Φ (biRoots B) D) (hb : Function.Injective B)
    (he : 0 < Fintype.card ι) (hd : ∀ i, delta B i ∣ D)
    (T : Submodule K V) (ht : ∀ j f, gen B Φ j f ∈ T) (j m : ℕ) (q : BiPoly) :
    Φ j m q ∈ T := by
  induction m generalizing j q with
  | zero =>
    obtain ⟨f,hf⟩ := gen_zero hp hb he hd j q
    rw [hf]
    exact ht _ _
  | succ m ih =>
    obtain ⟨u,v,hu⟩ := bezout hb he hd
    rw [← hp.w j,← hp.w (j+1),← mul_assoc,hu,add_mul,mul_assoc,mul_assoc,
      map_add,hp.y]
    refine T.add_mem ?_ (T.smul_mem _ (ih _ _))
    have hx := hp.x (j+1+1) m (u*q)
    have hm := T.smul_mem (dworkGamma 3)⁻¹ (T.neg_mem (ih (j+1+1) (derivative (u*q))))
    rw [← eq_neg_of_add_eq_zero_right hx, inv_smul_smul₀ gamma_ne_zero] at hm
    exact hm

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine Dwork
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {B : ι → RingT} {V : Type} [AddCommGroup V] [Module K V]
    {Φ : ℕ → ℕ → BiPoly →ₗ[K] V} {D : RingT}

def moving (B : ι → RingT) (i : ι) :=
  dtBi (omitOne B i) - C (derivative (B i)) * derivative (omitOne B i)

lemma moving_eq (B : ι → RingT) (i : ι) :
    moving B i = ∑ l ∈ univ.erase i, C (derivative (B l - B i)) * omitTwo B i l := by
  rw [moving,dx_omit,show dtBi (omitOne B i) =
    ∑ l ∈ univ.erase i, C (derivative (B l))*omitTwo B i l from dtBi_prod B _,
    mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [map_sub,map_sub,sub_mul]

lemma move_product (B : ι → RingT) (i : ι) (a : RingT) :
    dtBi (biRoots B) * (C a * omitOne B i) =
      derivative (biRoots B) * (C (derivative (B i)) * (C a * omitOne B i)) +
        biRoots B * (C a * moving B i) := by
  rw [← roots_factor B i,dtBi_mul,dtBi_add,dtBi_X,dtBi_C,derivative_mul,derivative_add,
    derivative_C,derivative_X,moving]
  ring

lemma move_diff (B : ι → RingT) (i : ι) (a : RingT) :
    dtBi (C a * omitOne B i) =
      derivative (C (derivative (B i)) * (C a * omitOne B i)) +
        C (derivative a) * omitOne B i + C a * moving B i := by
  rw [dtBi_mul,dtBi_C,derivative_mul,derivative_mul,derivative_C,derivative_C,moving]
  ring

lemma move_phi (hp : PhiRelations Φ (biRoots B) D) (j : ℕ) (i : ι) (a : RingT) :
    Φ j 0 (C (derivative a) * omitOne B i) + (1/2 : K) • Φ j 0 (C a * moving B i) =
    ((j:K)+1) • Φ (j+1) 0 (C (derivative D * a)*omitOne B i) := by
  have h := hp.t j 0 (C a * omitOne B i)
  have hx := hp.x j 0 (C (derivative (B i)) * (C a * omitOne B i))
  rw [move_diff,move_product,map_add,map_add,map_add,smul_add,hp.y,
    smul_smul,mul_div_cancel₀ _ gamma_ne_zero] at h
  rw [map_mul C (derivative D) a, mul_assoc (C (derivative D))]
  push_cast at h
  linear_combination (norm := module) h - hx

end
end FullMoment.Connection

namespace FullMoment.Forms
open Finset Dwork FullMoment.Germ TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

open MvPolynomial

abbrev encodeIdx (m : Index I) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm m

def polySeq : MvPolynomial I K →ₗ[K] PowerSeriesCoeffs I where
  toFun q u := q.coeff (encodeIdx u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma polySeq_monomial (m : I →₀ ℕ) (c : K) : polySeq (monomial m c) = Pi.single (⇑m) c := by
  funext u
  change (monomial m c).coeff (encodeIdx u) = _
  have h : m = encodeIdx u ↔ u = ⇑m := by
    constructor
    · rintro rfl
      rfl
    rintro rfl
    exact (Finsupp.equivFunOnFinite.symm_apply_apply m).symm
  rw [coeff_monomial]
  by_cases hu : u = ⇑m <;> simp [h,hu]

lemma polySeq_mov (m : Index I) (a : K) (q : MvPolynomial I K) :
    polySeq (monomial (encodeIdx m) a * q) = a • rawMov m (polySeq q) := by
  funext u
  change (monomial _ _ * q).coeff (encodeIdx u) =
    a * (if m ≤ u then q.coeff (encodeIdx (u-m)) else 0)
  rw [coeff_monomial_mul']
  have h : encodeIdx m ≤ encodeIdx u ↔ m ≤ u := Iff.rfl
  have e : encodeIdx u - encodeIdx m = encodeIdx (u-m) := by ext; rfl
  simp [h, e, mul_ite]

lemma polySeq_theta (i : I) (q : MvPolynomial I K) (u : Index I) :
    polySeq (X i * pderiv i q) u = (u i:K) * polySeq q u := by
  rw [q.as_sum, map_sum, mul_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [X_mul_pderiv_monomial, map_nsmul, Pi.smul_apply, nsmul_eq_mul, polySeq_monomial]
  by_cases hu : u = ⇑m <;> simp [hu]

lemma polySeq_down (i : I) (q : MvPolynomial I K) :
    rawDown i (polySeq (X i * q)) = polySeq q := by
  funext u
  change (X i * q).coeff (encodeIdx (u+coord i)) = q.coeff (encodeIdx u)
  have e : encodeIdx (u+coord i) = Finsupp.single i 1 + encodeIdx u := by
    ext j
    by_cases hj : j = i <;> simp [encodeIdx, coord, hj, add_comm]
  rw [e, coeff_X_mul]

lemma polySeq_phase (b : J → K) (W : J → Index I) (q : MvPolynomial I K) (i : I) :
    polySeq (dworkGamma 3 • (X i * pderiv i (phaseForm b W) * q)) =
      ∑ j, ((W j i:K)*(dworkGamma 3*b j)) • rawMov (W j) (polySeq q) := by
  rw [phaseForm, map_sum, mul_sum, sum_mul, smul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [X_mul_pderiv_monomial, smul_mul_assoc, map_smul, map_nsmul, polySeq_mov]
  change dworkGamma 3 • (W j i • (b j • _)) = _
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul, mul_left_comm, mul_assoc]

lemma polySeq_plain (T : Finset I) (b : J → K) (W : J → Index I) (q : MvPolynomial I K)
    (i : I) : polySeq (X i * pderiv i q + half 3 T i • q +
        dworkGamma 3 • (X i * pderiv i (phaseForm b W) * q)) =
      rawPlain T b W i (polySeq q) := by
  rw [map_add, polySeq_phase, rawPlain, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  funext u
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, polySeq_theta, ← add_mul]
  rfl

lemma polySeq_OC (q : MvPolynomial I K) : Affine.OC total (polySeq q) := by
  refine ⟨1/2,∑ m ∈ q.support, ‖q.coeff m‖ / (1/2:ℝ)^(total (⇑m)), by norm_num,
    by norm_num, by positivity, fun u => ?_⟩
  change ‖q.coeff (encodeIdx u)‖ ≤ _
  by_cases hu : encodeIdx u ∈ q.support
  · apply (div_le_iff₀ (by positivity : 0 < (1/2:ℝ)^(total u))).mp
    exact single_le_sum (f := fun m : I →₀ ℕ => ‖q.coeff m‖ / (1/2:ℝ)^(total (⇑m)))
      (fun _ _ => by positivity) hu
  · rw [notMem_support_iff.mp hu, norm_zero]
    positivity

abbrev PolySix := MvPolynomial (Fin 6) K

variable {V : Type} [AddCommGroup V] [Module K V]

structure PolyRelations (π : PolySix →ₗ[K] V) (T : Finset (Fin 6)) (P : PolySix) : Prop where
  ord (i : Fin 6) (hi : i ∉ T) (q : PolySix) :
    π (pderiv i q) + dworkGamma 3 • π (pderiv i P * q) = 0
  tor (i : Fin 6) (hi : i ∈ T) (q : PolySix) :
    π (X i * pderiv i q) + (1/2:K) • π q + dworkGamma 3 • π (X i * pderiv i P * q) = 0

variable (T : Finset (Fin 6)) (b : J → K) (W : J → Index (Fin 6)) (e : Order (Fin 6))

def polyQuot : PolySix →ₗ[K] Raw (Fin 6) 6 ⧸ daggerBoundaries T ∅ b W e 6 :=
  (daggerBoundaries T ∅ b W e 6).mkQ.comp (LinearMap.pi fun _ => polySeq)

lemma polyQuot_range : polynomialClasses T ∅ b W e ≤ LinearMap.range (polyQuot T b W e) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,rfl⟩
  refine ⟨monomial (encodeIdx u) 1,?_⟩
  change (daggerBoundaries T ∅ b W e 6).mkQ (fun _ => polySeq (monomial (encodeIdx u) 1)) =
    (daggerBoundaries T ∅ b W e 6).mkQ (fun _ => Pi.single u (1:K))
  rw [polySeq_monomial]
  rfl

lemma polyQuot_boundary (i : Fin 6) (q : PolySix) :
    (daggerBoundaries T ∅ b W e 6).mkQ (fun _ => rawMixed T ∅ b W i (polySeq q)) = 0 := by
  let s : Level (Fin 6) 5 := ⟨univ.erase i, by simp⟩
  let y : Raw (Fin 6) 5 := fun u =>
    if u = s then sign e s.val i • polySeq q else 0
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine (daggerBoundaries_succ_iff (d := 5) _).mpr ⟨y,?_,?_⟩
  · intro u
    unfold y
    split
    · exact (polySeq_OC q).const _
    · exact Affine.OC.zero _
  funext t
  have ht : t.val = univ := Finset.eq_univ_of_card _ (by rw [t.property,Fintype.card_fin])
  have hcoeff : rawCoeff T ∅ b W e t.val s.val = sign e s.val i • rawMixed T ∅ b W i := by
    rw [rawCoeff, sum_eq_single_of_mem i (mem_univ _)]
    · refine ite_eq_left ⟨notMem_erase _ _, ht.trans ?_⟩
      ext j
      by_cases hj : j = i <;> simp [hj,s]
    · intro j _ hj
      simp [s,hj]
  rw [rawDiff, matrixD_apply, sum_eq_single_of_mem s (mem_univ _)]
  · rw [hcoeff, LinearMap.smul_apply, show y s = sign e s.val i • polySeq q by simp [y],
      map_smul, smul_smul, sign, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · intro u _ hu
    simp [y,hu]

lemma polyQuot_relations : PolyRelations (polyQuot T b W e) T (phaseForm b W) := by
  constructor
  · intro i hi q
    have h : rawMixed T ∅ b W i (polySeq q) =
        polySeq (pderiv i q + dworkGamma 3 • (pderiv i (phaseForm b W) * q)) := by
      rw [rawMixed, ite_eq_right (notMem_empty _), ite_eq_right hi, LinearMap.comp_apply,
        ← polySeq_plain, half, ite_eq_right hi, zero_smul, add_zero,
        mul_assoc, ← mul_smul_comm, ← mul_add, polySeq_down]
    have he := polyQuot_boundary T b W e i q
    rw [h] at he
    rw [← map_smul, ← map_add]
    exact he
  · intro i hi q
    have he := polyQuot_boundary T b W e i q
    rw [rawMixed, ite_eq_right (notMem_empty _), ite_eq_left hi, ← polySeq_plain, half, ite_eq_left hi] at he
    rw [← map_smul, ← map_add, ← map_smul, ← map_add]
    exact he

end
end FullMoment.Forms

namespace FullMoment.Forms
open Finset Dwork FullMoment.Germ TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module K V]

open MvPolynomial

def biEval : Affine.BiPoly →+* PolySix :=
  Polynomial.eval₂RingHom (Polynomial.aeval (X 0 : PolySix)).toRingHom (X 1)

lemma biEval_C (c : Polynomial K) : biEval (Polynomial.C c) = Polynomial.aeval (X 0) c :=
  by change Polynomial.eval₂ _ _ _ = _; rw [Polynomial.eval₂_C]; rfl

lemma biEval_X : biEval Polynomial.X = X 1 := by
  change Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_X]

lemma biEval_roots (B : ι → Polynomial K) : biEval (biRoots B) = rootsAt 0 1 B := by
  simp only [biRoots, map_prod, map_add, biEval_C, biEval_X, rootsAt]

lemma biEval_smul (a : K) (q : Affine.BiPoly) : biEval (a • q) = a • biEval q := by
  rw [Algebra.smul_def, Algebra.smul_def]
  change biEval (Polynomial.C (Polynomial.C a) * q) = C a * _
  rw [map_mul, biEval_C, Polynomial.aeval_C]
  rfl

lemma pderiv_uni_base (c : Polynomial K) :
    pderiv 0 (Polynomial.aeval (X 0 : PolySix) c) =
      Polynomial.aeval (X 0) (Polynomial.derivative c) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp [pderiv_X, mul_assoc]

lemma pderiv_bi_zero {i : Fin 6} (ht : 0 ≠ i) (hx : 1 ≠ i) (q : Affine.BiPoly) :
    pderiv i (biEval q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, zero_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, biEval_C, map_pow, biEval_X,
      pderiv_mul, pderiv_uni_zero ht, pderiv_pow, pderiv_X_of_ne hx, zero_mul,
      mul_zero, mul_zero, zero_add]

lemma pderiv_bi_x (q : Affine.BiPoly) :
    pderiv 1 (biEval q) = biEval (Polynomial.derivative q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    have ht : (0 : Fin 6) ≠ 1 := by decide
    simp only [map_mul, biEval_C, map_pow, biEval_X, pderiv_mul, pderiv_uni_zero ht,
      zero_mul, zero_add, pderiv_pow, pderiv_X_self, mul_one, map_natCast, mul_assoc]

lemma dtBi_add' (p q : Affine.BiPoly) : dtBi (p + q) = dtBi p + dtBi q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  rw [dtBi_coeff, Polynomial.coeff_add, Polynomial.coeff_add, dtBi_coeff, dtBi_coeff, map_add]

lemma dtBi_monomial' (n : ℕ) (a : Polynomial K) :
    dtBi (Polynomial.monomial n a) = Polynomial.monomial n (Polynomial.derivative a) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  rw [dtBi_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases h : n = x <;> simp [h]

lemma pderiv_bi_t (q : Affine.BiPoly) :
    pderiv 0 (biEval q) = biEval (dtBi q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, dtBi_add', map_add, hp, hq]
  | monomial n a =>
    rw [dtBi_monomial', ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    have hx : (1 : Fin 6) ≠ 0 := by decide
    simp only [map_mul, biEval_C, map_pow, biEval_X, pderiv_mul, pderiv_uni_base,
      pderiv_pow, pderiv_X_of_ne hx, mul_zero, add_zero]

lemma sixOver_x (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 1 (sixOver B D) = X 2 * biEval (Polynomial.derivative (biRoots B)) := by
  have ht : (0 : Fin 6) ≠ 1 := by decide
  simp only [sixOver_expr, ← biEval_roots, map_add, map_sub, pderiv_mul, pderiv_bi_x,
    pderiv_uni_zero ht, pderiv_one]
  simp [pderiv_X]

lemma sixOver_t (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 0 (sixOver B D) =
      X 2 * biEval (dtBi (biRoots B)) + X 5 * (X 4 * Polynomial.aeval (X 0) (Polynomial.derivative D)) := by
  simp only [sixOver_expr, ← biEval_roots, map_add, map_sub, pderiv_mul, pderiv_bi_t,
    pderiv_uni_base, pderiv_one]
  simp [pderiv_X]

def repSix (j m : ℕ) (q : Affine.BiPoly) : PolySix := X 4^j * X 2^m * biEval q

def phiSix (π : PolySix →ₗ[K] V) (j m : ℕ) : Affine.BiPoly →ₗ[K] V where
  toFun q := π (repSix j m q)
  map_add' p q := by rw [repSix, map_add, mul_add, map_add]; rfl
  map_smul' a q := by rw [repSix, biEval_smul, mul_smul_comm, map_smul]; rfl

lemma phiSix_apply (π : PolySix →ₗ[K] V) (j m : ℕ) (q : Affine.BiPoly) :
    phiSix π j m q = π (repSix j m q) := rfl

lemma repSix_w (j m : ℕ) (q : Affine.BiPoly) (D : Polynomial K) :
    repSix (j+1) m (Polynomial.C D * q) =
      X 4 * Polynomial.aeval (X 0) D * repSix j m q := by
  rw [repSix, map_mul, biEval_C, pow_succ, repSix]
  ring

lemma repSix_y (j m : ℕ) (q G : Affine.BiPoly) :
    repSix j (m+1) (G * q) = X 2 * biEval G * repSix j m q := by
  rw [repSix, map_mul, pow_succ, repSix]
  ring

lemma repSix_ord (j m : ℕ) (q p : Affine.BiPoly) (i : Fin 6)
    (hw : (4 : Fin 6) ≠ i) (hy : (2 : Fin 6) ≠ i) (hd : pderiv i (biEval q) = biEval p) :
    pderiv i (repSix j m q) = repSix j m p := by
  simp only [repSix, pderiv_mul, pderiv_pow, pderiv_X_of_ne hw, pderiv_X_of_ne hy, hd,
    mul_zero, zero_mul, add_zero, zero_add]

lemma repSix_zero (j m : ℕ) (q : Affine.BiPoly) (i : Fin 6)
    (hw : (4 : Fin 6) ≠ i) (hy : (2 : Fin 6) ≠ i) (ht : (0 : Fin 6) ≠ i)
    (hx : (1 : Fin 6) ≠ i) : pderiv i (repSix j m q) = 0 := by
  simp only [repSix, pderiv_mul, pderiv_pow, pderiv_X_of_ne hw, pderiv_X_of_ne hy,
    pderiv_bi_zero ht hx, mul_zero, zero_mul, zero_add]

lemma repSix_log_w (j m : ℕ) (q : Affine.BiPoly) :
    X 4 * pderiv 4 (repSix j m q) = j • repSix j m q := by
  have ht : (0 : Fin 6) ≠ 4 := by decide
  have hx : (1 : Fin 6) ≠ 4 := by decide
  have hy : (2 : Fin 6) ≠ 4 := by decide
  rw [repSix, pderiv_mul, pderiv_bi_zero ht hx, mul_zero, add_zero,
    pderiv_mul, pderiv_pow (f := X 2), pderiv_X_of_ne hy, mul_zero, mul_zero, add_zero,
    ← mul_assoc, ← mul_assoc, X_mul_pderiv_power, smul_mul_assoc, smul_mul_assoc]

lemma repSix_log_y (j m : ℕ) (q : Affine.BiPoly) :
    X 2 * pderiv 2 (repSix j m q) = m • repSix j m q := by
  have ht : (0 : Fin 6) ≠ 2 := by decide
  have hx : (1 : Fin 6) ≠ 2 := by decide
  have hw : (4 : Fin 6) ≠ 2 := by decide
  rw [repSix, pderiv_mul, pderiv_bi_zero ht hx, mul_zero, add_zero,
    pderiv_mul, pderiv_pow (f := X 4), pderiv_X_of_ne hw, mul_zero, zero_mul, zero_add,
    ← mul_assoc, mul_left_comm (X 2), X_mul_pderiv_power, mul_smul_comm, smul_mul_assoc]

lemma gamma_nonzero_six : dworkGamma 3 ≠ 0 := norm_pos_iff.mp (gamma_pos 3)

variable {π : PolySix →ₗ[K] V} {B : ι → Polynomial K} {D : Polynomial K}

lemma PolyRelations.reduceV (h : PolyRelations π sixMask (sixOver B D)) (q : PolySix) :
    dworkGamma 3 • π (X 5 * q) =
      π (X 5 * pderiv 5 q) - π (X 4 * pderiv 4 q) := by
  have hv := h.ord 5 (by decide) (X 5 * q)
  have hw := h.ord 4 (by decide) (X 4 * q)
  have hmov : (X 4 * Polynomial.aeval (X 0) D - 1) * (X 5 * q) =
      X 5 * Polynomial.aeval (X 0) D * (X 4 * q) - X 5 * q := by ring
  rw [pderiv_mul, pderiv_X_self, one_mul, map_add, sixOver_v, hmov, map_sub, smul_sub] at hv
  rw [pderiv_mul, pderiv_X_self, one_mul, map_add, sixOver_w] at hw
  apply sub_eq_zero.mp
  convert congrArg₂ (fun a b : V => a - b) hw hv using 1 <;> abel

lemma PolyRelations.reduceZ (h : PolyRelations π sixMask (sixOver B D)) (q : PolySix) :
    dworkGamma 3 • π (X 3 * q) =
      π (X 3 * pderiv 3 q) + (1/2:K) • π q := by
  have hz := h.tor 3 (by decide) q
  rw [sixOver_z, mul_neg_one, neg_mul, map_neg, smul_neg, ← sub_eq_add_neg] at hz
  exact (sub_eq_zero.mp hz).symm

lemma PolyRelations.phi (h : PolyRelations π sixMask (sixOver B D)) :
    PhiRelations (phiSix π) (biRoots B) D := by
  constructor
  · intro j m q
    have hv := h.ord 5 (by decide) (repSix j m q)
    rw [repSix_zero _ _ _ _ (by decide) (by decide) (by decide) (by decide),
      map_zero, zero_add, sixOver_v, sub_mul, one_mul, ← repSix_w, map_sub] at hv
    exact sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left gamma_nonzero_six)
  · intro j m q
    have hy := h.tor 2 (by decide) (repSix j m q)
    rw [repSix_log_y, map_nsmul, ← Nat.cast_smul_eq_nsmul K, ← add_smul,
      sixOver_y, ← biEval_roots, ← repSix_y] at hy
    apply smul_right_injective V gamma_nonzero_six
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ gamma_nonzero_six, neg_smul]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hy)
  · intro j m q
    have hx := h.ord 1 (by decide) (repSix j m q)
    rw [repSix_ord _ _ _ _ _ (by decide) (by decide) (pderiv_bi_x q), sixOver_x,
      ← repSix_y] at hx
    exact hx
  · intro j m q
    have ht := h.ord 0 (by decide) (repSix j m q)
    rw [repSix_ord _ _ _ _ _ (by decide) (by decide) (pderiv_bi_t q), sixOver_t, add_mul,
      ← repSix_y, mul_assoc (X 5), ← repSix_w, map_add, smul_add, h.reduceV,
      repSix_zero _ _ _ _ (by decide) (by decide) (by decide) (by decide), mul_zero, map_zero,
      zero_sub, repSix_log_w, map_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_add, Nat.cast_one,
      ← add_assoc, ← sub_eq_add_neg] at ht
    exact sub_eq_zero.mp ht

lemma PolyRelations.span_power (h : PolyRelations π sixMask (sixOver B D))
    (U : Submodule K V) (j m : ℕ) (q : Affine.BiPoly) (hq : π (repSix j m q) ∈ U)
    (l i : ℕ) : π (X 3^l * (X 5^i * repSix j m q)) ∈ U := by
  have hm {v : V} (hv : dworkGamma 3 • v ∈ U) : v ∈ U := by
    simpa only [inv_smul_smul₀ gamma_nonzero_six] using U.smul_mem (dworkGamma 3)⁻¹ hv
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    induction i with
    | zero => simpa only [pow_zero,one_mul] using hq
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      apply hm
      rw [h.reduceV, pderiv_mul, repSix_zero _ _ _ _ (by decide) (by decide) (by decide)
        (by decide), mul_zero, add_zero, ← mul_assoc, X_mul_pderiv_power, smul_mul_assoc,
        map_nsmul, pderiv_mul, pderiv_pow, pderiv_X_of_ne (show (5 : Fin 6) ≠ 4 by decide),
        mul_zero, zero_mul, zero_add, mul_left_comm (X 4), repSix_log_w, mul_smul_comm,
        map_nsmul]
      exact U.sub_mem (U.toAddSubmonoid.nsmul_mem ih _) (U.toAddSubmonoid.nsmul_mem ih _)
  | succ l ih =>
    have hz : pderiv 3 (X 5^i * repSix j m q) = 0 := by
      rw [pderiv_mul, repSix_zero _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        pderiv_pow, pderiv_X_of_ne (show (5 : Fin 6) ≠ 3 by decide), mul_zero, zero_mul,
        mul_zero, zero_add]
    rw [pow_succ', mul_assoc]
    apply hm
    rw [h.reduceZ, pderiv_mul, hz, mul_zero, add_zero, ← mul_assoc, X_mul_pderiv_power,
      smul_mul_assoc, map_nsmul]
    exact U.add_mem (U.toAddSubmonoid.nsmul_mem ih _) (U.smul_mem _ ih)

lemma repSix_monomial (u : Fin 6 →₀ ℕ) (a : K) :
    monomial u a = X 3^(u 3) * (X 5^(u 5) *
      repSix (u 4) (u 2) (Polynomial.C (Polynomial.C a * Polynomial.X^(u 0)) *
        Polynomial.X^(u 1))) := by
  rw [repSix, map_mul, map_pow, biEval_X, biEval_C, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X]
  change monomial u a = X 3^(u 3) * (X 5^(u 5) *
      (X 4^(u 4) * X 2^(u 2) * (C a * X 0^(u 0) * X 1^(u 1))))
  rw [C_mul_X_pow_eq_monomial]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, mul_one]
  apply congrArg (fun v : Fin 6 →₀ ℕ => monomial v a)
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [Finsupp.single_apply]

lemma PolyRelations.span (h : PolyRelations π sixMask (sixOver B D)) :
    LinearMap.range π ≤ Submodule.span K {v | ∃ j m q, phiSix π j m q = v} := by
  rintro _ ⟨p,rfl⟩
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun u _ => ?_)
  rw [repSix_monomial]
  refine h.span_power _ _ _ _ ?_ _ _
  refine Submodule.subset_span ?_
  exact ⟨_,_,_,rfl⟩

theorem polynomialClasses_six {J : Type} [Fintype J] {b : J → K}
    {W : J → Index (Fin 6)} (e : Order (Fin 6)) (hP : phaseForm b W = sixOver B D) :
    ∃ Φ : ℕ → ℕ → Affine.BiPoly →ₗ[K] Raw (Fin 6) 6 ⧸ daggerBoundaries sixMask ∅ b W e 6,
      PhiRelations Φ (biRoots B) D ∧
      polynomialClasses sixMask ∅ b W e ≤ Submodule.span K {v | ∃ j m q, Φ j m q = v} := by
  have h := polyQuot_relations sixMask b W e
  rw [hP] at h
  exact ⟨_, h.phi, (polyQuot_range sixMask b W e).trans h.span⟩



end
end FullMoment.Forms
