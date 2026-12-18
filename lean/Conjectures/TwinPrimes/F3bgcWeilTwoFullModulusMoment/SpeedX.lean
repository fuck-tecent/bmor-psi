import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedVW

namespace FullMoment.Window
open Filter Topology Finset FullMoment.Affine
open scoped Classical
noncomputable section
variable {I J : Type} {d u : I → ℕ} {e : J → ℕ} {T : (I → K) →ₗ[K] (J → K)}
    {r s C q : ℝ} {B : ℕ} {x : I → K} {y : J → K}
def LocalInverse (T : (I → K) →ₗ[K] (J → K)) (u : I → ℕ) (e : J → ℕ) (B : ℕ) : Prop :=
  ∀ (j : J) (n : ℕ), ∃ f, Cut u (e j+B*(n+1)) f ∧
    Small ((1/3:ℝ)^n) (Pi.single j 1 - T f)

lemma LocalInverse.approx (hi : LocalInverse T u e B) (hB : 0 < B)
    (he : Tendsto e cofinite atTop) (hr : 0 < r) (hs : r < 1) (hrB : 1/3 ≤ r^B)
    (hc : 0 ≤ C) (hy : ∀ j, ‖y j‖ ≤ C * r^(e j)) (N : ℕ) :
    ∃ f, Cut u (N+2*B) f ∧ Small (C*r^N) (y - T f) := by
  let m := fun j => (N-e j)/B + 1
  choose a ha hb using fun j => hi j (m j)
  have hf := eventually_cofinite.mp (tendsto_atTop.mp he N)
  let S := hf.toFinset
  have hm (z : J) : z ∈ S ↔ e z < N := by
    rw [Set.Finite.mem_toFinset]
    exact not_le
  refine ⟨∑ z ∈ S, y z • a z,?_,?_⟩
  · intro i h
    rw [Finset.sum_apply]
    refine sum_eq_zero fun z hz => ?_
    have ht : e z + B*(m z + 1) ≤ N + 2*B := by
      have h₀ := (hm z).mp hz
      unfold m
      rw [Nat.mul_succ,Nat.mul_succ]
      have := Nat.mul_div_le (N-e z) B
      omega
    rw [Pi.smul_apply,ha z i (ht.trans h),smul_zero]
  have hsum : (∑ z ∈ S, y z • (Pi.single z 1 : J → K)) = clip e N y := by
    funext i
    rw [Finset.sum_apply]
    by_cases h : e i < N
    · rw [sum_eq_single_of_mem i ((hm i).mpr h)]
      · simp [clip,h]
      · intro z _ hz
        simp [hz.symm]
    · rw [clip,ite_eq_right h]
      exact sum_eq_zero fun z hz => by
        have hn : i ≠ z := fun eq => h (eq.symm ▸ (hm z).mp hz)
        simp [hn]
  have hdif : y - T (∑ z ∈ S, y z • a z) =
      (y - clip e N y) + ∑ z ∈ S, y z • (Pi.single z 1 - T (a z)) := by
    simp only [map_sum,map_smul,smul_sub,sum_sub_distrib,hsum]
    abel
  rw [hdif]
  intro i
  rw [Pi.add_apply,Finset.sum_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (clip_error hr hs hc hy N i) ?_)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro z hz
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  refine (mul_le_mul (hy z) (hb z i) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrB (m z))
    (by positivity : 0 ≤ r^e z)).trans ?_
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one hr.le hs.le
  have ht := Nat.lt_mul_div_succ (N-e z) hB
  unfold m
  omega

end
end FullMoment.Window

namespace FullMoment.Window
open Filter Topology Finset FullMoment.Affine
open scoped Classical
noncomputable section
variable {I J : Type} {d u : I → ℕ} {e : J → ℕ} {T : (I → K) →ₗ[K] (J → K)}
    {r s C q : ℝ} {B : ℕ} {x : I → K} {y : J → K}
lemma absorb_sq (hr : 0 < r) (hs : r < s) (ht : r < 1) (hc : 0 ≤ C) (b : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, C*((n:ℝ)+1)^2*r^(n-b) ≤ A*s^n := by
  have h0 := hr.trans hs
  let a := r/s
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one h0).mpr hs
  have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*a^(n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_const_mul_const_pow_of_lt_one 2 ha.le ha').comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨B,hB⟩ := hh.bddAbove_range
  have hu (n : ℕ) : ((n:ℝ)+1)^2*a^(n+1) ≤ B := hB (Set.mem_range_self n)
  have hb : 0 ≤ B := by have := hu 0; exact le_trans (by positivity) this
  refine ⟨C*B/(a*r^b),by positivity,fun n => ?_⟩
  have hl : r^(n-b) ≤ r^n / r^b := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_of_le_one hr.le ht.le (by omega)
  calc
    _ ≤ C*((n:ℝ)+1)^2 * (r^n / r^b) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = C*(((n:ℝ)+1)^2*a^(n+1))/(a*r^b)*s^n := by
      rw [pow_succ,show a = r/s from rfl,div_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr; exact hu n


lemma LocalInverse.rapid (hi : LocalInverse T u e B) (hB : 0 < B)
    (he : Tendsto e cofinite atTop) (hT : Contractive T) (hu : Controlled T d)
    (hd : ∀ i, d i ≤ u i) (hq : 1 < q) (hb : q^B ≤ 3)
    (hx : OC d x) (hy : Rapid q e (T x)) : Rapid q u x := by
  intro s hqs hs
  obtain ⟨r,hqr,hrs⟩ := exists_between hqs
  have hr : 0 < r := lt_trans (by positivity : 0 < q⁻¹) hqr
  have hr1 := hrs.trans hs
  have hrB : 1/3 ≤ r^B := by
    rw [one_div]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hqr.le B)
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hb
  obtain ⟨C,hC,hy⟩ := hy r hqr hr1
  obtain ⟨p,E,hp,hp1,hE,hx⟩ := hx
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨L,hL⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp1).eventually
    (gt_mem_nhds hr) |>.exists
  have hL' : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro hz
    subst L
    rw [pow_zero] at hL
    exact hr1.not_ge hL.le)
  let F := max C E
  have hF : 0 ≤ F := hC.trans (le_max_left _ _)
  let D := max E (A*((L:ℝ)+1)^2*F)
  have hD : 0 ≤ D := hE.trans (le_max_left _ _)
  obtain ⟨U,hU,hu'⟩ := absorb_sq hr hrs hr1 hD (2*B)
  refine ⟨U,hU,fun i => ?_⟩
  refine le_trans ?_ (hu' (u i))
  have hpw : 1 ≤ ((u i:ℝ)+1)^2 := one_le_pow₀ (by simp)
  by_cases h : u i < 2*B
  · rw [Nat.sub_eq_zero_of_le h.le,pow_zero,mul_one]
    exact (hx _).trans ((mul_le_of_le_one_right hE (pow_le_one₀ hp.le hp1.le)).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hD hpw)))
  let N := u i - 2*B
  let m := L*(u i+1)
  have hm : u i < m := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hL')
  obtain ⟨f,hf,hf'⟩ := hi.approx hB he hr hr1 hrB hC hy N
  have hn : N + 2*B = u i := Nat.sub_add_cancel (le_of_not_gt h)
  have hf₀ : f i = 0 := hf i hn.le
  have hfm : Cut d m f := fun j hj => hf j (hn.le.trans
    (hm.le.trans (hj.trans (hd _))))

  have hclip : Small (F*r^N) (x - clip d m x) := by
    refine (clip_error hp hp1 hE hx m).mono (mul_le_mul (le_max_right _ _)
      ?_ (by positivity) hF)
    rw [show m = L*(u i+1) from rfl,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hL.le _).trans
      (pow_le_pow_of_le_one hr.le hr1.le (by omega))
  have hz : Small (F*r^N) (T (clip d m x - f)) := by
    have ht := (hf'.mono (mul_le_mul_of_nonneg_right (le_max_left C E)
      (by positivity))).sub (hT _ (by positivity) _ hclip)
    rwa [map_sub,sub_sub_sub_cancel_left,← map_sub] at ht
  have hv := ha m _ (by positivity) _ ((cut_clip _ _ _).sub hfm) hz i
  rw [Pi.sub_apply,hf₀,sub_zero,clip,ite_eq_left ((hd _).trans_lt hm)] at hv
  refine hv.trans ?_
  have hw : (m:ℝ)+1 ≤ ((L:ℝ)+1)*((u i:ℝ)+1) := by
    unfold m
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (u i)]
  calc
    _ ≤ A*(((L:ℝ)+1)*((u i:ℝ)+1))^2 * (F*r^N) := by gcongr
    _ = (A*((L:ℝ)+1)^2*F)*((u i:ℝ)+1)^2*r^N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {M c n L e : ℕ}

def moveD (D : RingT) (k : ℤ) : Module.End K (UVCore I D → K) where
  toFun f z := f (z.1,z.2-k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k : ℤ) (hd : Mono D)

lemma moveD_mulT (f : UVCore I D → K) :
    moveD D k (plainMulT hd f) = plainMulT hd (moveD D k f) := by
  rw [plainMulT,plainMulT,map_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold plainMulPart
  split
  · rfl
  rw [map_sub,map_sum]
  congr 1
  · funext z
    change plainPart D _ _ f (_,z.2-k-1) = _
    rw [show z.2-k-1 = z.2-1-k by omega]
    rfl


lemma moveD_poly (p : RingT) (f : UVCore I D → K) :
    moveD D k (plainPoly hd p f) = plainPoly hd p (moveD D k f) := by
  rw [plainPoly,plainPoly,map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_smul]
  exact congrArg ((p.coeff n) • ·) (Function.Commute.iterate_right
    (show Function.Commute (moveD D k) (plainMulT hd) from moveD_mulT k hd) n f)

variable (he : 0 < G.natDegree)

lemma moveD_X (f : StdCore I G.natDegree D → K) :
    moveD D k (stdMulX G he hd f) = stdMulX G he hd (moveD D k f) := by
  rw [stdMulX,stdMulX,map_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold stdMulXpart
  split
  · rfl
  rw [map_sub,map_sum]
  refine congrArg₂ (· - ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [moveD_poly]
  rfl

lemma moveD_dx (f : StdCore I G.natDegree D → K) :
    moveD D k (standardDX G he hd f) = standardDX G he hd (moveD D k f) := by
  rw [standardDX,standardDX,map_add,stdBiAct,stdBiAct,map_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [moveD_poly]
  have hh : Function.Commute (moveD D k) (stdMulX G he hd (I:=I)) := moveD_X k hd he
  rw [hh.iterate_right i (stdLog f)]
  rfl

lemma moveD_embed (v : XCore I e D → K) :
    moveD D k (embed v) = embed (moveD D k v) := rfl

lemma moveD_single (z : UVCore I D) :
    moveD D k (Pi.single (z.1,0) 1) = Pi.single (z.1,k) 1 := by
  funext y
  change (Pi.single (z.1, (0:ℤ)) 1 : UVCore I D → K) (y.1, y.2-k) = _
  simp [Pi.single_apply, sub_eq_zero,Prod.ext_iff]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {M c n L e : ℕ}

open HVar.TBlock

lemma deg_dom {b : ℕ} (hb : 0 < b) (r : Fin b) (z : ℤ) : z.natAbs ≤ deg r z := by
  unfold deg
  split
  · have h := Nat.le_mul_of_pos_left z.toNat hb
    omega
  · exact le_rfl

lemma deg_shifted {b : ℕ} (r s : Fin b) (z k : ℤ) :
    deg r z ≤ deg s k + b * (z-k).natAbs + b := by
  have hb : 0 < b := Nat.zero_lt_of_lt r.isLt
  have h := Nat.le_mul_of_pos_left (z-k).natAbs hb
  have h' := Nat.mul_le_mul_left b (by omega : z.toNat ≤ k.toNat + (z-k).natAbs)
  rw [Nat.mul_add] at h'
  unfold deg
  split <;> split <;> try omega
  have hz : k.toNat = 0 := by omega
  rw [hz,mul_zero] at h'
  omega

def outSpeed (d : I → ℕ) (e : ℕ) (D : RingT) : PairX I e D → ℕ :=
  Sum.elim (stdDeg d e D) (fun i => max (xDeg d e D i) (xCharge d e D i))

lemma outSpeed_le (d : I → ℕ) (e : ℕ) (D : RingT) (i : PairX I e D) :
    pairXDeg d e D i ≤ outSpeed d e D i := by
  cases i
  · exact le_rfl
  · exact le_max_left _ _

def inSpeed (d : I → ℕ) (X e : ℕ) (D : RingT) : StdCore I e D → ℕ :=
  tCharge (gCost d X e) D

lemma inSpeed_tail (h : Tendsto d cofinite atTop) (hd : Mono D) {X : ℕ} (hx : 0 < X)
    (he : 0 < e) : Tendsto (inSpeed d X e D) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [tendsto_atTop.mp (tail_std h e D) (n+D.natDegree)] with z hz
  have h1 := Nat.le_mul_of_pos_left z.1.1.1.2.val hx
  have h2 := Nat.le_mul_of_pos_left z.1.1.2.natAbs (Nat.mul_pos hx he)
  have h3 := deg_dom hd.pos z.1.2 z.2
  simp only [inSpeed, tCharge, gCost, stdDeg,uvDeg,laurentDeg,frontDeg,outDeg] at hz ⊢
  omega

def offset (d : I → ℕ) (i : I) (j : I) := d j - d i

lemma translated_cut (d : I → ℕ) (z : StdCore I e D)
    {f : StdCore I e D → K} {v : XCore I e D → K}
    (hf : Cut (stdDeg (offset d z.1.1.1.1) e D) n f)
    (hv : Cut (xDeg (offset d z.1.1.1.1) e D) n v) :
    Cut (outSpeed d e D) (d z.1.1.1.1 + deg z.1.2 z.2 +
      (D.natDegree+1)*n + D.natDegree)
      (Sum.elim (moveD D z.2 f) (moveD D z.2 v)) := by
  have hD := deg_dom (Nat.zero_lt_of_lt z.1.2.isLt) z.1.2 z.2
  rintro (i | i) hi
  · apply hf (i.1,i.2-z.2)
    simp only [outSpeed,Sum.elim_inl,stdDeg,uvDeg,laurentDeg,frontDeg,outDeg,offset,Nat.add_mul,
      one_mul] at hi ⊢
    omega
  · apply hv (i.1,i.2-z.2)
    have hu := deg_shifted i.1.2 z.1.2 i.2 z.2
    simp only [outSpeed,Sum.elim_inr,xDeg,uvDeg,laurentDeg,frontDeg,xCharge,tCharge,offset,
      Nat.add_mul,one_mul] at hi ⊢
    by_contra! hh
    have hm := Nat.mul_le_mul_left D.natDegree (by omega : (i.2-z.2).natAbs ≤ n)
    omega

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {M c n L e : ℕ}

lemma columns_all (hm : G.Monic) (he : 1 < G.natDegree) (hd : Mono D) (hc : 0 < c)
    (hG : GoodPoly c (c*G.natDegree) G) (hsep : CompatibleDen G D) :
    ∃ L : ℕ, 0 < L ∧ ∀ {I : Type} (d : I → ℕ) (n : ℕ) (z : Site I G D),
      stdDeg d G.natDegree D z < n →
      ∃ f v, Cut (stdDeg d G.natDegree D) (L*n) f ∧ Cut (xDeg d G.natDegree D) (L*n) v ∧
      Small ((1/3:ℝ)^n) (Pi.single z 1 - (standardDX G (by omega) hd f + embed v)) := by
  obtain ⟨S,A,H,hS,_,hden⟩ := hsep
  obtain ⟨M,hv⟩ := division_exists hm he hS
  let B := heightCost G D c M
  let T := M + 2*H + B
  let E := 2 * G.natDegree
  let L := 3 + (T + c*E) + 2*A
  refine ⟨L,by unfold L; omega,fun {_} _ n z hz => ?_⟩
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

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {M c n L e : ℕ}

open HVar.TBlock

def colSize (G : BiPoly) (D : RingT) (L : ℕ) :=
  (D.natDegree+1)*L*(G.natDegree+D.natDegree+1)+D.natDegree+1

lemma col_size_le {X : ℕ} (z : StdCore I e D) (he : 1 ≤ e) (hx : (D.natDegree+1)*L ≤ X) :
    d z.1.1.1.1 + deg z.1.2 z.2 +
      (D.natDegree+1)*(L*(z.1.1.2.natAbs + e + D.natDegree + n)) + D.natDegree ≤
      inSpeed d X e D z + ((D.natDegree+1)*L*(e+D.natDegree+1)+D.natDegree+1)*(n+1) := by
  let R := (D.natDegree+1)*L
  have h1 : R*z.1.1.2.natAbs ≤ X*e*z.1.1.2.natAbs := Nat.mul_le_mul_right _
    (hx.trans (Nat.le_mul_of_pos_right _ he))
  have h2 : R*n ≤ (R*(e+D.natDegree+1)+D.natDegree+1)*n := by
    exact Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < e+D.natDegree+1))
      (by omega))
  change d z.1.1.1.1 + deg z.1.2 z.2 + _ + _ ≤
    d z.1.1.1.1 + X*z.1.1.1.2.val + X*e*z.1.1.2.natAbs + deg z.1.2 z.2 +
      (R*(e+D.natDegree+1)+D.natDegree+1)*(n+1)
  rw [← Nat.mul_assoc (D.natDegree+1) L]
  have hh : R*(z.1.1.2.natAbs + e + D.natDegree + n) + D.natDegree ≤
      X*e*z.1.1.2.natAbs + (R*(e+D.natDegree+1)+D.natDegree+1)*(n+1) := by
    rw [Nat.mul_add R _ n,Nat.mul_add R _ D.natDegree,Nat.mul_add R _ e,
      Nat.mul_succ (R*(e+D.natDegree+1)+D.natDegree+1)]
    have h3 : R*(e+D.natDegree+1) = R*e + R*D.natDegree + R := by ring
    omega
  dsimp [R] at hh ⊢
  omega


lemma strong_columns (hm : G.Monic) (he : 1 < G.natDegree) (hd : Mono D)
    (hc : 0 < c) (hG : GoodPoly c (c*G.natDegree) G) (hsep : CompatibleDen G D) :
    ∃ B : ℕ, 0 < B ∧ ∀ X : ℕ, B ≤ X → ∀ {I : Type} (d : I → ℕ),
      LocalInverse (xMap I (by omega) hd hG) (outSpeed d G.natDegree D)
        (inSpeed d X G.natDegree D) B := by
  obtain ⟨L,hL,h⟩ := columns_all hm he hd hc hG hsep
  refine ⟨colSize G D L,by unfold colSize; omega,fun X hX {I} d z n => ?_⟩
  let m := z.1.1.2.natAbs + G.natDegree + D.natDegree + n
  have hz : stdDeg (offset d z.1.1.1.1) G.natDegree D (z.1,0) < m := by
    simp only [stdDeg,uvDeg,laurentDeg,frontDeg,outDeg,offset,m]
    omega
  obtain ⟨f,v,hf,hv,hr⟩ := h _ m _ hz
  have hL' : (D.natDegree+1)*L ≤ X := by
    refine le_trans ?_ hX
    unfold colSize
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < G.natDegree+D.natDegree+1)).trans (by omega)
  refine ⟨_,(translated_cut d z hf hv).mono (col_size_le (n:=n) z he.le hL'),?_⟩
  have hr' : Small ((1/3:ℝ)^n)
      (moveD D z.2 (Pi.single (z.1,0) 1 - (standardDX G (by omega) hd f + embed v))) :=
    fun i => (hr (i.1,i.2-z.2)).trans (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (show n ≤ m by unfold m; omega))
  rw [map_sub,map_add] at hr'
  rw [moveD_dx,moveD_embed] at hr'
  intro i
  have hi := hr' i
  rw [Pi.sub_apply] at hi ⊢
  refine le_trans (le_of_eq ?_) hi
  refine congrArg norm (congrArg₂ (· - ·) ?_ rfl)
  simp only [moveD,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
  simp [Prod.ext_iff, sub_eq_zero]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {M c n L e : ℕ}

open FullMoment.Forms

def Swift (G : BiPoly) (D : RingT) (X B : ℕ) (he : 0 < G.natDegree) (hd : Mono D) : Prop :=
  ∀ {I : Type} {d : I → ℕ}, Tendsto d cofinite atTop →
    ∀ {q : ℝ}, 1 < q → q^B ≤ 3 →
    ∀ {f : StdCore I G.natDegree D → K} {v : XCore I G.natDegree D → K},
    OC (stdDeg d G.natDegree D) f → OC (xDeg d G.natDegree D) v →
    Rapid q (inSpeed d X G.natDegree D) (standardDX G he hd f + embed v) →
      Rapid q (xCharge d G.natDegree D) v

lemma swift_exists {ι : Type} [Fintype ι] {u : ι → FullMoment.Poly} (hu : Function.Injective u)
    (he : 1 < G.natDegree) (hd : Mono D) (hc : 0 < c)
    (hG : GoodPoly c (c*G.natDegree) G) (hGu : G = biRoots (liftUni ∘ u))
    (hsep : CompatibleDen G D) :
    ∃ B : ℕ, 0 < B ∧ ∀ X ≥ B, Swift G D X B (by omega) hd := by
  have hm : G.Monic := hGu.symm ▸ roots_monic (liftUni ∘ u)
  obtain ⟨B,hB,hi⟩ := strong_columns hm he hd hc hG hsep
  refine ⟨B,hB,?_⟩
  intro X hx I d ht q hq hq' f v hf hv hy
  have hu' := controlled_xMap (show 0 < G.natDegree by omega) hd hG
    (show XControl d _ hd from control_X hu he hG hGu hd ht)
  have hr : Rapid q (outSpeed d G.natDegree D) (Sum.elim f v) :=
    (hi X hx d).rapid hB (inSpeed_tail ht hd (hB.trans_le hx) (by omega))
      (contractive_xMap I _ _ hG) hu' (outSpeed_le d _ D) hq hq' (oc_sum_elim hf hv) hy
  exact hr.select hq Sum.inr (by intro i; exact le_max_right _ _)


end
end FullMoment.Window
