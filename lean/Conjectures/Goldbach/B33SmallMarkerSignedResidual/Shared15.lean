import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared12
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Fourier.PoissonSummation

section

namespace B33FinePairFactor

open B33CoarseProjection
open scoped Classical
noncomputable section

def hit (m a p u : ℕ) : ℂ := if p*u ≡ a [MOD m] then 1 else 0

def unitMass (d u : ℕ) : ℂ := (if u.Coprime d then 1 else 0)/(d.totient:ℂ)

theorem fine_factor {q d a p u : ℕ} (hqd : q.Coprime d) :
    fine q d a p (u:ℤ) = hit q a p u*(hit d a p u-unitMass d u) := by
  have hdiv (w : ℕ) : p*u ≡ a [MOD w] ↔ (w:ℤ) ∣ (a:ℤ)-(p:ℤ)*(u:ℤ) := by
    simp only [Nat.modEq_iff_dvd,Nat.cast_mul]
  have hsplit : p*u ≡ a [MOD q*d] ↔ (p*u ≡ a [MOD q]) ∧ (p*u ≡ a [MOD d]) := by
    rw [Nat.modEq_and_modEq_iff_modEq_lcm,hqd.lcm_eq_mul]
  unfold fine hit unitMass
  simp only [Int.natAbs_natCast,←hdiv,hsplit]
  by_cases h : p*u ≡ a [MOD q] <;> simp [h]

theorem fine_pair_factor {q d e a p u v : ℕ}
    (hqD : q.Coprime d) (hqE : q.Coprime e) (hp : p.Coprime q) :
    fine q d a p (u:ℤ)*star (fine q e a p (v:ℤ)) =
      (if u ≡ v [MOD q] then hit q a p u else 0)*
        ((hit d a p u-unitMass d u)*star (hit e a p v-unitMass e v)) := by
  have hreal : star (hit q a p v) = hit q a p v := by
    unfold hit
    split_ifs <;> simp
  rw [fine_factor hqD,fine_factor hqE,star_mul,hreal]
  have hpair : hit q a p u*hit q a p v = if u ≡ v [MOD q] then hit q a p u else 0 := by
    unfold hit
    by_cases hu : p*u ≡ a [MOD q]
    · by_cases hv : p*v ≡ a [MOD q]
      · have huv := (hu.trans hv.symm).cancel_left_of_coprime hp.symm
        simp [hu,hv,huv]
      · have huv : ¬(u ≡ v [MOD q]) := fun hh => hv ((hh.mul_left p).symm.trans hu)
        simp [hu,hv,huv]
    · simp [hu]
  rw [←hpair]
  ring

end
end B33FinePairFactor

end

section

namespace B33FineZeroFrequency

open Finset B33FinePairFactor
open scoped Classical
noncomputable section

def unitError {d : ℕ} (target p : (ZMod d)ˣ) : ℂ :=
  (if p=target then 1 else 0) - (d.totient:ℂ)⁻¹

theorem unitError_sum {d : ℕ} [NeZero d] (target : (ZMod d)ˣ) :
    ∑ p : (ZMod d)ˣ,unitError target p = 0 := by
  have hφ : (d.totient:ℂ)≠0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos d)).ne'
  unfold unitError
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient,mul_inv_cancel₀ hφ]
  simp

theorem short_error_eq {d a p u : ℕ} [NeZero d]
    (ha : a.Coprime d) (hp : p.Coprime d) (hu : u.Coprime d) :
    hit d a p u-unitMass d u =
      unitError (((ZMod.isUnit_iff_coprime a d).2 ha).unit*
        (((ZMod.isUnit_iff_coprime u d).2 hu).unit)⁻¹) (((ZMod.isUnit_iff_coprime p d).2 hp).unit) := by
  let A := ((ZMod.isUnit_iff_coprime a d).2 ha).unit
  let P := ((ZMod.isUnit_iff_coprime p d).2 hp).unit
  let U := ((ZMod.isUnit_iff_coprime u d).2 hu).unit
  have h : p*u ≡ a [MOD d] ↔ P=A*U⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    constructor
    · intro h
      apply Units.ext
      simpa only [P,U,A,Units.val_mul,IsUnit.unit_spec] using h
    · intro h
      have hc := congrArg (fun x : (ZMod d)ˣ => (x:ZMod d)) h
      simpa only [P,U,A,Units.val_mul,IsUnit.unit_spec] using hc
  unfold hit unitMass
  change _ = unitError (A*U⁻¹) P
  unfold unitError
  rw [ite_eq_left hu,one_div]
  exact congrArg (fun z : ℂ => z-(d.totient:ℂ)⁻¹) (if_congr h rfl rfl)

def unitCRT {d e : ℕ} (h : d.Coprime e) :
    (ZMod (d*e))ˣ ≃* (ZMod d)ˣ × (ZMod e)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem coprime_zero_frequency {d e : ℕ} [NeZero d] [NeZero e] [NeZero (d*e)]
    (h : d.Coprime e) (s : (ZMod d)ˣ) (t : (ZMod e)ˣ) :
    ∑ p : (ZMod (d*e))ˣ,unitError s (unitCRT h p).1*star (unitError t (unitCRT h p).2) = 0 := by
  let f (p : (ZMod d)ˣ × (ZMod e)ˣ) := unitError s p.1*star (unitError t p.2)
  calc
    _ = ∑ p : (ZMod d)ˣ × (ZMod e)ˣ,f p :=
      Fintype.sum_equiv (unitCRT h).toEquiv _ _ (fun _ => rfl)
    _ = (∑ a : (ZMod d)ˣ,unitError s a)*∑ b : (ZMod e)ˣ,star (unitError t b) := by
      rw [Fintype.sum_prod_type]
      simp only [f,←mul_sum,←sum_mul]
    _ = _ := by rw [unitError_sum,zero_mul]

end
end B33FineZeroFrequency

end

section

namespace B33FineReferenceAverage

open Finset B33FinePairFactor B33FineZeroFrequency
open scoped Classical
noncomputable section

def target {q d : ℕ} (hqd : q.Coprime d) (a : ℕ) (b : (ZMod d)ˣ) : ℕ :=
  ((ZMod.chineseRemainder hqd).symm ((a:ZMod q),b.val)).val

private theorem crt_val {q d : ℕ} [NeZero (q*d)] (hqd : q.Coprime d) (x : ℕ) :
    ZMod.chineseRemainder hqd (x:ZMod (q*d)) = ((x:ZMod q),(x:ZMod d)) := by
  exact map_natCast (ZMod.chineseRemainder hqd) x

theorem target_residues {q d : ℕ} [NeZero (q*d)] (hqd : q.Coprime d)
    (a : ℕ) (b : (ZMod d)ˣ) :
    target hqd a b ≡ a [MOD q] ∧ (target hqd a b:ZMod d)=b.val := by
  have h := crt_val hqd (target hqd a b)
  simp only [target,ZMod.natCast_zmod_val,RingEquiv.apply_symm_apply] at h
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).1 (congrArg Prod.fst h).symm,
    (congrArg Prod.snd h).symm⟩

theorem target_coprime {q d a : ℕ} [NeZero (q*d)] (hqd : q.Coprime d)
    (ha : a.Coprime q) (b : (ZMod d)ˣ) : (target hqd a b).Coprime (q*d) := by
  obtain ⟨hq,hd⟩ := target_residues hqd a b
  apply Nat.coprime_mul_iff_right.2
  refine ⟨hq.gcd_eq.trans ha,?_⟩
  apply (ZMod.isUnit_iff_coprime _ _).1
  rw [hd]
  exact b.isUnit

private theorem hit_target_iff {q d a p u : ℕ} [NeZero (q*d)] (hqd : q.Coprime d)
    (b : (ZMod d)ˣ) :
    p*u ≡ target hqd a b [MOD q*d] ↔
      p*u ≡ a [MOD q] ∧ ((p*u:ℕ):ZMod d)=b.val := by
  rw [←hqd.lcm_eq_mul,←Nat.modEq_and_modEq_iff_modEq_lcm]
  obtain ⟨hq,hd⟩ := target_residues hqd a b
  exact and_congr ⟨fun h => h.trans hq,fun h => h.trans hq.symm⟩
    (by rw [←ZMod.natCast_eq_natCast_iff,hd])

theorem mean_hit {q d a p u : ℕ} [NeZero d] [NeZero (q*d)]
    (hqd : q.Coprime d) :
    (∑ b : (ZMod d)ˣ,hit (q*d) (target hqd a b) p u) =
      if (p*u).Coprime d then hit q a p u else 0 := by
  by_cases hq : p*u ≡ a [MOD q]
  · by_cases hd : (p*u).Coprime d
    · let c : (ZMod d)ˣ := ZMod.unitOfCoprime (p*u) hd
      have hc (b : (ZMod d)ˣ) : ((p*u:ℕ):ZMod d)=b.val ↔ b=c := by
        rw [eq_comm,←Units.val_inj]
        rfl
      simp_rw [hit,hit_target_iff hqd,hq,true_and,hc,ite_eq_left hd]
      simp
    · have hz (b : (ZMod d)ˣ) : ((p*u:ℕ):ZMod d)≠b.val := by
        intro he
        apply hd
        exact (ZMod.isUnit_iff_coprime _ _).1 (he.symm ▸ b.isUnit)
      have hz' (b : (ZMod d)ˣ) : hit (q*d) (target hqd a b) p u=0 := by
        unfold hit
        exact ite_eq_right (fun h => hz b ((hit_target_iff hqd b).1 h).2)
      simp only [hz',sum_const_zero,ite_eq_right hd]
  · simp [hit,hit_target_iff hqd,hq]

theorem fine_eq_hit_sub_mean {q d a p u : ℕ} [NeZero d] [NeZero (q*d)]
    (hqd : q.Coprime d) (hp : p.Coprime d) :
    B33CoarseProjection.fine q d a p (u:ℤ) =
      hit (q*d) a p u -
        (d.totient:ℂ)⁻¹ * ∑ b : (ZMod d)ˣ,hit (q*d) (target hqd a b) p u := by
  have hmain : hit (q*d) a p u=hit q a p u*hit d a p u := by
    have hsplit : p*u ≡ a [MOD q*d] ↔ (p*u ≡ a [MOD q]) ∧ (p*u ≡ a [MOD d]) := by
      rw [←hqd.lcm_eq_mul,←Nat.modEq_and_modEq_iff_modEq_lcm]
    unfold hit
    simp only [hsplit]
    split_ifs <;> simp_all
  have hpu : (p*u).Coprime d ↔ u.Coprime d :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hp)
  rw [mean_hit hqd,fine_factor hqd,hmain]
  simp only [hpu]
  unfold unitMass
  by_cases hu : u.Coprime d
  · rw [ite_eq_left hu,ite_eq_left hu,one_div]
    ring
  · rw [ite_eq_right hu,ite_eq_right hu,zero_div,mul_zero,sub_zero,sub_zero]

end
end B33FineReferenceAverage

end

section

namespace B33ReferenceAveraging

open Finset
open scoped Classical
noncomputable section

def mean {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α:ℂ)⁻¹*∑ a,f a

private theorem mean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → ℂ) :
    mean (fun a => ∑ i,f a i)=∑ i,mean (fun a => f a i) := by
  unfold mean
  rw [sum_comm,mul_sum]

private theorem norm_mean_bound {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ)
    {B : ℝ} (h : ∀ i,‖f i‖≤B) : ‖mean f‖≤B := by
  have hc : (0:ℝ)<Fintype.card α := by exact_mod_cast Fintype.card_pos (α:=α)
  unfold mean
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card α:ℝ)⁻¹*∑ i,‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card α:ℝ)⁻¹*∑ _i : α,B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

private theorem eval_mean {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] (i : ι) (f : A i → ℂ) :
    mean (fun a : ∀ i,A i => f (a i))=mean f := by
  let C := (j : {j // j ≠ i}) → A j
  let E : (∀ j,A j) ≃ A i × C := Equiv.piSplitAt i A
  have hcard : Fintype.card ((j : ι) → A j)=Fintype.card (A i)*Fintype.card C := by
    rw [Fintype.card_congr E,Fintype.card_prod]
  have hc : (Fintype.card C:ℂ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=C)
  have hsum : (∑ a : ∀ i,A i,f (a i))=∑ a : A i × C,f a.1 :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  unfold mean
  rw [hcard,Nat.cast_mul,hsum,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  field_simp

theorem bound_after_reference_average {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Type*) (D : κ → Type*) [∀ i,Fintype (A i)] [∀ j,Fintype (D j)]
    [∀ i,Nonempty (A i)] [∀ j,Nonempty (D j)]
    (K : (i : ι) → (j : κ) → A i → D j → ℂ) {B : ℝ}
    (h : ∀ (a : ∀ i,A i) (d : ∀ j,D j),‖∑ i,∑ j,K i j (a i) (d j)‖≤B) :
    ‖∑ i,∑ j,mean (fun u => mean (K i j u))‖≤B := by
  have he :
      mean (fun a : ∀ i,A i => mean (fun d : ∀ j,D j => ∑ i,∑ j,K i j (a i) (d j))) =
        ∑ i,∑ j,mean (fun u => mean (K i j u)) := by
    simp only [mean_sum,eval_mean]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact eval_mean A i (fun u => mean (K i j u))
  rw [←he]
  apply norm_mean_bound
  intro a
  exact norm_mean_bound _ (h a)

end
end B33ReferenceAveraging

end

section

namespace B33CoherentReference

open Finset B33ReferenceAveraging B33FineReferenceAverage
open scoped Classical
noncomputable section

theorem mean_surjective_hom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (φ : G →* H) (hφ : Function.Surjective φ)
    (f : H → ℂ) : mean (fun x : G => f (φ x))=mean f := by
  let k : ℂ := Fintype.card φ.ker
  have hk : k≠0 := by
    dsimp only [k]
    exact_mod_cast Fintype.card_ne_zero (α:=φ.ker)
  have hfiber (y : H) : Fintype.card {x : G // φ x=y}=Fintype.card φ.ker := by
    exact Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hφ y)
  have hsum (F : H → ℂ) : (∑ x : G,F (φ x))=k*∑ y : H,F y := by
    rw [←Fintype.sum_fiberwise' φ F]
    simp only [sum_const,card_univ,nsmul_eq_mul,hfiber]
    exact (mul_sum _ _ _).symm
  have hcard : (Fintype.card G:ℂ)=k*(Fintype.card H:ℂ) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using hsum (fun _ => 1)
  unfold mean
  rw [hsum,hcard,mul_inv_rev]
  rw [mul_assoc,←mul_assoc k⁻¹ k,inv_mul_cancel₀ hk,one_mul]

theorem mean_units_reduction {d W : ℕ} [NeZero d] [NeZero W] (hdW : d∣W)
    (f : (ZMod d)ˣ → ℂ) :
    mean (fun B : (ZMod W)ˣ => f (ZMod.unitsMap hdW B))=mean f :=
  mean_surjective_hom (ZMod.unitsMap hdW) (ZMod.unitsMap_surjective hdW) f

theorem fine_eq_coherent_mean {q d W a p u : ℕ}
    [NeZero d] [NeZero W] [NeZero (q*d)]
    (hdW : d∣W) (hqd : q.Coprime d) (hp : p.Coprime d) :
    B33CoarseProjection.fine q d a p (u:ℤ) =
      B33FinePairFactor.hit (q*d) a p u-
        mean (fun B : (ZMod W)ˣ => B33FinePairFactor.hit (q*d)
          (target hqd a (ZMod.unitsMap hdW B)) p u) := by
  rw [mean_units_reduction hdW (fun b =>
    B33FinePairFactor.hit (q*d) (target hqd a b) p u)]
  rw [fine_eq_hit_sub_mean hqd hp]
  simp only [mean,ZMod.card_units_eq_totient]

theorem target_common_divisor {q s d W : ℕ}
    [NeZero (q*d)] (hsd : s∣d) (hdW : d∣W)
    (hqd : q.Coprime d) (a : ℕ) (B : (ZMod W)ˣ) :
    (target hqd a (ZMod.unitsMap hdW B):ZMod s)=
      (ZMod.unitsMap (hsd.trans hdW) B).val := by
  have hd := (target_residues hqd a (ZMod.unitsMap hdW B)).2
  calc
    _ = ZMod.castHom hsd (ZMod s)
        (target hqd a (ZMod.unitsMap hdW B):ZMod d) :=
      (map_natCast _ _).symm
    _ = ZMod.castHom hsd (ZMod s) (ZMod.unitsMap hdW B).val := congrArg _ hd
    _ = _ := by
      have hc := congrArg (fun F : (ZMod W)ˣ →* (ZMod s)ˣ => (F B).val)
        (ZMod.unitsMap_comp hsd hdW)
      exact hc

theorem compatibility_common_divisor {q s d e W : ℕ}
    [NeZero (q*d)] [NeZero (q*e)] (hsd : s∣d) (hse : s∣e)
    (hdW : d∣W) (heW : e∣W) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (a u v : ℕ) (L R : (ZMod W)ˣ) :
    (target hqd a (ZMod.unitsMap hdW L):ZMod s)*(v:ZMod s)=
      (target hqe a (ZMod.unitsMap heW R):ZMod s)*(u:ZMod s) ↔
      (ZMod.unitsMap (hsd.trans hdW) L).val*(v:ZMod s)=
        (ZMod.unitsMap (hse.trans heW) R).val*(u:ZMod s) := by
  rw [target_common_divisor hsd hdW,target_common_divisor hse heW]

end
end B33CoherentReference

end

section

namespace B33CoherentFinePair

open Finset B33ReferenceAveraging B33FineReferenceAverage B33CoherentReference
open scoped Classical
noncomputable section

private theorem mean_const {G : Type*} [Fintype G] [Nonempty G] (c : ℂ) :
    mean (fun _ : G => c)=c := by
  have hc : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=G)
  simp only [mean,sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc,one_mul]

private theorem mean_sub {G : Type*} [Fintype G] (f g : G → ℂ) :
    mean (fun x => f x-g x)=mean f-mean g := by
  simp only [mean,sum_sub_distrib,mul_sub]

private theorem mean_mul_left {G : Type*} [Fintype G] (c : ℂ) (f : G → ℂ) :
    mean (fun x => c*f x)=c*mean f := by
  unfold mean
  rw [←mul_sum]
  ring

private theorem mean_mul_right {G : Type*} [Fintype G] (f : G → ℂ) (c : ℂ) :
    mean (fun x => f x*c)=mean f*c := by
  unfold mean
  rw [←sum_mul]
  ring

private theorem mean_star {G : Type*} [Fintype G] (f : G → ℂ) :
    mean (fun x => star (f x))=star (mean f) := by
  simp only [mean,star_mul,star_sum]
  rw [star_inv₀,star_natCast]
  ring

theorem mean_sum {G ι : Type*} [Fintype G] [Fintype ι] (f : G → ι → ℂ) :
    mean (fun x => ∑ i,f x i)=∑ i,mean (fun x => f x i) := by
  unfold mean
  rw [sum_comm,mul_sum]

private theorem norm_mean_bound {G : Type*} [Fintype G] [Nonempty G] (f : G → ℂ)
    {B : ℝ} (h : ∀ x,‖f x‖≤B) : ‖mean f‖≤B := by
  have hc : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
  unfold mean
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G:ℝ)⁻¹*∑ x,‖f x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card G:ℝ)⁻¹*∑ _x : G,B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => h x)) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem bound_after_coherent_average {G H ι κ : Type*}
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H] [Fintype ι] [Fintype κ]
    (K : ι → κ → G → H → ℂ) {B : ℝ}
    (h : ∀ L R,‖∑ i,∑ j,K i j L R‖≤B) :
    ‖∑ i,∑ j,mean (fun L => mean (fun R => K i j L R))‖≤B := by
  have he : mean (fun L => mean (fun R => ∑ i,∑ j,K i j L R))=
      ∑ i,∑ j,mean (fun L => mean (fun R => K i j L R)) := by
    simp only [mean_sum]
  rw [←he]
  apply norm_mean_bound
  intro L
  exact norm_mean_bound _ (h L)

theorem mean_pair_product {G H : Type*} [Fintype G] [Fintype H]
    (f : G → ℂ) (g : H → ℂ) :
    mean (fun L => mean (fun R => f L*star (g R)))=mean f*star (mean g) := by
  simp_rw [mean_mul_left]
  rw [mean_mul_right,mean_star]

theorem fine_pair_coherent {q d e W a p u v : ℕ}
    [NeZero d] [NeZero e] [NeZero W] [NeZero (q*d)] [NeZero (q*e)]
    (hdW : d∣W) (heW : e∣W) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hpd : p.Coprime d) (hpe : p.Coprime e) :
    B33CoarseProjection.fine q d a p (u:ℤ)*
      star (B33CoarseProjection.fine q e a p (v:ℤ)) =
      mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
        (B33FinePairFactor.hit (q*d) a p u-B33FinePairFactor.hit (q*d)
          (target hqd a (ZMod.unitsMap hdW L)) p u)*
        star (B33FinePairFactor.hit (q*e) a p v-B33FinePairFactor.hit (q*e)
          (target hqe a (ZMod.unitsMap heW R)) p v))) := by
  rw [mean_pair_product,mean_sub,mean_const,mean_sub,mean_const]
  rw [←fine_eq_coherent_mean hdW hqd hpd,←fine_eq_coherent_mean heW hqe hpe]

theorem short_labels_divide_ambient {d e U : ℕ}
    (hd : 0<d) (he : 0<e) (hdU : d≤U) (heU : e≤U) :
    d∣U.factorial ∧ e∣U.factorial :=
  ⟨Nat.dvd_factorial hd hdU,Nat.dvd_factorial he heU⟩

end
end B33CoherentFinePair

end

section

namespace B33UnitFineReference

open Finset B33ReferenceAveraging B33FineReferenceAverage B33CoherentReference
open scoped Classical
noncomputable section

def unitFine (q d a p u : ℕ) : ℂ :=
  if p.Coprime d then B33CoarseProjection.fine q d a p (u:ℤ) else 0

theorem unitFine_eq_fine {q d a p u : ℕ} (hp : p.Coprime d) :
    unitFine q d a p u=B33CoarseProjection.fine q d a p (u:ℤ) := by
  exact if_pos hp

theorem hit_zero_of_nonunit {q d a p u : ℕ} (ha : a.Coprime d) (hp : ¬p.Coprime d) :
    B33FinePairFactor.hit (q*d) a p u=0 := by
  unfold B33FinePairFactor.hit
  apply if_neg
  intro hh
  have hd := hh.of_dvd (dvd_mul_left d q)
  have hpu : (p*u).Coprime d := hd.gcd_eq.trans ha
  exact hp (Nat.coprime_mul_iff_left.1 hpu).1

theorem unitFine_eq_coherent_mean {q d W a p u : ℕ}
    [NeZero d] [NeZero W] [NeZero (q*d)]
    (hdW : d∣W) (hqd : q.Coprime d) (ha : a.Coprime (q*d)) :
    unitFine q d a p u=B33FinePairFactor.hit (q*d) a p u-
      mean (fun B : (ZMod W)ˣ => B33FinePairFactor.hit (q*d)
        (target hqd a (ZMod.unitsMap hdW B)) p u) := by
  by_cases hp : p.Coprime d
  · rw [unitFine_eq_fine hp]
    exact fine_eq_coherent_mean hdW hqd hp
  · rw [unitFine,if_neg hp,hit_zero_of_nonunit
      (ha.coprime_dvd_right (dvd_mul_left d q)) hp]
    have hz (B : (ZMod W)ˣ) : B33FinePairFactor.hit (q*d)
        (target hqd a (ZMod.unitsMap hdW B)) p u=0 :=
      hit_zero_of_nonunit ((target_coprime hqd
        (ha.coprime_dvd_right (dvd_mul_right q d)) (ZMod.unitsMap hdW B)).coprime_dvd_right
          (dvd_mul_left d q)) hp
    simp only [hz,mean,sum_const_zero,mul_zero,sub_zero]

private theorem mean_difference {G : Type*} [Fintype G] [Nonempty G]
    (c : ℂ) (f : G → ℂ) : mean (fun x => c-f x)=c-mean f := by
  have hc : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=G)
  simp only [mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub,
    ←mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem unitFine_pair_coherent {q d e W a p u v : ℕ}
    [NeZero d] [NeZero e] [NeZero W] [NeZero (q*d)] [NeZero (q*e)]
    (hdW : d∣W) (heW : e∣W) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    unitFine q d a p u*star (unitFine q e a p v)=
      mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
        (B33FinePairFactor.hit (q*d) a p u-B33FinePairFactor.hit (q*d)
          (target hqd a (ZMod.unitsMap hdW L)) p u)*
        star (B33FinePairFactor.hit (q*e) a p v-B33FinePairFactor.hit (q*e)
          (target hqe a (ZMod.unitsMap heW R)) p v))) := by
  rw [B33CoherentFinePair.mean_pair_product,mean_difference,mean_difference]
  rw [←unitFine_eq_coherent_mean hdW hqd had,←unitFine_eq_coherent_mean heW hqe hae]

end
end B33UnitFineReference

end

section

namespace B33ProgressionPoisson

open MeasureTheory Real Filter
open scoped FourierTransform SchwartzMap
noncomputable section

private def dilate (f : 𝓢(ℝ, ℂ)) (m : ℝ) (hm : 0 < m) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 m hm.ne')) f

private theorem dilate_apply (f : 𝓢(ℝ, ℂ)) (m : ℝ) (hm : 0 < m) (x : ℝ) :
    dilate f m hm x=f (m*x) := by
  simp [dilate,Function.comp_apply,mul_comm]

private theorem fourier_dilate (f : 𝓢(ℝ, ℂ)) (m : ℝ) (hm : 0 < m) (w : ℝ) :
    𝓕 (dilate f m hm) w=m⁻¹ • (𝓕 f) (w/m) := by
  change 𝓕 (dilate f m hm : ℝ → ℂ) w=m⁻¹ • 𝓕 (f : ℝ → ℂ) (w/m)
  rw [Real.fourier_real_eq,Real.fourier_real_eq]
  let g (y : ℝ) := 𝐞 (-(y*(w/m))) • f y
  calc
    _ = ∫ x : ℝ,g (m*x) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      unfold g
      rw [dilate_apply,show m*x*(w/m)=x*w by field_simp]
    _ = _ := by rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hm)]

private theorem summable_coeff (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable (fun n : ℤ => (𝓕 f) n * fourier n (x : UnitAddCircle)) := by
  have hdec : Summable (fun n : ℤ => ‖(𝓕 f) n‖) := by
    apply (summable_norm_iff).2
    exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  apply Summable.of_norm_bounded hdec
  intro n
  rw [norm_mul]
  letI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  have h : ‖fourier n (x : UnitAddCircle)‖≤1 := by
    exact (ContinuousMap.norm_coe_le_norm _ _).trans_eq (fourier_norm n)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_one _)

def frequency (f : 𝓢(ℝ, ℂ)) (m : ℝ) (h : ℤ) : ℂ :=
  m⁻¹ • (𝓕 f) ((h:ℝ)/m)

private theorem local_coeff_eq (f : 𝓢(ℝ, ℂ)) (m : ℝ) (hm : 0 < m) (h : ℤ) :
    (𝓕 (dilate f m hm)) (h:ℝ)=frequency f m h :=
  fourier_dilate f m hm h

theorem progression_full_sum (f : 𝓢(ℝ, ℂ)) (r m : ℝ) (hm : 0 < m) :
    (∑' n : ℤ,f (r+m*(n:ℝ))) =
      ∑' h : ℤ,frequency f m h*fourier h (↑(r/m) : UnitAddCircle) := by
  let g := dilate f m hm
  let x := r/m
  have hPoisson := SchwartzMap.tsum_eq_tsum_fourier g x
  calc
    _ = ∑' n : ℤ,g (x+(n:ℝ)) := by
      apply tsum_congr
      intro n
      rw [show g=dilate f m hm from rfl,dilate_apply]
      dsimp only [x]
      congr 1
      field_simp
    _ = ∑' n : ℤ,(𝓕 g) n * fourier n (↑x : UnitAddCircle) := by
      simpa only [SchwartzMap.fourier_coe] using hPoisson
    _ = _ := tsum_congr fun n => congrArg (fun z => z*fourier n (↑x : UnitAddCircle))
      (local_coeff_eq f m hm n)

theorem progression_freq_summable (f : 𝓢(ℝ, ℂ)) (r m : ℝ) (hm : 0 < m) :
    Summable (fun h : ℤ => frequency f m h*fourier h (↑(r/m) : UnitAddCircle)) := by
  simpa only [local_coeff_eq f m hm] using summable_coeff (dilate f m hm) (r/m)

theorem weighted_completion {ι : Type*} (A : Finset ι)
    (f : 𝓢(ℝ, ℂ)) (r : ι → ℝ) (w : ι → ℂ) (m : ℝ) (hm : 0 < m) :
    (∑ a ∈ A,w a*(∑' n : ℤ,f (r a+m*(n:ℝ)))) =
      ∑' h : ℤ,frequency f m h*(∑ a ∈ A,w a*fourier h (↑(r a/m) : UnitAddCircle)) := by
  simp_rw [progression_full_sum f _ m hm,←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun a _ => (progression_freq_summable f (r a) m hm).mul_left (w a))]
  apply tsum_congr
  intro h
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

set_option maxHeartbeats 600000 in

theorem progression_split (f : 𝓢(ℝ, ℂ)) (r m : ℝ) (hm : 0 < m) :
    (∑' n : ℤ,f (r+m*(n:ℝ))) =
      m⁻¹ • (𝓕 f) 0+
        ∑' h : ℤ,if h=0 then 0 else (m⁻¹ • (𝓕 f) ((h:ℝ)/m))*fourier h (↑(r/m) : UnitAddCircle) := by
  rw [progression_full_sum f r m hm,(progression_freq_summable f r m hm).tsum_eq_add_tsum_ite 0]
  simp only [frequency,Int.cast_zero,zero_div,fourier_zero,mul_one]

theorem weighted_progression_split {ι : Type*} (A : Finset ι)
    (f : 𝓢(ℝ, ℂ)) (r : ι → ℝ) (w : ι → ℂ) (m : ℝ) (hm : 0 < m) :
    (∑ a ∈ A,w a*(∑' n : ℤ,f (r a+m*(n:ℝ)))) =
      (∑ a ∈ A,w a)*(m⁻¹ • (𝓕 f) 0)+
        ∑ a ∈ A,w a*(∑' h : ℤ,
          if h=0 then 0 else (m⁻¹ • (𝓕 f) ((h:ℝ)/m))*fourier h (↑(r a/m) : UnitAddCircle)) := by
  simp_rw [progression_split f _ m hm,mul_add,Finset.sum_add_distrib,Finset.sum_mul]

end
end B33ProgressionPoisson

end

section

namespace B33WindowDilation

open MeasureTheory Real Filter
open scoped FourierTransform SchwartzMap
noncomputable section

def dilate (f : 𝓢(ℝ,ℂ)) (a : ℝ) (ha : 0<a) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')) f

theorem dilate_apply (f : 𝓢(ℝ,ℂ)) (a : ℝ) (ha : 0<a) (x : ℝ) :
    dilate f a ha x=f (a*x) := by
  simp [dilate,Function.comp_apply,mul_comm]

theorem fourier_dilate (f : 𝓢(ℝ,ℂ)) (a : ℝ) (ha : 0<a) (w : ℝ) :
    𝓕 (dilate f a ha) w=a⁻¹ • (𝓕 f) (w/a) := by
  change 𝓕 (dilate f a ha : ℝ → ℂ) w=a⁻¹ • 𝓕 (f : ℝ → ℂ) (w/a)
  rw [Real.fourier_real_eq,Real.fourier_real_eq]
  let g (y : ℝ) := 𝐞 (-(y*(w/a))) • f y
  calc
    _ = ∫ x : ℝ,g (a*x) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      unfold g
      rw [dilate_apply,show a*x*(w/a)=x*w by field_simp]
    _ = _ := by rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha)]

def window (f : 𝓢(ℝ,ℂ)) (Y : ℝ) (hY : 0<Y) : 𝓢(ℝ,ℂ) :=
  dilate f Y⁻¹ (inv_pos.mpr hY)

theorem window_apply (f : 𝓢(ℝ,ℂ)) (Y : ℝ) (hY : 0<Y) (x : ℝ) :
    window f Y hY x=f (x/Y) := by
  rw [window,dilate_apply]
  congr 1
  ring

theorem fourier_window (f : 𝓢(ℝ,ℂ)) (Y : ℝ) (hY : 0<Y) (w : ℝ) :
    𝓕 (window f Y hY) w=Y • (𝓕 f) (Y*w) := by
  rw [window,fourier_dilate,inv_inv]
  simp only [div_inv_eq_mul,mul_comm]

theorem frequency_window (f : 𝓢(ℝ,ℂ)) (Y : ℝ) (hY : 0<Y) (M : ℝ) (h : ℤ) :
    B33ProgressionPoisson.frequency (window f Y hY) M h=
      ((Y/M:ℝ):ℂ)*(𝓕 f) ((Y/M)*(h:ℝ)) := by
  rw [B33ProgressionPoisson.frequency,fourier_window,smul_smul]
  simp only [Complex.real_smul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end
end B33WindowDilation

end

section

namespace B33PositivePrimeWindow

open scoped SchwartzMap
noncomputable section

def bump : ContDiffBump (2:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def primeWindow : 𝓢(ℝ,ℂ) :=
  (bump.hasCompactSupport.comp_left (show Complex.ofRealCLM (0:ℝ)=0 by rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem primeWindow_apply (x : ℝ) : primeWindow x=(bump x:ℂ) := rfl

theorem primeWindow_re_nonneg (x : ℝ) : 0 ≤ (primeWindow x).re := by
  rw [primeWindow_apply,Complex.ofReal_re]
  exact bump.nonneg

theorem primeWindow_im (x : ℝ) : (primeWindow x).im=0 := by
  rw [primeWindow_apply,Complex.ofReal_im]

theorem primeWindow_norm_le (x : ℝ) : ‖primeWindow x‖ ≤ 1 := by
  rw [primeWindow_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
  exact bump.le_one

theorem primeWindow_one {x : ℝ} (hx₁ : 1 ≤ x) (hx₃ : x ≤ 3) : primeWindow x=1 := by
  have hm : x∈Metric.closedBall (2:ℝ) bump.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |x-2| ≤ 1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [primeWindow_apply,bump.one_of_mem_closedBall hm,Complex.ofReal_one]

theorem primeWindow_zero {x : ℝ} (hx : x ≤ 0 ∨ 4 ≤ x) : primeWindow x=0 := by
  have hz : bump x=0 := bump.zero_of_le_dist (by
    change 2  ≤  dist x 2
    rw [Real.dist_eq]
    rcases hx with hl | hr
    · rw [abs_of_nonpos (by linarith : x-2 ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-2)]
      linarith)
  rw [primeWindow_apply,hz,Complex.ofReal_zero]

theorem scaled_one {P p : ℝ} (hP : 0<P) (hp₁ : P ≤ p) (hp₃ : p ≤ 3*P) :
    B33WindowDilation.window primeWindow P hP p=1 := by
  rw [B33WindowDilation.window_apply]
  exact primeWindow_one ((le_div_iff₀ hP).2 (by simpa only [one_mul] using hp₁))
    ((div_le_iff₀ hP).2 hp₃)

theorem scaled_zero_nonpos {P p : ℝ} (hP : 0<P) (hp : p ≤ 0) :
    B33WindowDilation.window primeWindow P hP p=0 := by
  rw [B33WindowDilation.window_apply]
  exact primeWindow_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg hp hP.le))

end
end B33PositivePrimeWindow

end

section

namespace B33FirstCauchyFine

open Finset B33MobiusNormalization B33UnitFineReference B33MovingBoundaryMass
open scoped Classical
noncomputable section

def fineRow (D U : Finset ℕ) (g V : ℕ) (a : ℕ → ℕ)
    (lam : ℕ → ℕ → ℂ) (z : ℕ×ℕ) : ℂ :=
  ∑ d ∈ D,∑ u ∈ U,lam z.1 d*shortWeight V g u*unitFine z.1 d (a z.1) z.2 u

theorem normalized_fine_source (Q P D U : Finset ℕ) {g : ℕ} (hg : 0<g)
    (V : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → ℂ) (lam : ℕ → ℕ → ℂ)
    (hp : ∀ p ∈ P,∀ d ∈ D,p.Coprime d) :
    (∑ q ∈ Q,∑ p ∈ P,b q p*(∑ d ∈ D,∑ u ∈ U,
      lam q d*(B33TrueShift.trunc V ((g*u:ℕ):ℤ):ℂ)*
        B33CoarseProjection.fine q d (a q) p (u:ℤ))) =
      (tau g:ℂ)*∑ z ∈ Q ×ˢ P,b z.1 z.2*fineRow D U g V a lam z := by
  simp only [fineRow,sum_product,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p hpP
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro u _
  rw [unitFine_eq_fine (hp p hpP d hd)]
  rw [show (B33TrueShift.trunc V ((g*u:ℕ):ℤ):ℂ)=
      (tau g:ℂ)*shortWeight V g u from (shortWeight_restore hg V u).symm]
  ring

theorem first_cauchy (Q P Pbig D U : Finset ℕ) (g V : ℕ)
    (a : ℕ → ℕ) (b : ℕ → ℕ → ℂ) (lam : ℕ → ℕ → ℂ)
    (ψ : ℕ → ℝ) {F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ q ∈ Q,∀ p ∈ P,‖b q p‖ ≤ F)
    (hP : P ⊆ Pbig) (hψ : ∀ p ∈ Pbig,0 ≤ ψ p) (hone : ∀ p ∈ P,1 ≤ ψ p) :
    ‖∑ z ∈ Q ×ˢ P,b z.1 z.2*fineRow D U g V a lam z‖^2  ≤
      F^2*(Q.card:ℝ)*(P.card:ℝ)*
        (∑ q ∈ Q,∑ p ∈ Pbig,ψ p*‖fineRow D U g V a lam (q,p)‖^2) := by
  have hh := B33FiniteCauchy.bounded_smooth_cauchy (Q ×ˢ P) (Q ×ˢ Pbig)
    (fun z => b z.1 z.2) (fineRow D U g V a lam) (fun z => ψ z.2) hF
    (fun z hz => hb z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2)
    (by intro z hz; exact mem_product.mpr ⟨(mem_product.mp hz).1,hP (mem_product.mp hz).2⟩)
    (fun z hz => hψ z.2 (mem_product.mp hz).2)
    (fun z hz => hone z.2 (mem_product.mp hz).2)
  simpa only [card_product,Nat.cast_mul,sum_product,mul_assoc] using hh

end
end B33FirstCauchyFine

end

section

namespace B33FineAtCommonRectangle

open Finset B33MobiusNormalization B33MovingBoundaryMass
open B33MixedConductorForm B33FrozenRectangles B33FrozenData B33CenteredMixed
open B33MovingBoundaryGrid B33UnitFineReference
open scoped Classical
noncomputable section

def cofactorBox (n g H j k : ℕ) : Finset ℕ :=
  ((Ioc (B2 n/g) (B3 n/g)).filter (fun u => (g*u).log2=j)).filter
    (fun u => cell (2^j) H (g*u)=k)

def primeBox (n q H j k : ℕ) : Finset ℕ :=
  (largePrimes n).filter (fun p => includesCell n q p (2^j) H k)

theorem fineAt_common_box {n q e g H j k : ℕ} (hge : common n e=g) :
    B33CoarseRectangleGRH.fineAt n q e H j k=
      B33CoarseProjection.fineRectangle q (e/g) (n/g)
        (cofactorBox n g H j k) (primeBox n q H j k)
        (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ))
        (fun p => (ArithmeticFunction.vonMangoldt p:ℂ)) := by
  simp only [B33CoarseRectangleGRH.fineAt,cofactorsAt,B33FrozenGridMasks.band,
    residue,hge,cofactorBox,primeBox]

theorem fineAt_normalized {n q e g H j k : ℕ} (hn : 1 ≤ n)
    (hq : q∈smallPrimes n) (he : e∈Ioc 0 (U n))
    (hge : common n e=g) :
    B33CoarseRectangleGRH.fineAt n q e H j k=
      (tau g:ℂ)*∑ p ∈ primeBox n q H j k,∑ u ∈ cofactorBox n g H j k,
        (ArithmeticFunction.vonMangoldt p:ℂ)*shortWeight (U n) g u*
          unitFine q (e/g) (n/g) p u := by
  have hg : 0 < g := hge ▸ Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
  rw [fineAt_common_box hge,B33CoarseProjection.fineRectangle,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hpg : p.Coprime (e/g) := by
    have hpe := (B33FrozenGridReduction.large_coprime hn (mem_filter.mp hp).1 hq he).coprime_dvd_right
      (dvd_mul_left e q)
    exact hpe.coprime_dvd_right
      (Nat.div_dvd_of_dvd (hge ▸ Nat.gcd_dvd_right n e))
  rw [unitFine_eq_fine hpg]
  rw [show (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)=
      (tau g:ℂ)*shortWeight (U n) g u from (shortWeight_restore hg (U n) u).symm]
  ring

end
end B33FineAtCommonRectangle

end

section

namespace B33CoarseTotientMass

open Finset
open B33FrozenData (U)
open B33MixedConductorForm (common)
open B33RHKernelMain (L)

theorem reciprocal_totient_mass :
    ∃ C : ℝ,0 < C ∧ ∀ n : ℕ,1 ≤ n →
      (∑ e ∈ Ioc 0 (U n),((e/common n e).totient:ℝ)⁻¹) ≤
        C*(n:ℝ)^(1/512:ℝ)*L n := by
  obtain ⟨D,hD,hdiv⟩ := B33ScaleLoss.divisor_root_constant 1024 (by decide)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  refine ⟨D^2,by positivity,?_⟩
  intro n hn
  have hn₀ : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn₀
  have hU : U n≤n := by
    exact_mod_cast (show (U n:ℝ)≤(n:ℝ) from B33ScaleLoss.U_bound.trans
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  have h₀ : (Ioc 0 (U n) : Finset ℕ)=Icc 1 (U n) := by
    ext e
    simp only [mem_Ioc,mem_Icc]
    omega
  let B := D*(n:ℝ)^(1/1024:ℝ)
  have hb : 0≤B := by unfold B; positivity
  have hNdiv : (n.divisors.card:ℝ)≤B := hdiv n hn₀
  have hH : (harmonic (U n):ℝ)≤L n :=
    (B33DivisorMoment.real_harmonic_mono hU).trans (harmonic_le_one_add_log n)
  have hp (e : ℕ) (he : e ∈ Ioc 0 (U n)) :
      ((e/common n e).totient:ℝ)⁻¹ ≤ B*((e.gcd n:ℝ)/e) := by
    let g := common n e
    let d := e/g
    obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
    have hg : 0<g := Nat.gcd_pos_of_pos_right n he₀
    have hgd : g ∣ e := Nat.gcd_dvd_right _ _
    have hd : 0<d := Nat.div_pos (Nat.le_of_dvd he₀ hgd) hg
    have hdt : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.2 hd
    have hdN : d≤n := (Nat.div_le_self _ _).trans (heU.trans hU)
    have hdR : (0:ℝ)<d := by exact_mod_cast hd
    have hdx : (d.divisors.card:ℝ)≤B :=
      (hdiv d hd).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdR.le (by exact_mod_cast hdN) (by norm_num)) hD₀.le)
    have htot : (d:ℝ)≤(d.totient:ℝ)*(d.divisors.card:ℝ) := by
      exact_mod_cast B33PrincipalWeights.totient_mul_card hd
    have hmul : (d:ℝ)*(g:ℝ)=e := by exact_mod_cast Nat.div_mul_cancel hgd
    have hre : (d:ℝ)⁻¹=(e.gcd n:ℝ)/e := by
      have hgEq : e.gcd n=g := Nat.gcd_comm _ _
      rw [hgEq,←hmul]
      field_simp
    change ((d.totient:ℝ)⁻¹)≤_
    calc
      _ ≤ (d.divisors.card:ℝ)/d := by
        rw [inv_eq_one_div,div_le_div_iff₀ hdt hdR,one_mul,mul_comm]
        exact htot
      _ ≤ B/d := div_le_div_of_nonneg_right hdx hdR.le
      _ = _ := by rw [div_eq_mul_inv,hre]
  calc
    _ ≤ ∑ e ∈ Ioc 0 (U n),B*((e.gcd n:ℝ)/e) := sum_le_sum hp
    _ ≤ B*((n.divisors.card:ℝ)*(harmonic (U n):ℝ)) := by
      rw [←mul_sum,h₀]
      exact mul_le_mul_of_nonneg_left (B33TagCounting.gcd_harmonic hn₀ (U n)) hb
    _ ≤ B*(B*L n) := by
      apply mul_le_mul_of_nonneg_left _ hb
      exact mul_le_mul hNdiv hH (B33DivisorMoment.real_harmonic_nonneg _) hb
    _ = _ := by
      unfold B
      calc
        _ = D^2*((n:ℝ)^(1/1024:ℝ)*(n:ℝ)^(1/1024:ℝ))*L n := by ring
        _ = _ := by rw [←Real.rpow_add hnR,show (1/1024:ℝ)+1/1024=1/512 by norm_num]

end B33CoarseTotientMass

end

section

namespace B33FrozenRectangleScales

open Finset B33FrozenRectangles B33FrozenRectangleGRH B33MovingBoundaryGrid
open B33GridPrimeWindow B33MixedConductorForm
open B33CenteredMixed (largePrimes)
open B33FrozenData (big B2)
open scoped Classical
noncomputable section

private theorem support_bounds {n q e H j k : ℕ} (he : 0 < e)
    (hu : ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k)).Nonempty)
    (hp : ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k)).Nonempty) :
    (2^j:ℕ) ≤ right (2^j) H k ∧
      ∃ p ∈ largePrimes n, p*(2^j:ℕ)<n := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨p,hp⟩ := hp
  obtain ⟨huA,hk⟩ := mem_filter.mp hu
  obtain ⟨huB,hj⟩ := mem_filter.mp huA
  obtain ⟨hpB,hpC⟩ := mem_filter.mp hp
  let A : ℕ := 2^j
  let g := common n e
  let r := right A H k
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have hg := Nat.gcd_pos_of_pos_right n he
  have hu₀ := cofactor_pos huB
  have ha : A ≤ g*u := by
    have h := Nat.log2_self_le (Nat.mul_pos hg hu₀).ne'
    change 2^(common n e*u).log2 ≤ common n e*u at h
    rw [hj] at h
    exact h
  have hra : A ≤ r := by
    have h := (anchors A H (g*u)).2
    rw [hk] at h
    exact ha.trans h
  have hIncl : includes n q p (g*u) := by
    apply inside_of_cell
    rwa [hk]
  have hprod := B33FrozenGridMasks.sharp_lt (show B33FrozenGridMasks.sharp n q e p u from ⟨huB,hIncl⟩)
  exact ⟨hra,⟨p,hpB,(Nat.mul_le_mul_left p ha).trans_lt hprod⟩⟩

private theorem stop_bound {n q A H k : ℕ} (hA₀ : 0 < A)
    (hra : A ≤ right A H k) : stop n q A H k ≤ n/A+1 := by
  let r := right A H k
  have hr₀ : 0 < r := hA₀.trans_le hra
  have hrZ : (0:ℤ) < r := by exact_mod_cast hr₀
  unfold stop
  apply Nat.add_le_add_right
  apply Int.toNat_le.mpr
  refine (min_le_right _ _).trans ?_
  have htop : upperProduct n q ≤ (n:ℤ) := by
    unfold upperProduct
    linarith [show 0 ≤ (q:ℤ)*B2 n by positivity]
  have hdiv : upperProduct n q/(r:ℤ) ≤ (n:ℤ)/(r:ℤ) := Int.ediv_le_ediv hrZ htop
  rw [←Int.natCast_ediv] at hdiv
  exact hdiv.trans (by exact_mod_cast Nat.div_le_div_left hra hA₀)

private theorem area_of_stop {n P A g : ℕ} (hg : 0 < g) (hAn : A ≤ n)
    (hP : P ≤ n/A+1) : (P:ℝ)*((2*A/g:ℕ):ℝ) ≤ 4*(n:ℝ)/(g:ℝ) := by
  have hgR : (0:ℝ) < g := by exact_mod_cast hg
  have hmul : (n/A+1)*A ≤ n+A := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n A) A
  have H : P*(2*A/g)*g ≤ 4*n := calc
    _ = P*((2*A/g)*g) := Nat.mul_assoc _ _ _
    _ ≤ P*(2*A) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 2*(P*A) := by ac_rfl
    _ ≤ 2*((n/A+1)*A) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right A hP)
    _ ≤ 2*(n+A) := Nat.mul_le_mul_left 2 hmul
    _ ≤ _ := by omega
  apply (le_div_iff₀ hgR).2
  exact_mod_cast H

theorem rectangle_scales {n q e H j k : ℕ} (he : 0 < e)
    (hu : ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k)).Nonempty)
    (hp : ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k)).Nonempty) :
    ((2^j:ℕ):ℝ) ≤ (n:ℝ)^(69/128:ℝ) ∧
      (stop n q (2^j) H k:ℝ)*(cofactorUpper n e j:ℝ) ≤ 4*(n:ℝ)/common n e := by
  obtain ⟨hra,p,hpB,hprod⟩ := support_bounds he hu hp
  let A : ℕ := 2^j
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have hp₀ := (B33FrozenGridReduction.large_specs hpB).1.pos
  have hn : 0 < n := (Nat.zero_le _).trans_lt hprod
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hAn : A ≤ n := ((Nat.le_mul_of_pos_left _ hp₀).trans_lt hprod).le
  have hpPow : (n:ℝ)^(59/128:ℝ) < p := by
    have h := Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))
    have hpN : big n+1 ≤ p := (B33FrozenGridReduction.large_specs hpB).2.2.1
    exact h.trans_le (by exact_mod_cast hpN)
  constructor
  · change (A:ℝ) ≤ _
    have hA : (0:ℝ) < A := by exact_mod_cast hA₀
    have hh : (n:ℝ)^(59/128:ℝ)*(A:ℝ) ≤ n :=
      (mul_le_mul_of_nonneg_right hpPow.le hA.le).trans (by exact_mod_cast hprod.le)
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hnR (59/128:ℝ))).1
    rw [←Real.rpow_add hnR,show (59/128:ℝ)+69/128=1 by norm_num,Real.rpow_one]
    exact hh
  · exact area_of_stop (Nat.gcd_pos_of_pos_right n he) hAn (stop_bound hA₀ hra)

end
end B33FrozenRectangleScales

end

section

namespace B33LowRectangleBudget

open Finset Filter Real B33LowConductor B33MixedConductorForm B33FrozenRectangleScales
open B33FrozenRectangles (rectangleAt cofactorsAt)
open B33FrozenRectangleGRH (cofactorUpper)
open B33GridPrimeWindow (stop)
open B33MovingBoundaryGrid (cell includesCell)
open B33CenteredMixed (smallPrimes largePrimes)
open B33FrozenGridReduction (small_specs)
open B33FrozenData (U)
open B33RHKernelMain (L)
open B33MovingBoundaryMass (tau)
open scoped Classical
noncomputable section

private theorem harmonic_le_two_log {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ 2*n) :
    (harmonic t:ℝ) ≤ 2*L n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hh := B33DivisorMoment.real_harmonic_mono ht
  apply hh.trans
  have hs : (harmonic (2*n):ℝ) ≤ 1+Real.log ((2*n:ℕ):ℝ) := harmonic_le_one_add_log _
  apply hs.trans
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hnR.ne']
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold L
  linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]

private theorem root_envelope {D N L v r : ℝ} (hD : 0 ≤ D) (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hv : 0 < v) (hr : 0 ≤ r) :
    Real.sqrt ((1+2*r/v)*(32*D*N*L^3)) ≤
      (8*Real.sqrt D*L^2)*(Real.sqrt N+Real.sqrt N*Real.sqrt r/(Real.sqrt v)) := by
  let t := Real.sqrt r/Real.sqrt v
  have hv' := Real.sqrt_pos.2 hv
  have ht : 0 ≤ t := by unfold t; positivity
  have ht2 : t^2 = r/v := by
    unfold t
    rw [div_pow,Real.sq_sqrt hr,Real.sq_sqrt hv.le]
  have hW : (1+2*r/v) ≤ 2*(1+t)^2 := by
    rw [mul_div_assoc,←ht2]
    nlinarith only [ht]
  have hpow : L^3 ≤ L^4 := by
    exact pow_le_pow_right₀ hL (by decide)
  have hI : (1+2*r/v)*(32*D*N*L^3) ≤ (8*Real.sqrt D*L^2*(Real.sqrt N*(1+t)))^2 := calc
    _ ≤ (2*(1+t)^2)*(32*D*N*L^4) := by
      exact mul_le_mul hW (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt hD,Real.sq_sqrt hN]
      ring
  have hS : Real.sqrt ((1+2*r/v)*(32*D*N*L^3)) ≤
      8*Real.sqrt D*L^2*(Real.sqrt N*(1+t)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hI⟩
  apply hS.trans_eq
  unfold t
  ring

set_option maxHeartbeats 900000 in
theorem scale_envelope {n A P₀ g c : ℕ} {D K : ℝ}
    (hn : 1 ≤ n) (hg : 0 < g) (hc : 0 < c) (hD : 0 < D) (hK : 0 ≤ K)
    (hτ : (tau g)^2 ≤ D*g) (hscale : (A:ℝ) ≤ (n:ℝ)^(69/128:ℝ))
    (hPt : (P₀:ℝ)*((2*A/g:ℕ):ℝ) ≤ 4*(n:ℝ)/g) :
    let t := 2*A/g
    (K*(L n)^2*Real.sqrt P₀)*Real.sqrt (((1+t/c:ℕ):ℝ)*((tau g)^2*((t:ℝ)*(harmonic t:ℝ)^3))) ≤
      (8*K*Real.sqrt D)*(L n)^4*(Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)/Real.sqrt ((g:ℝ)*c)) := by
  let t := 2*A/g
  let R := (n:ℝ)^(69/128:ℝ)
  let v := (g:ℝ)*c
  let J := ((1+t/c:ℕ):ℝ)
  change (K*(L n)^2*Real.sqrt P₀)*Real.sqrt (J*((tau g)^2*((t:ℝ)*(harmonic t:ℝ)^3))) ≤
    (8*K*Real.sqrt D)*(L n)^4*(Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)/Real.sqrt v)
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hL : 1≤L n := by unfold L; linarith [Real.log_nonneg hn1]
  have hgR : (0:ℝ)<g := by exact_mod_cast hg
  have hcR : (0:ℝ)<c := by exact_mod_cast hc
  have hv : 0<v := by unfold v; positivity
  have hR : 0≤R := by unfold R; positivity
  have hgc : (g:ℝ)*c=v := rfl
  have ht : (t:ℝ) ≤ 2*R/g := calc
    _ ≤ (2*(A:ℝ))/(g:ℝ) := by
      have h := (Nat.cast_div_le (α:=ℝ) (m:=2*A) (n:=g))
      have heq : (2*A/g:ℕ)=t := rfl
      simpa only [heq,Nat.cast_mul,Nat.cast_ofNat] using h
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) hgR.le
  have ht2 : t ≤ 2*n := by
    have hr : R≤n := Real.rpow_le_self_of_one_le hn1 (by norm_num)
    have h₁ : (1:ℝ)≤g := by exact_mod_cast hg
    have h₂ : 2*R/(g:ℝ)≤2*(n:ℝ) := (div_le_iff₀ hgR).2 <|
      (mul_le_mul_of_nonneg_left hr (by norm_num)).trans (le_mul_of_one_le_right (by positivity) h₁)
    exact_mod_cast ht.trans h₂
  have htlog := harmonic_le_two_log hn ht2
  have hJ : J≤1+2*R/v := by
    unfold J
    rw [Nat.cast_add,Nat.cast_one]
    apply add_le_add le_rfl
    calc
      ((t/c:ℕ):ℝ) ≤ (t:ℝ)/c := Nat.cast_div_le
      _ ≤ (2*R/(g:ℝ))/(c:ℝ) := div_le_div_of_nonneg_right ht hcR.le
      _ = _ := by rw [div_div,hgc]
  have hbase : ((P₀:ℝ)*(t:ℝ))*((tau g)^2) ≤ 4*D*n := calc
    _ ≤ (4*(n:ℝ)/g)*(D*g) := mul_le_mul hPt hτ (by positivity) (by positivity)
    _ = _ := by field_simp
  have hX : (P₀:ℝ)*(J*((tau g)^2*((t:ℝ)*(harmonic t:ℝ)^3))) ≤
      (1+2*R/v)*(32*D*(n:ℝ)*(L n)^3) := calc
    _ = J*(((P₀:ℝ)*(t:ℝ))*((tau g)^2)*(harmonic t:ℝ)^3) := by ring
    _ ≤ (1+2*R/v)*((4*D*n)*(2*L n)^3) := by
      apply mul_le_mul hJ
      · exact mul_le_mul hbase (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg t) htlog 3)
          (pow_nonneg (B33DivisorMoment.real_harmonic_nonneg t) _) (by positivity)
      · exact mul_nonneg (by positivity) (pow_nonneg (B33DivisorMoment.real_harmonic_nonneg t) _)
      · positivity
    _ = _ := by ring
  have hrewrite : Real.sqrt (n:ℝ)*Real.sqrt R=(n:ℝ)^(197/256:ℝ) := by
    unfold R
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hN.le,←Real.rpow_add hN]
    norm_num
  calc
    _ = K*(L n)^2*Real.sqrt ((P₀:ℝ)*(J*((tau g)^2*((t:ℝ)*(harmonic t:ℝ)^3)))) := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤P₀)]
      ring
    _ ≤ K*(L n)^2*((8*Real.sqrt D*(L n)^2)*(Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*Real.sqrt R/Real.sqrt v)) :=
      mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hX).trans
        (root_envelope hD.le hN.le hL hv hR)) (by positivity)
    _ = _ := by rw [hrewrite]; ring

set_option maxHeartbeats 900000 in
theorem rectangle_budget (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ q e H j k : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) → ((q*e:ℕ):ℝ) ≤ (n:ℝ)^(59/128:ℝ) →
        ‖rectangleAt n q e H j k‖ ≤ K*(L n)^4*
          (Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)/(Real.sqrt ((q*e:ℕ):ℝ))) := by
  obtain ⟨K,hK,hrect⟩ := low_rectangle_bound hGRH
  obtain ⟨D,hD,hdiv⟩ := B33Input.HalfW.divisorPower 2 (by decide)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  refine ⟨8*K*Real.sqrt D,by positivity,?_⟩
  filter_upwards [hrect,eventually_ge_atTop (1:ℕ)] with n hrect hn
  intro q e H j k hq he hlow
  let A := ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
  let P := ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k))
  have he₀ := (mem_Ioc.mp he).1
  have hq₀ := (small_specs hq).1.pos
  by_cases hA : A.Nonempty
  swap
  · have hA' : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    have hz : rectangleAt n q e H j k = 0 := by
      unfold rectangleAt B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A,_) = _
      simp [hA']
    rw [hz,norm_zero]
    positivity
  by_cases hP : P.Nonempty
  swap
  · have hP' : P = ∅ := not_nonempty_iff_eq_empty.mp hP
    have hz : rectangleAt n q e H j k = 0 := by
      unfold rectangleAt B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A,_) = _
      simp [hP']
    rw [hz,norm_zero]
    positivity
  let g := common n e
  let c := modulus n q e
  have hg : 0<g := Nat.gcd_pos_of_pos_right n he₀
  have hc : 0<c := mod_positive hq₀ he₀
  have hgc : (g:ℝ)*c=((q*e:ℕ):ℝ) := by
    have h : g*c=q*e := (Nat.mul_comm g c).trans (modulus_mul_common n q e)
    exact_mod_cast h
  obtain ⟨hscale,hPt⟩ := rectangle_scales he₀ hA hP
  have h := scale_envelope (A := 2^j) (P₀ := stop n q (2^j) H k) hn hg hc hD₀ hK.le
    (hdiv g hg) hscale hPt
  rw [hgc] at h
  exact (hrect q e H j k hq he hlow).trans h

end
end B33LowRectangleBudget

end

section

namespace B33LowConductorMass

open Finset B33DivisorMoment
open scoped Classical
noncomputable section

def productPairs (D Q T : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 T).product (Ioc 0 Q)).filter (fun j => j.2*j.1 ≤ D)

theorem pairs_card (D Q T : ℕ) : ((productPairs D Q T).card:ℝ) ≤ (D:ℝ)*(harmonic T:ℝ) := by
  unfold productPairs
  rw [card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one,sum_filter]
  calc
    _ = ∑ e ∈ Ioc 0 T,∑ q ∈ Ioc 0 Q,if q*e≤D then (1:ℝ) else 0 :=
      Finset.sum_product _ _ _
    _ ≤ ∑ e ∈ Ioc 0 T,(D:ℝ)/(e:ℝ) := by
      apply sum_le_sum
      intro e he
      have h₀ := (mem_Ioc.mp he).1
      have hs : (Ioc 0 Q).filter (fun q => q*e≤D) ⊆ Ioc 0 (D/e) := by
        intro q hq
        obtain ⟨hQ,hqe⟩ := mem_filter.mp hq
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp hQ).1,(Nat.le_div_iff_mul_le h₀).2 hqe⟩
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have h : ((Ioc 0 Q).filter (fun q => q*e≤D)).card ≤ D/e :=
        (card_le_card hs).trans_eq (by rw [Nat.card_Ioc,Nat.sub_zero])
      exact (by exact_mod_cast h : (((Ioc 0 Q).filter (fun q => q*e≤D)).card:ℝ) ≤ ((D/e:ℕ):ℝ)).trans
        Nat.cast_div_le
    _ = _ := by simp only [div_eq_mul_inv,←mul_sum,←real_harmonic_eq_sum]

theorem reciprocal_mass (D Q T : ℕ) :
    (∑ j ∈ productPairs D Q T,((j.2:ℝ)*j.1)⁻¹) ≤ (harmonic T:ℝ)*(harmonic Q:ℝ) := by
  unfold productPairs
  calc
    _ ≤ ∑ j ∈ (Ioc 0 T).product (Ioc 0 Q),((j.2:ℝ)*j.1)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ∑ e ∈ Ioc 0 T,∑ q ∈ Ioc 0 Q,((q:ℝ)*e)⁻¹ := Finset.sum_product _ _ _
    _ = _ := by
      rw [real_harmonic_eq_sum T,real_harmonic_eq_sum Q,sum_mul_sum]
      exact sum_congr rfl (fun e _ => sum_congr rfl (fun q _ => mul_inv_rev _ _))

theorem reciprocal_sqrt_mass (D Q T : ℕ) :
    (∑ j ∈ productPairs D Q T,(Real.sqrt ((j.2:ℝ)*j.1))⁻¹) ≤
      Real.sqrt (((D:ℝ)*(harmonic T:ℝ))*((harmonic T:ℝ)*(harmonic Q:ℝ))) := by
  let S := productPairs D Q T
  let F : ℕ × ℕ → ℝ := fun j => (Real.sqrt ((j.2:ℝ)*j.1))⁻¹
  have hp (j : ℕ × ℕ) : 0 ≤ (j.2:ℝ)*j.1 := by positivity
  have hf : ∀ j : ℕ × ℕ,F j^2=((j.2:ℝ)*j.1)⁻¹ := by
    intro j
    rw [show F j=(Real.sqrt ((j.2:ℝ)*j.1))⁻¹ from rfl,inv_pow,Real.sq_sqrt (hp j)]
  have hT := real_harmonic_nonneg T
  have hQ := real_harmonic_nonneg Q
  change (∑ j ∈ S,F j) ≤ _
  apply (sq_le_sq₀ (sum_nonneg (fun j _ => inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) (mul_nonneg hT hQ))]
  have hc := sq_sum_le_card_mul_sum_sq (s:=S) (f:=F)
  simp only [hf] at hc
  exact hc.trans (mul_le_mul (pairs_card D Q T) (reciprocal_mass D Q T)
    (sum_nonneg (fun j _ => inv_nonneg.mpr (hp j))) (mul_nonneg (Nat.cast_nonneg _) hT))

end
end B33LowConductorMass

end

section

namespace B33LowConductorSum

open Finset Filter Real ArithmeticFunction B33FrozenRectangles B33LowConductorMass
open B33FrozenData (U small B3)
open B33RHKernelMain (L)
open B33CenteredMixed (smallPrimes)
open B33FrozenGridReduction (mesh small_specs)
open B33DivisorMoment
open scoped Classical
noncomputable section

def cutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(29/64:ℝ)⌋₊

def weighted (n : ℕ) (x : ℕ×ℕ) : ℂ :=
  (vonMangoldt x.2:ℂ)*(moebius x.1:ℂ)*
    ∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),rectangleAt n x.2 x.1 (mesh n) j k

def lowPairs (n : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc 0 (U n)).product (smallPrimes n)).filter (fun x => x.2*x.1≤cutoff n)

def lowSum (n : ℕ) : ℂ := (2:ℂ)*∑ x ∈ lowPairs n,weighted n x

def restSum (n : ℕ) : ℂ :=
  (2:ℂ)*∑ q ∈ smallPrimes n,∑ e ∈ (Ioc 0 (U n)).filter (fun e => cutoff n<q*e),weighted n (e,q)

theorem rectangleSum_split (n : ℕ) : rectangleSum n=lowSum n+restSum n := by
  unfold rectangleSum lowSum restSum lowPairs
  rw [←mul_add,sum_filter]
  have hs : (∑ x ∈ (Ioc 0 (U n)).product (smallPrimes n),
      if x.2*x.1≤cutoff n then weighted n x else 0) =
      ∑ q ∈ smallPrimes n,∑ e ∈ (Ioc 0 (U n)).filter (fun e => q*e≤cutoff n),weighted n (e,q) := by
    simp only [sum_filter]
    rw [sum_comm]
    exact Finset.sum_product _ _ _
  rw [hs,←sum_add_distrib]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  have hz := (sum_filter_add_sum_filter_not (Ioc 0 (U n))
    (fun e => q*e≤cutoff n) (fun e => weighted n (e,q))).symm
  simpa only [not_le,weighted,mul_assoc,←mul_sum] using hz

private theorem small_le_n {n : ℕ} (hn : 1 ≤ n) : small n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem dyadic_count {n : ℕ} (hn : 1≤n) : ((dyadicRange n).card:ℝ)≤3*L n := by
  have hLn : 1≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  unfold dyadicRange
  rw [card_range,Nat.cast_add,Nat.cast_one]
  by_cases hB : B3 n=0
  · rw [hB,Nat.log2_zero,Nat.cast_zero]
    linarith
  · have hBn : B3 n≤n := Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    have hpow : ((2:ℝ)^((B3 n).log2))≤(n:ℝ) := by
      exact_mod_cast (Nat.log2_self_le hB).trans hBn
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hh
    have h₂ : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0≤((B3 n).log2:ℝ) by positivity)
    unfold L
    linarith [Real.log_natCast_nonneg n]

set_option maxRecDepth 4096 in
theorem mesh_count (n : ℕ) : ((range (4*mesh n)).card:ℝ)≤12*(L n)^70 := by
  have hLn : 1≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have h₁ : 1≤(L n)^70 := one_le_pow₀ hLn
  have hmesh := Nat.ceil_lt_add_one (a := 2*(L n)^70) (by positivity)
  change (mesh n:ℝ) < 2*(L n)^70+1 at hmesh
  rw [card_range,Nat.cast_mul,Nat.cast_ofNat]
  linarith

private theorem product_set (n : ℕ) : lowPairs n ⊆ productPairs (cutoff n) (small n) (U n) := by
  intro x hx
  obtain ⟨hx,hcut⟩ := mem_filter.mp hx
  obtain ⟨he,hq⟩ := mem_product.mp hx
  obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_Ioc.mpr ⟨hqP.pos,hqs⟩⟩,hcut⟩

set_option maxHeartbeats 900000 in
private theorem weighted_bound {K : ℝ} (hK : 0<K) {n : ℕ} (hn : 1≤n)
    (hrect : ∀ q e H j k : ℕ,q ∈ smallPrimes n → e ∈ Ioc 0 (U n) →
      ((q*e:ℕ):ℝ) ≤ (n:ℝ)^(59/128:ℝ) →
      ‖rectangleAt n q e H j k‖ ≤ K*(L n)^4*
        (Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)/(Real.sqrt ((q*e:ℕ):ℝ))))
    (x : ℕ×ℕ) (hx : x ∈ lowPairs n) :
    ‖weighted n x‖ ≤ 36*K*(L n)^76*
      (Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*(Real.sqrt ((x.2:ℝ)*x.1))⁻¹) := by
  obtain ⟨hx,hcut⟩ := mem_filter.mp hx
  obtain ⟨he,hq⟩ := mem_product.mp hx
  obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
  have hlow : ((x.2*x.1:ℕ):ℝ)≤(n:ℝ)^(59/128:ℝ) := calc
    _ ≤ (cutoff n:ℝ) := by exact_mod_cast hcut
    _ ≤ (n:ℝ)^(29/64:ℝ) := Nat.floor_le (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hLog : 0≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hΛ : ‖(vonMangoldt x.2:ℂ)‖≤L n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    have hlog := Real.log_le_log
      (by exact_mod_cast hqP.pos : (0:ℝ)<x.2) (by exact_mod_cast hqs.trans (small_le_n hn) : (x.2:ℝ)≤n)
    exact vonMangoldt_le_log.trans (hlog.trans (by unfold L; linarith))
  have hμ : ‖(moebius x.1:ℂ)‖≤1 := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact B33Kernel.moebius_abs_le x.1
  let T := K*(L n)^4*(Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*(Real.sqrt ((x.2:ℝ)*x.1))⁻¹)
  have hT : 0≤T := by dsimp [T]; positivity
  have hs : ‖∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),rectangleAt n x.2 x.1 (mesh n) j k‖ ≤
      ((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*T := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ dyadicRange n,∑ _k ∈ range (4*mesh n),T := by
        apply sum_le_sum
        intro j hj
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k hk
        simpa only [T,Nat.cast_mul,div_eq_mul_inv] using hrect x.2 x.1 (mesh n) j k hq he hlow
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]
  unfold weighted
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (L n*1)*(((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*T) := by
      exact mul_le_mul (mul_le_mul hΛ hμ (norm_nonneg _) hLog) hs (norm_nonneg _) (by positivity)
    _ ≤ (L n*1)*((3*L n)*(12*(L n)^70)*T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hT
      exact mul_le_mul (dyadic_count hn) (mesh_count n) (by positivity) (by positivity)
    _ = _ := by
      dsimp [T]
      ring

private theorem pairs_budget {n : ℕ} (hn : 1≤n) :
    (∑ x ∈ lowPairs n,(Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*(Real.sqrt ((x.2:ℝ)*x.1))⁻¹)) ≤
      2*(n:ℝ)^(255/256:ℝ)*(L n)^2 := by
  let D := cutoff n
  let Q := small n
  let T := U n
  let F (x : ℕ×ℕ) := (Real.sqrt ((x.2:ℝ)*x.1))⁻¹
  have hLn : 1≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hH : (harmonic n:ℝ)≤L n := harmonic_le_one_add_log n
  have hHT : (harmonic T:ℝ)≤L n := (real_harmonic_mono (B33ScaleLoss.U_le hn)).trans hH
  have hHQ : (harmonic Q:ℝ)≤L n := (real_harmonic_mono (small_le_n hn)).trans hH
  have hcard : ((lowPairs n).card:ℝ)≤(D:ℝ)*L n :=
    (by exact_mod_cast card_le_card (product_set n) :
      ((lowPairs n).card:ℝ) ≤ ((productPairs D Q T).card:ℝ)).trans
      ((pairs_card D Q T).trans (mul_le_mul_of_nonneg_left hHT (by positivity)))
  have hsum : (∑ x ∈ lowPairs n,F x) ≤ Real.sqrt D*(L n)^2 := calc
    _ ≤ ∑ x ∈ productPairs D Q T,F x :=
      sum_le_sum_of_subset_of_nonneg (product_set n) (fun _ _ _ => by dsimp [F]; positivity)
    _ ≤ Real.sqrt ((D:ℝ)*(L n)^4) := by
      apply (reciprocal_sqrt_mass D Q T).trans
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ((D:ℝ)*L n)*((L n)*(L n)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hHT (by positivity))
            (mul_le_mul hHT hHQ (real_harmonic_nonneg _) (by positivity))
            (mul_nonneg (real_harmonic_nonneg _) (real_harmonic_nonneg _)) (by positivity)
        _ ≤ _ := by
          have hh : (L n)^3≤(L n)^4 := pow_le_pow_right₀ hLn (by decide)
          exact (show ((D:ℝ)*L n)*((L n)*(L n))=(D:ℝ)*(L n)^3 by ring).le.trans
            (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤D),show (L n)^4=((L n)^2)^2 by ring,
        Real.sqrt_sq (by positivity)]
  have hD : (D:ℝ)≤(n:ℝ)^(29/64:ℝ) := Nat.floor_le (by positivity)
  have hRootD : Real.sqrt (D:ℝ)≤(n:ℝ)^(29/128:ℝ) := by
    apply (Real.sqrt_le_sqrt hD).trans_eq
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hnR.le]
    norm_num
  have hmain : Real.sqrt (n:ℝ)*(D:ℝ)*L n≤(n:ℝ)^(255/256:ℝ)*(L n)^2 := calc
    _ ≤ (Real.sqrt (n:ℝ)*(n:ℝ)^(29/64:ℝ))*L n := by gcongr
    _ = (n:ℝ)^(61/64:ℝ)*L n := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add hnR,show (1/2:ℝ)+29/64=61/64 by norm_num]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      (by nlinarith only [hLn]) (by positivity) (by positivity)
  have htail : (n:ℝ)^(197/256:ℝ)*(Real.sqrt (D:ℝ)*(L n)^2)≤
      (n:ℝ)^(255/256:ℝ)*(L n)^2 := calc
    _ ≤ (n:ℝ)^(197/256:ℝ)*((n:ℝ)^(29/128:ℝ)*(L n)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRootD (by positivity)) (by positivity)
    _ = _ := by
      rw [←mul_assoc,←Real.rpow_add hnR,show (197/256:ℝ)+29/128=255/256 by norm_num]
  change (∑ x ∈ lowPairs n,(Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*F x)) ≤ _
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have b₁ := (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)).trans_eq
    (by ring : (D:ℝ)*L n*Real.sqrt (n:ℝ)=Real.sqrt (n:ℝ)*(D:ℝ)*L n)
  have b₂ := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ)≤(n:ℝ)^(197/256:ℝ))
  exact (add_le_add (b₁.trans hmain) (b₂.trans htail)).trans_eq (by ring)

set_option maxRecDepth 4096 in
theorem low_power_bound (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop, ‖lowSum n‖ ≤ C*(n:ℝ)^(255/256:ℝ)*(L n)^78 := by
  obtain ⟨K,hK,hrect⟩ := B33LowRectangleBudget.rectangle_budget hGRH
  refine ⟨144*K,by positivity,?_⟩
  filter_upwards [hrect,eventually_ge_atTop (1:ℕ)] with n hrect hn
  unfold lowSum
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  rw [show 144*K*(n:ℝ)^(255/256:ℝ)*(L n)^78=
    2*(72*K*(n:ℝ)^(255/256:ℝ)*(L n)^78) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ lowPairs n,36*K*(L n)^76*
      (Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*(Real.sqrt ((x.2:ℝ)*x.1))⁻¹) :=
        sum_le_sum (fun x hx => weighted_bound hK hn hrect x hx)
    _ ≤ 36*K*(L n)^76*(2*(n:ℝ)^(255/256:ℝ)*(L n)^2) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (pairs_budget hn) (by positivity)
    _ = _ := by ring

theorem low_log_rates (hGRH : TwistedGRH.GRHH) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ‖lowSum n‖ ≤ (n:ℝ)/(L n)^a := by
  obtain ⟨C,hC,h⟩ := low_power_bound hGRH
  filter_upwards [h,eventually_ge_atTop (1:ℕ),
    B33LogPower.eventually_log_le_rpow (a+78) (by norm_num : (0:ℝ)<1/256)
      (one_div_pos.mpr hC)] with n h hn hlog
  have hLn : 0<L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  apply h.trans
  apply (le_div_iff₀ (pow_pos hLn _)).2
  calc
    _ = C*(n:ℝ)^(255/256:ℝ)*(L n)^(a+78) := by rw [pow_add]; ring
    _ ≤ C*(n:ℝ)^(255/256:ℝ)*(1/C*(n:ℝ)^(1/256:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      have heq : (n:ℝ)^(255/256:ℝ)*(n:ℝ)^(1/256:ℝ)=n := by
        rw [←Real.rpow_add hnR,show (255/256:ℝ)+1/256=1 by norm_num,Real.rpow_one]
      field_simp
      simpa only [mul_comm] using heq

theorem frozen_iff_rest (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    B33TargetBridge.FrozenTarget ↔ B33TargetBridge.lowerSmall restSum := by
  apply (frozen_iff_rectangles hRH).trans
  apply B33TargetBridge.lowerSmall_transfer
  intro ε hε
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (1/ε)
  filter_upwards [low_log_rates hGRH 1,hlog] with n h hlog
  have hL : 0<L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hlarge : 1/ε≤L n := by
    change 1/ε≤Real.log (n:ℝ) at hlog
    unfold L
    linarith
  rw [rectangleSum_split,add_sub_cancel_right]
  rw [pow_one] at h
  apply h.trans
  apply (div_le_iff₀ hL).2
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hlarge) (Nat.cast_nonneg n)
  linarith only [hh]

end
end B33LowConductorSum

end

section

namespace B33CoarsePowerBudget

open Finset Filter Real ArithmeticFunction B33CoarseRectangleGRH B33MixedConductorForm
open B33FrozenRectangles (cofactorsAt dyadicRange)
open B33FrozenRectangleScales (rectangle_scales)
open B33GridPrimeWindow (stop)
open B33FrozenData (U small)
open B33CenteredMixed (smallPrimes largePrimes)
open B33FrozenGridReduction (mesh small_specs)
open B33LowConductorSum (cutoff dyadic_count mesh_count)
open B33MovingBoundaryGrid (cell includesCell)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def qBudget (n q : ℕ) : ℝ :=
  Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*(Real.sqrt (q:ℝ))⁻¹

def tagMass (n e : ℕ) : ℝ := ((e/common n e).totient:ℝ)⁻¹

private theorem qBudget_nonneg (n q : ℕ) : 0≤qBudget n q := by unfold qBudget; positivity

private theorem tagMass_nonneg (n e : ℕ) : 0≤tagMass n e := by unfold tagMass; positivity

theorem coarse_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ n : ℕ in atTop,∀ q e H j k : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) →
      ‖coarseAt n q e H j k‖ ≤ K*(L n)^4*qBudget n q*tagMass n e := by
  obtain ⟨K,hK,h⟩ := coarse_rectangle_bound hGRH
  obtain ⟨D,hD,hdiv⟩ := B33Input.HalfW.divisorPower 2 (by decide)
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  refine ⟨8*K*Real.sqrt D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  intro q e H j k hq he
  let g := common n e
  let A := ((cofactorsAt n e j).filter (fun u => cell (2^j) H (g*u)=k))
  let P := ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k))
  have he₀ := (mem_Ioc.mp he).1
  have hg : 0<g := Nat.gcd_pos_of_pos_right n he₀
  have hq₀ := (small_specs hq).1.pos
  by_cases hA : A.Nonempty
  swap
  · have hz : coarseAt n q e H j k=0 := by
      unfold coarseAt B33CoarseProjection.coarseRectangle B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A.filter _,_)/_ = _
      simp [not_nonempty_iff_eq_empty.mp hA]
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (qBudget_nonneg n q)) (tagMass_nonneg n e)
  by_cases hP : P.Nonempty
  swap
  · have hz : coarseAt n q e H j k=0 := by
      unfold coarseAt B33CoarseProjection.coarseRectangle B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A.filter _,_)/_ = _
      simp [not_nonempty_iff_eq_empty.mp hP]
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (qBudget_nonneg n q)) (tagMass_nonneg n e)
  obtain ⟨hscale,hPt⟩ := rectangle_scales he₀ hA hP
  have hb := B33LowRectangleBudget.scale_envelope (A := 2^j) (P₀ := stop n q (2^j) H k)
    hn hg hq₀ hD₀ hK.le (hdiv g hg) hscale hPt
  apply (h q e H j k hq he).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (tagMass_nonneg n e)
  apply hb.trans
  unfold qBudget
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_eq_mul_inv]
  have hgR : (1:ℝ)≤g := by exact_mod_cast hg
  have hqR : (0:ℝ)<q := by exact_mod_cast hq₀
  have hmul : (q:ℝ)≤(g:ℝ)*q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgR hqR.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.sqrt_pos.2 hqR) (Real.sqrt_le_sqrt hmul)) (by positivity))

theorem q_mass {n : ℕ} (hn : 1 ≤ n) :
    (∑ q ∈ smallPrimes n,qBudget n q) ≤ 2*(n:ℝ)^(253/256:ℝ)*L n := by
  let Q := smallPrimes n
  let S := small n
  let f : ℕ → ℝ := fun q => (Real.sqrt (q:ℝ))⁻¹
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hL : 1≤L n := by unfold L; linarith [Real.log_nonneg hn1]
  have hQS : Q ⊆ Ioc 0 S := by
    intro q hq
    have h := small_specs hq
    exact mem_Ioc.mpr ⟨h.1.pos,h.2.2.1⟩
  have hSr : (S:ℝ)≤(n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
  have hSn : S≤n := by exact_mod_cast hSr.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hcard : (Q.card:ℝ)≤(S:ℝ) := by
    exact_mod_cast (card_le_card hQS).trans_eq (by simp)
  have hH : (harmonic S:ℝ)≤L n :=
    (B33DivisorMoment.real_harmonic_mono hSn).trans (harmonic_le_one_add_log n)
  have hsq : (∑ q ∈ Q,(f q)^2)≤(harmonic S:ℝ) := by
    have ht (q : ℕ) : f q^2=(q:ℝ)⁻¹ := by
      unfold f
      rw [inv_pow,Real.sq_sqrt (by positivity)]
    simp_rw [ht]
    rw [B33DivisorMoment.real_harmonic_eq_sum]
    exact sum_le_sum_of_subset_of_nonneg hQS (fun _ _ _ => by positivity)
  have hrs : (∑ q ∈ Q,f q)≤(n:ℝ)^(7/32:ℝ)*L n := by
    apply (sq_le_sq₀ (sum_nonneg (fun q _ => by unfold f; positivity)) (by positivity)).1
    have hH' : (harmonic S:ℝ)≤(L n)^2 := hH.trans (by nlinarith only [hL,sq_nonneg (L n-1)])
    calc
      _ ≤ (Q.card:ℝ)*(∑ q ∈ Q,f q^2) := sq_sum_le_card_mul_sum_sq
      _ ≤ (n:ℝ)^(7/16:ℝ)*(L n)^2 :=
        mul_le_mul (hcard.trans hSr) (hsq.trans hH') (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [mul_pow,←Real.rpow_mul_natCast hnR.le]
        norm_num
  unfold qBudget
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  change (Q.card:ℝ)*Real.sqrt (n:ℝ)+(n:ℝ)^(197/256:ℝ)*∑ q ∈ Q,f q ≤ _
  have ha : (Q.card:ℝ)*Real.sqrt (n:ℝ)≤(n:ℝ)^(253/256:ℝ)*L n := by
    calc
      _ ≤ (n:ℝ)^(7/16:ℝ)*Real.sqrt (n:ℝ) :=
        mul_le_mul_of_nonneg_right (hcard.trans hSr) (by positivity)
      _ = (n:ℝ)^(15/16:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hnR]; norm_num
      _ ≤ (n:ℝ)^(253/256:ℝ)*1 := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  have hb : (n:ℝ)^(197/256:ℝ)*(∑ q ∈ Q,f q)≤(n:ℝ)^(253/256:ℝ)*L n := calc
    _ ≤ (n:ℝ)^(197/256:ℝ)*((n:ℝ)^(7/32:ℝ)*L n) := mul_le_mul_of_nonneg_left hrs (by positivity)
    _ = _ := by rw [←mul_assoc,←Real.rpow_add hnR]; norm_num
  linarith only [ha,hb]

end
end B33CoarsePowerBudget

end

section

namespace B33FineDispersionReduction

open Finset Filter Real ArithmeticFunction B33CoarsePowerBudget B33CoarseRectangleGRH
open B33FrozenRectangles (dyadicRange)
open B33FrozenData (U small)
open B33CenteredMixed (smallPrimes)
open B33FrozenGridReduction (mesh small_specs)
open B33LowConductorSum (cutoff restSum dyadic_count mesh_count)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def projectedSum (n : ℕ) (rect : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  (2:ℂ)*∑ q ∈ smallPrimes n,∑ e ∈ (Ioc 0 (U n)).filter (fun e => cutoff n < q*e),
    (vonMangoldt q:ℂ)*(moebius e:ℂ)*∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),rect n q e (mesh n) j k

theorem rest_split (n : ℕ) :
    restSum n=projectedSum n fineAt+projectedSum n coarseAt := by
  unfold restSum projectedSum B33LowConductorSum.weighted
  rw [←mul_add]
  simp only [←sum_add_distrib,←mul_add]
  apply congrArg (fun x : ℂ => (2:ℂ)*x)
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro e he
  apply congrArg (fun x : ℂ => (vonMangoldt q:ℂ)*(moebius e:ℂ)*x)
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact rectangle_split hq (mem_filter.mp he).1

private theorem weighted_bound {K : ℝ} (hK : 0<K) {n q e : ℕ}
    (hn : 1≤n) (hq : q ∈ smallPrimes n)
    (h : ∀ j k : ℕ,‖coarseAt n q e (mesh n) j k‖≤K*(L n)^4*qBudget n q*tagMass n e) :
    ‖(vonMangoldt q:ℂ)*(moebius e:ℂ)*
      ∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),coarseAt n q e (mesh n) j k‖ ≤
        36*K*(L n)^76*(qBudget n q*tagMass n e) := by
  obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hnq : q≤n := hqs.trans (Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn' (by norm_num)))
  have hnq' : (q:ℝ)≤n := by exact_mod_cast hnq
  have hL : 0≤L n := by unfold L; linarith [Real.log_nonneg hn']
  have hΛ : ‖(vonMangoldt q:ℂ)‖≤L n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast hqP.pos) hnq').trans
      (by unfold L; linarith))
  have hμ : ‖(moebius e:ℂ)‖≤1 := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact B33Kernel.moebius_abs_le e
  let W := K*(L n)^4*qBudget n q*tagMass n e
  have hW : 0≤W := by unfold W qBudget tagMass; positivity
  have hS : ‖∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),coarseAt n q e (mesh n) j k‖ ≤
      ((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*W := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ dyadicRange n,∑ _k ∈ range (4*mesh n),W := by
        apply sum_le_sum
        intro j _
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun k _ => h j k)
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (L n*1)*(((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*W) :=
      mul_le_mul (mul_le_mul hΛ hμ (norm_nonneg _) hL) hS (norm_nonneg _) (by positivity)
    _ ≤ (L n*1)*((3*L n)*(12*(L n)^70)*W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hW
      exact mul_le_mul (dyadic_count hn) (mesh_count n) (by positivity) (by positivity)
    _ = _ := by dsimp only [W]; ring

set_option maxRecDepth 4096 in
theorem coarse_power_bound (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      ‖projectedSum n coarseAt‖≤C*(n:ℝ)^(507/512:ℝ)*(L n)^78 := by
  obtain ⟨K,hK,hw⟩ := coarse_bound hGRH
  obtain ⟨D,hD,hDmass⟩ := B33CoarseTotientMass.reciprocal_totient_mass
  refine ⟨144*K*D,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hw hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let T := (36*K*(L n)^76)
  have hT : 0≤T := by unfold T; positivity
  let Q := smallPrimes n
  let E := Ioc 0 (U n)
  let f q := E.filter (fun e => cutoff n < q*e)
  let Z q e : ℂ := (vonMangoldt q:ℂ)*(moebius e:ℂ)*
    ∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),coarseAt n q e (mesh n) j k
  have hFactor : (∑ q ∈ Q,∑ e ∈ E,T*(qBudget n q*tagMass n e)) =
      T*((∑ q ∈ Q,qBudget n q)*(∑ e ∈ E,tagMass n e)) := by
    simp_rw [←mul_sum]
    rw [←sum_mul]
  have hSum : ‖∑ q ∈ Q,∑ e ∈ f q,Z q e‖ ≤
      T*((∑ q ∈ Q,qBudget n q)*(∑ e ∈ E,tagMass n e)) := by
    apply (norm_sum_le _ _).trans
    rw [←hFactor]
    apply sum_le_sum
    intro q hq
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ e ∈ f q,T*(qBudget n q*tagMass n e) :=
        sum_le_sum (fun e he => weighted_bound hK hn hq
          (fun j k => hw q e (mesh n) j k hq (mem_filter.mp he).1))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ => by unfold qBudget tagMass; positivity)
  unfold projectedSum
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  change 2*‖∑ q ∈ Q,∑ e ∈ f q,Z q e‖ ≤ _
  calc
    _ ≤ 2*(T*((∑ q ∈ Q,qBudget n q)*(∑ e ∈ E,tagMass n e))) :=
      mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ ≤ 2*(T*((2*(n:ℝ)^(253/256:ℝ)*L n)*(D*(n:ℝ)^(1/512:ℝ)*L n))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hT
      exact mul_le_mul (q_mass hn) (hDmass n hn)
        (sum_nonneg (fun e _ => by unfold tagMass; positivity)) (by positivity)
    _ = _ := by
      have h : (n:ℝ)^(253/256:ℝ)*(n:ℝ)^(1/512:ℝ)=(n:ℝ)^(507/512:ℝ) := by
        rw [←Real.rpow_add hnR]
        norm_num
      unfold T
      linear_combination (144*K*D*(L n)^78)*h

theorem frozen_iff_fine (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    B33TargetBridge.FrozenTarget ↔ B33TargetBridge.lowerSmall (fun n => projectedSum n fineAt) := by
  apply (B33LowConductorSum.frozen_iff_rest hRH hGRH).trans
  apply B33TargetBridge.lowerSmall_transfer
  intro ε hε
  obtain ⟨C,hC,h⟩ := coarse_power_bound hGRH
  filter_upwards [h,eventually_ge_atTop (1:ℕ),
    B33LogPower.eventually_log_le_rpow 78 (by norm_num : (0:ℝ)<5/512)
      (div_pos hε hC)] with n h hn hlog
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [rest_split,add_sub_cancel_left]
  apply h.trans
  calc
    _ ≤ C*(n:ℝ)^(507/512:ℝ)*(ε/C*(n:ℝ)^(5/512:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      have heq : (n:ℝ)^(507/512:ℝ)*(n:ℝ)^(5/512:ℝ)=n := by
        rw [←Real.rpow_add hnR,show (507/512:ℝ)+5/512=1 by norm_num,Real.rpow_one]
      have hc : C*(ε/C)=ε := by field_simp
      calc
        _ = (C*(ε/C))*((n:ℝ)^(507/512:ℝ)*(n:ℝ)^(5/512:ℝ)) := by ring
        _ = _ := by rw [hc,heq]

end
end B33FineDispersionReduction

end
