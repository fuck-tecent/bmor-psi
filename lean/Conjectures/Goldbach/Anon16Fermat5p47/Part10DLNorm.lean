import Conjectures.Goldbach.Anon16Fermat5p47.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLPack
import Conjectures.Goldbach.Anon16Fermat5p11.Part031

import Conjectures.Goldbach.Anon16Fermat5p47.Part2Class

/- Adapted from quietsmile’s Anon16Fermat5p29.Part7DNorm and bangbangcow's exponent 11
   Parts 010 and 031. Compute the resultant modulo a power of 1693 and
   recover the absolute value using the complex embedding bound. -/
namespace Fermat547.DLinearCert
open Polynomial Fermat511.NormCert NumberField Fermat547.D47

instance modnz : NeZero modulus := ⟨by decide⟩

instance modgt : Fact (1 < modulus) := ⟨by decide⟩

abbrev Z := ZMod modulus

def linProd : List ℤ → List ℤ
  | [] => [1]
  | r :: rs => times [-r,1] (linProd rs)

theorem monoProd (rs : List ℤ) :
    (valAt (X : Z[X]) (linProd rs)).Monic := by
  induction rs with
  | nil => simp [linProd,valAt]
  | cons r rs ih =>
    rw [linProd,valAt_times]
    have h : valAt (X : Z[X]) [-r,1] = X - C (r:Z) := by
      simp [valAt,sub_eq_add_neg,add_comm]
    rw [h]
    exact (monic_X_sub_C _).mul ih

theorem modVal (u : List ℤ) :
    valAt (X : Z[X]) (u.map (fun c => c % (modulus:ℤ))) = valAt (X : Z[X]) u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have hc : (((c % (modulus:ℤ)):ℤ):Z) = c := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.emod_emod _ _
    have he := congrArg (C : Z →+* Z[X]) hc
    rw [map_intCast,map_intCast] at he
    rw [List.map_cons,valAt,valAt,ih,he]

set_option maxHeartbeats 140000000 in
theorem split47 : valAt (X : Z[X]) (linProd roots47) = X^47 - C (2980232238769531250:Z) := by
  let v : List ℤ := [-2980232238769531250,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  have he : (linProd roots47).map (fun c => c % (modulus:ℤ)) =
      v.map (fun c => c % (modulus:ℤ)) := by decide +kernel
  rw [←modVal,he,modVal]
  rw [map_ofNat]
  simp [v,valAt]
  ring

def prodAt (u : List ℤ) (rs : List ℤ) := (rs.map (atInt u)).prod

theorem resProd (u rs : List ℤ) (n : ℕ) (hn : (valAt (X:Z[X]) u).natDegree ≤ n) :
    let f := valAt (X:Z[X]) (linProd rs)
    resultant f (valAt X u) f.natDegree n = (prodAt u rs:Z) := by
  induction rs with
  | nil => simp [linProd,valAt,prodAt]
  | cons r rs ih =>
    have h : valAt (X : Z[X]) [-r,1] = X - C (r:Z) := by
      simp [valAt,sub_eq_add_neg,add_comm]
    dsimp only at ih ⊢
    rw [linProd,valAt_times,h,(monic_X_sub_C _).natDegree_mul (monoProd rs),
      resultant_mul_left _ _ _ _ hn,ih,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hn]
    have he : eval (r:Z) (valAt (X:Z[X]) u) = (atInt u r:Z) := by
      change (evalRingHom (r:Z)) _ = (Int.castRingHom Z) (atInt u r)
      rw [←valAt_int,valAt_map,valAt_map,coe_evalRingHom,eval_X]
      rfl
    rw [he,prodAt,prodAt,List.map_cons,List.prod_cons,Int.cast_mul]

theorem norm_res (u : List ℤ) :
    (Algebra.norm ℤ (valAt lambda u) : Z) = (prodAt u roots47:Z) := by
  classical
  let g := valAt (X:ℤ[X]) u
  let f : ℤ[X] := X^47 - C 2980232238769531250
  have H : Algebra.norm ℤ (valAt lambda u) = resultant f g 47 g.natDegree := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,RingOfIntegers.coe_eq_algebraMap,valAt_map]
    change Algebra.norm ℚ (valAt beta u) = Int.castRingHom ℚ (resultant f g 47 g.natDegree)
    rw [← resultant_map_map]
    obtain ⟨pb,hd,hx⟩ := Certificate.pureBasis field_degree (v:=26) (x:=lambda)
      (by simpa only [Certificate.radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using lambda_pow)
    change pb.gen = beta at hx
    have hf : f.map (Int.castRingHom ℚ) = minpoly ℚ pb.gen := by
      have h : pb.gen^47 = 2980232238769531250 := by rw [hx, beta_pow]; norm_num
      rw [show f = X^47 - C 2980232238769531250 from rfl, Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_ofNat]
      apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
      · apply minpoly.dvd
        rw [map_sub,map_pow,aeval_X,h,aeval_C,map_ofNat,sub_self]
      · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
    let A := g.map (Int.castRingHom ℚ)
    have hA : A.natDegree ≤ g.natDegree := natDegree_map_le
    have ha : aeval pb.gen A = valAt beta u := by
      change ((aeval pb.gen).toRingHom.comp (mapRingHom (Int.castRingHom ℚ))) (valAt X u) = _
      rw [valAt_map]
      simp [hx]
    rw [hf,← ha]
    have he := pb.natDegree_minpoly.trans hd
    have hi := pb.isIntegral_gen
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [Algebra.norm_eq_prod_embeddings,←he,F511Norm.resultant_prod (minpoly.monic hi) _ hA]
    let e := pb.liftEquiv' (B:=AlgebraicClosure ℚ)
    rw [Fintype.prod_equiv e (fun σ => σ (aeval pb.gen A)) (fun z => aeval z.val A) ?_]
    · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
        Finset.prod_eq_multiset_prod, Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
      exact nodup_roots (minpoly.irreducible hi).separable.map
    · intro σ
      rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,aeval_algHom_apply]
  rw [H]
  change Int.castRingHom Z (resultant f g 47 g.natDegree) = _
  rw [← resultant_map_map]
  have hf : f.map (Int.castRingHom Z) = X^47 - C 2980232238769531250 := by rw [map_ofNat];simp [f]
  have hg : g.map (Int.castRingHom Z) = valAt (X:Z[X]) u := by
    change mapRingHom (Int.castRingHom Z) (valAt X u) = _
    rw [valAt_map];simp
  have hle := natDegree_map_le (p:=g) (f:=Int.castRingHom Z)
  rw [hg] at hle
  have he := resProd u roots47 g.natDegree hle
  dsimp only at he
  rw [split47,natDegree_X_pow_sub_C] at he
  rw [hf,hg,he]

theorem val_le (u : List ℤ) {z : ℂ} (hz : z^47=2*5^26) :
    ‖valAt z u‖ ≤ (mass u : ℝ) := by
  have hz' : ‖z‖ ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (n:=47) (by norm_num) (by norm_num)
    rw [← norm_pow,hz]
    norm_num [norm_mul,norm_pow]
  induction u with
  | nil => simp [valAt,mass]
  | cons c u ih =>
    rw [valAt,mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
    exact add_le_add le_rfl (mul_le_mul hz' ih (norm_nonneg _) (by norm_num))

theorem norm_le (u : List ℤ) :
    (Algebra.norm ℤ (valAt lambda u)).natAbs ≤ (mass u)^47 := by
  let x := valAt lambda u
  have he := congrArg (algebraMap ℚ ℂ) (Algebra.coe_norm_int x)
  rw [map_intCast,Algebra.norm_eq_prod_embeddings] at he
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_intCast,norm_prod] at hh
  have hb : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x:K)‖ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, (mass u:ℝ) := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun σ _ => ?_)
    let j := σ.toRingHom.comp (algebraMap (𝓞 K) K)
    change ‖j (valAt lambda u)‖ ≤ _
    rw [valAt_map]
    apply val_le u
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [←hh,Finset.prod_const,Finset.card_univ,AlgHom.card,field_degree] at hb
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  exact_mod_cast hb

theorem eval_hor (r : ℕ) (u : List ℤ) :
    (hor r (u.map fun c => (c % (modulus:ℤ)).toNat) : Z) = valAt (r:Z) u := by
  induction u with
  | nil => simp [hor,valAt]
  | cons c u ih =>
    have hn : 0 ≤ c % (modulus:ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne modulus)
    have hc : (((c % (modulus:ℤ)).toNat:ℕ):Z) = c := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hn,ZMod.intCast_eq_intCast_iff]
      exact Int.emod_emod _ _
    rw [List.map_cons,hor]
    change (((((c % (modulus:ℤ)).toNat + r * hor r (u.map fun d => (d % (modulus:ℤ)).toNat)) % modulus : ℕ)):Z) = _
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add,Nat.cast_mul,hc,ih,valAt]

theorem prod_eq (u rs : List ℤ) (hrs : ∀ r ∈ rs, 0 ≤ r) :
    (nprod (u.map fun c => (c % (modulus:ℤ)).toNat) rs : Z) = (prodAt u rs:Z) := by
  induction rs with
  | nil => simp [nprod,prodAt]
  | cons r rs ih =>
    have hr := hrs r List.mem_cons_self
    rw [nprod]
    let w := u.map fun d => (d % (modulus:ℤ)).toNat
    change (((hor r.toNat w * nprod w rs % modulus : ℕ)):Z) = _
    rw [ZMod.natCast_mod,Nat.cast_mul,eval_hor,
      ih (fun i hi => hrs i (List.mem_cons_of_mem _ hi)),←Int.cast_natCast,Int.toNat_of_nonneg hr,
      prodAt,prodAt,List.map_cons,List.prod_cons,Int.cast_mul,←valAt_int]
    exact congrArg (fun z : Z => z * ↑(List.map (atInt u) rs).prod) (valAt_map (Int.castRingHom Z) r u).symm

theorem size_eq (u : List ℤ) (h : 2 * mass u ^ 47 < modulus) :
    size u = (Algebra.norm ℤ (valAt lambda u)).natAbs := by
  have he := (norm_res u).trans (prod_eq u roots47 (by decide +kernel)).symm
  change _ = (residue u : Z) at he
  have hr : residue u < modulus := by
    unfold residue
    generalize roots47 = rs
    cases rs with
    | nil => exact (show 1 < modulus by decide)
    | cons r rs => exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have hl := norm_le u
  rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff] at he
  unfold size
  generalize Algebra.norm ℤ (valAt lambda u) = x at *
  generalize residue u = y at *
  generalize modulus = m at *
  change x % (m:ℤ) = (y:ℤ) % (m:ℤ) at he
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ y) (by omega : (y:ℤ) < m)] at he
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)] at he
    omega
  · have h' := Int.add_emod_right x (m:ℤ)
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ x+(m:ℤ)) (by omega),he] at h'
    omega

end Fermat547.DLinearCert
