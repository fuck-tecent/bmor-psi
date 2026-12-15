import Conjectures.Goldbach.Anon16Fermat5p19.Cluster044
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster037

section
namespace F519Half
open Polynomial

theorem odd_coe {s:ℤ} (h:Odd s) : two s=1 := by
  obtain ⟨n,rfl⟩ := h
  rw [map_add,map_mul,map_one,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul,zero_add]

theorem factor_coeff {N:ℕ} {W:ℤ[X]} (hs:Shape (N+1) (W.map rat)) :
    (∀ i, (2:ℤ)^((2*N+2)*i) ∣ W.coeff i) ∧
    (Odd (W.coeff 0) → ∃ u:ℤ, Odd u ∧ W.coeff 1=2^(2*N+2)*u) := by
  obtain ⟨a,U,ha,h0,h1,he⟩ := hs
  have heq (i:ℕ) : a*(W.coeff i:ℚ)=(U.coeff i:ℚ)*2^((2*N+2)*i) := by
    have h := congrArg (fun p:ℚ[X] => p.coeff i) he
    simpa only [coeff_C_mul,coeff_map,rat,Int.coe_castRingHom,comp_C_mul_X_coeff,←pow_mul,
      Nat.mul_add,Nat.mul_one] using h
  have hzero : a*(W.coeff 0:ℚ)=U.coeff 0 := by simpa using heq 0
  have hcross (i:ℕ) : U.coeff 0*W.coeff i=W.coeff 0*U.coeff i*2^((2*N+2)*i) := by
    have hi : (U.coeff 0:ℚ)*W.coeff i=(W.coeff 0:ℚ)*U.coeff i*2^((2*N+2)*i) := by
      linear_combination (W.coeff 0:ℚ)*heq i - (W.coeff i:ℚ)*hzero
    exact_mod_cast hi
  have hcop : IsCoprime (2:ℤ) (U.coeff 0) := by
    obtain ⟨n,hn⟩ := h0
    exact ⟨-n,1,by rw [hn];ring⟩
  have hd (i:ℕ) : (2:ℤ)^((2*N+2)*i) ∣ W.coeff i :=
    hcop.pow_left.dvd_of_dvd_mul_left (by rw [hcross];exact dvd_mul_left _ _)
  refine ⟨hd,?_⟩
  intro hW
  obtain ⟨u,hu⟩ := hd 1
  rw [Nat.mul_one] at hu
  have ht : U.coeff 0*u=W.coeff 0*U.coeff 1 := by
    apply mul_right_cancel₀ (by positivity : (2:ℤ)^(2*N+2) ≠ 0)
    have h := hcross 1
    rw [Nat.mul_one,hu] at h
    linear_combination h
  refine ⟨u,?_,hu⟩
  apply Int.not_even_iff_odd.mp
  intro hev
  exact (Int.not_even_iff_odd.mpr (hW.mul h1)) (ht ▸ hev.mul_left _)

theorem root_unity {U : ℤ[X]} (hd : U.natDegree < 9) (hn : U.map two ≠ 0)
    {W : ℤ[X]} (hW : W = U^2 %ₘ fZ)
    (he:∀ i, 0 < i → 2 ∣ W.coeff i) :
    U.map two = 1 ∧ Odd (W.coeff 0) := by
  let c : ZMod 2 := W.coeff 0
  have h : W.map two = C c := by
    ext i
    rw [coeff_map,coeff_C]
    rcases i with _|i
    · simp [c,two]
    · rw [ite_eq_right (Nat.succ_ne_zero i)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (he _ (Nat.succ_pos i))
  have hdv : fZ.map two ∣ U.map two ^2 - C c := by
    rw [←h,hW,←Polynomial.map_pow,←Polynomial.map_sub]
    exact Polynomial.map_dvd two (dvd_sub_comm.mp (dvd_modByMonic_sub _ _))
  have hsq : (U.map two - C c)^2 = U.map two ^2-C c := by
    rw [sub_sq,← map_pow,(show ∀ t : ZMod 2, t^2=t by decide) c,
      show (2 : (ZMod 2)[X]) = 0 by simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2:ZMod 2)=0 by decide)]
    simp [sub_eq_add_neg, ←map_neg, (show ∀ t : ZMod 2, -t=t by decide) c]
  rw [←hsq] at hdv
  have hdiv := irreducible_two.prime.dvd_of_dvd_pow hdv
  have hu : U.map two = C c := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hdiv
    rw [fZ_monic.natDegree_map, fZ_deg]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_map_le.trans_lt hd)
      (by rw [natDegree_C];decide))
  have hc0 : c ≠ 0 := fun e => hn (by rw [hu,e,map_zero])
  exact ⟨by rw [hu,(show ∀ a : ZMod 2, a≠0 → a=1 by decide) c hc0,map_one],
    odd_of_nonzero hc0⟩


theorem root_even {U : ℤ[X]} (hd : U.natDegree < 9) (hu : U.map two = 1) :
    ∃ (s:ℤ) (E:ℤ[X]), Odd s ∧ E.coeff 0=0 ∧ E.natDegree<9 ∧ U=C s + 2*E := by
  let s := U.coeff 0
  have hs : two s=1 := by
    have h := congrArg (fun p:(ZMod 2)[X] => p.coeff 0) hu
    simpa only [coeff_map,coeff_one,ite_true] using h
  have ho : Odd s := odd_of_nonzero (by change two s≠0;rw [hs];decide)
  have hdv : C (2:ℤ) ∣ U-C s := by
    rw [C_dvd_iff_dvd_coeff]
    have he : (U-C s).map two=0 := by rw [Polynomial.map_sub,map_C,hs,map_one,hu,sub_self]
    intro i
    have hi := congrArg (fun p:(ZMod 2)[X] => p.coeff i) he
    simp only [coeff_map,coeff_zero] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
  obtain ⟨E,hE⟩ := hdv
  have h0 := congrArg (fun p:ℤ[X] => p.coeff 0) hE
  simp only [coeff_sub,coeff_C,ite_true,coeff_C_mul] at h0
  have hdeg : E.natDegree<9 := by
    rw [←natDegree_C_mul (by decide : (2:ℤ)≠0),←hE]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hd (by rw [natDegree_C];decide))
  refine ⟨s,E,ho,?_,hdeg,?_⟩
  · unfold s at h0
    omega
  · rw [map_ofNat] at hE;linear_combination hE

theorem as_form {U E:ℤ[X]} {s:ℤ} (hU:U=C s+2*E) (hd:E.natDegree<9) :
    U^2 %ₘ fZ=C (s^2) + 4*(C s*E + E^2 %ₘ fZ) := by
  have hsmall : (C (s^2)+4*(C s*E):ℤ[X]).natDegree < fZ.natDegree := by
    rw [fZ_deg]
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · rw [natDegree_C];decide
    · rw [←map_ofNat (C:ℤ →+* ℤ[X]) 4]
      exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_C_mul_le _ _).trans_lt hd)
  have he : U^2=C (s^2)+4*(C s*E)+C (4:ℤ)*E^2 := by rw [hU,map_pow,map_ofNat];ring
  rw [he,add_modByMonic,(modByMonic_eq_self_iff fZ_monic).mpr (degree_lt_degree hsmall),
    C_mul' (4:ℤ),smul_modByMonic,←C_mul',map_ofNat]
  ring

theorem root_normal {N:ℕ} {U:ℤ[X]} (hd:U.natDegree<9) (hn:U.map two≠0)
    (hW:Shape (N+1) (((U^2)%ₘfZ).map rat)) :
    ∃ (s:ℤ) (E G:ℤ[X]), Odd s ∧ E.coeff 0=0 ∧ E.natDegree<9 ∧ U=C s+2*E ∧
      U^2 %ₘ fZ = C (s^2) + 4*G ∧
      (∀ i, (2:ℤ)^((2*N)*i) ∣ E.coeff i) ∧ (∀ i, (2:ℤ)^((2*N)*i) ∣ G.coeff i) ∧
      (∃ u:ℤ, Odd u ∧ G.coeff 1=2^(2*N)*u) ∧
      (∀ i, 2≤ i → (2:ℤ)^((2*N)*i+1) ∣ G.coeff i) := by
  let W := U^2 %ₘ fZ
  obtain ⟨hw,hw1⟩ := factor_coeff hW
  obtain ⟨hu,h0⟩ := root_unity hd hn rfl (fun i hi =>
    (dvd_pow_self _ (show (2*N+2)*i≠0 by positivity)).trans (hw i))
  obtain ⟨s,E,hs,he0,hed,hU⟩ := root_even hd hu
  let G := C s*E + E^2 %ₘ fZ
  have hG : W=C (s^2)+4*G := as_form hU hed
  have hh (i:ℕ) (hi:0 < i) : W.coeff i = 4*G.coeff i := by
    rw [hG,←map_ofNat (C:ℤ →+* ℤ[X]) 4,coeff_add,coeff_C_mul,coeff_C,ite_eq_right hi.ne',zero_add]
  have hdiv (i j:ℕ) (hi:0 < i) (hj:j+2≤(2*N+2)*i) : (2:ℤ)^j ∣ G.coeff i := by
    apply (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp
    rw [←hh i hi,mul_comm,show (4:ℤ) = 2^2 by decide,←pow_add]
    exact (pow_dvd_pow _ hj).trans (hw i)
  have hg (i:ℕ) : (2:ℤ)^((2*N)*i) ∣ G.coeff i := by
    by_cases hi : i=0
    · simp [hi]
    exact hdiv _ _ (by omega) (by rw [Nat.add_mul];omega)
  obtain ⟨u,hou,hu1⟩ := hw1 h0
  have hu' : G.coeff 1=2^(2*N)*u := by
    change W.coeff 1 = _ at hu1
    rw [hh _ (by decide),pow_add] at hu1
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination hu1
  have he (hN:0<2*N) : ∀ i, (2:ℤ) ∣ E.coeff i := by
    have hred : G.map two=C (two (G.coeff 0)) := by
      ext i;rw [coeff_map,coeff_C]
      by_cases hi:i=0
      · simp [hi]
      rw [ite_eq_right hi]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
        ((dvd_pow_self _ (show (2*N)*i≠0 by positivity)).trans (hg i))
    apply additive_root hed he0 (c:=two (G.coeff 0))
    rw [←hred,←Polynomial.map_pow]
    have hv : fZ ∣ E^2+C s*E-G := by
      convert dvd_sub_comm.mp (dvd_modByMonic_sub (E^2) fZ) using 1
      unfold G;ring
    simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_C,
      odd_coe hs,map_one,one_mul] using Polynomial.map_dvd two hv
  refine ⟨s,E,G,hs,he0,hed,hU,hG,weighted_root hs hed hg he rfl,hg,⟨u,hou,hu'⟩,?_⟩
  exact fun i hi => hdiv _ _ (by omega) (by rw [Nat.add_mul];omega)
end F519Half
end

section
noncomputable section
namespace F519Half
open Polynomial

private theorem orient {P Q w : ℚ[X]} (hs : IsSquare (AdjoinRoot.mk f w))
    (h : f ∣ P^2-w*Q^2) : ∃ S : ℚ[X], f ∣ w - S^2 ∧ f ∣ P-S*Q := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨S,rfl⟩ := AdjoinRoot.mk_surjective x
  have he : f ∣ w - S^2 := by
    rw [←AdjoinRoot.mk_eq_zero,map_sub,map_pow,hx,pow_two,sub_self]
  have hprod : f ∣ (P-S*Q)*(P+S*Q) := by
    rw [show (P-S*Q)*(P+S*Q) = (P^2-w*Q^2)+(w-S^2)*Q^2 by ring]
    exact dvd_add h (dvd_mul_of_dvd_left he _)
  rcases f_irreducible.prime.dvd_or_dvd hprod with h'|h'
  · exact ⟨S,he,h'⟩
  · exact ⟨-S,by simpa only [neg_sq] using he,by simpa only [neg_mul,sub_neg_eq_add] using h'⟩

structure BaseData (N : ℕ) (Q : ℚ[X]) where
  p : ℚ[X]
  j : ℚ[X]
  s : ℤ
  E : ℤ[X]
  G : ℤ[X]
  hp : p.natDegree ≤ 6
  hj : j.natDegree ≤ 1
  hs : Odd s
  e : ∀ i, (2:ℤ)^((2*N)*i) ∣ E.coeff i
  g : ∀ i, (2:ℤ)^((2*N)*i) ∣ G.coeff i
  g1 : ∃ u:ℤ, Odd u ∧ G.coeff 1=2^(2*N)*u
  g2 : ∀ i, 2≤ i → (2:ℤ)^((2*N)*i+1) ∣ G.coeff i
  he : fZ ∣ E^2+C s*E-G
  hr : f ∣ p - E.map rat * Q
  hn : p^2+C (rat s)*p*Q-G.map rat*Q^2=f*j^2

private theorem normalize_root {U E G : ℤ[X]} {s : ℤ}
    (hu : U = C s + 2*E) (hw : U^2 %ₘ fZ = C (s^2) + 4*G) :
    fZ ∣ E^2+C s*E-G := by
  have hd := dvd_sub_comm.mp (dvd_modByMonic_sub (U^2) fZ)
  rw [hu] at hd hw
  rw [hw, map_pow, show (C s+2*E)^2 - ((C s)^2+4*G) = 4*(E^2+C s*E-G) by ring] at hd
  have h : f ∣ ((4:ℤ[X])*(E^2+C s*E-G)).map rat := by
    rw [←fZ_rat]
    exact Polynomial.map_dvd rat hd
  rw [Polynomial.map_mul, Polynomial.map_ofNat] at h
  apply (map_dvd_map rat (show Function.Injective rat from Int.cast_injective) fZ_monic).mp
  rw [show fZ.map rat = f from fZ_rat]
  exact (f_irreducible.prime.dvd_or_dvd h).resolve_left (by
    intro h4
    have e := natDegree_le_of_dvd h4 (by norm_num : (4:ℚ[X])≠0)
    rw [f_deg, natDegree_ofNat] at e
    omega)

set_option maxHeartbeats 1000000 in
theorem make_base {N : ℕ} {P Q w M : ℚ[X]} (ha : Shape (N+1) w)
    (hd : w.natDegree ≤ 4) (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 4)
    (hm : M.natDegree ≤ 1) (he : P^2-w*Q^2=f*M^2)
    (hs : IsSquare (AdjoinRoot.mk f w)) : Nonempty (BaseData N Q) := by
  have hw : w ≠ 0 := by
    intro h0
    have := ha.positive
    rw [h0, natDegree_zero] at this
    omega
  obtain ⟨S, hwS, hpS⟩ := orient hs (show f ∣ P^2-w*Q^2 by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨t,U,ht,hU,hdU,hUS,hW⟩ := reduce_clear hw hd hwS
  have hsh : Shape (N+1) ((U^2 %ₘ fZ).map rat) := by
    rw [hW]; exact ha.scale (pow_ne_zero _ ht)
  obtain ⟨s,E,G,hos,_,_,hu,hg,h1,h2,h3,h4⟩ := root_normal hdU hU hsh
  have hgu : fZ ∣ E^2+C s*E-G := normalize_root hu hg
  let p := C (1/2 : ℚ)*(C t*P-C (rat s)*Q)
  let j := C (1/2 : ℚ)*(C t*M)
  refine ⟨⟨p,j,s,E,G,?_,?_,hos,h1,h2,h3,h4,hgu,?_,?_⟩⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans (by omega))))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hm)
  · rw [hu,Polynomial.map_add,map_C,Polynomial.map_mul,Polynomial.map_ofNat] at hUS
    have h : f ∣ C t*P-(C (rat s)+2*E.map rat)*Q := by
      convert dvd_sub (dvd_mul_of_dvd_right hpS (C t)) (dvd_mul_of_dvd_left hUS Q) using 1
      ring
    have hhalf : C (1/2:ℚ)*2 = 1 := by
      rw [←map_ofNat (C:ℚ→+*ℚ[X]) 2,←map_mul]; norm_num
    rw [show p - E.map rat * Q = C (1/2:ℚ)*(C t*P-(C (rat s)+2*E.map rat)*Q) by
      unfold p; linear_combination (E.map rat * Q)*hhalf]
    exact dvd_mul_of_dvd_right h _
  · rw [hg,Polynomial.map_add,map_C,Polynomial.map_mul,Polynomial.map_ofNat,map_pow,map_pow,
      map_pow] at hW
    have hhalf : C (1/2:ℚ)*2 = 1 := by
      rw [←map_ofNat (C:ℚ→+*ℚ[X]) 2,←map_mul]; norm_num
    unfold p j
    linear_combination (C (1/2:ℚ))^2*(C t)^2*he - (C (1/2:ℚ))^2*Q^2*hW +
      (C (1/2:ℚ) * 2 + 1) * G.map rat * Q^2 * hhalf +
      (C (1/2:ℚ)) * C (rat s) * Q * (C (rat s)*Q-C t*P) * hhalf

end F519Half
end
end
