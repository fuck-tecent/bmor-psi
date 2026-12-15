import Conjectures.Goldbach.Anon16Fermat5p37.Part5Cyclo

/- Adapted from kkkkkkyle's Anon16Fermat5p13 BRam, BPair, BStep (01d27d29b).
Here we use principal ideals only after extracting powers of ideals. -/
noncomputable section
namespace F537Real
open NumberField
open scoped NumberField
namespace Extract
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩
theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (37:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 37 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 37)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

theorem rational_pow (x : R) : ∃ n : ℤ, lam^18 ∣ x^37-n := by
  obtain ⟨n,hn⟩ := lam_residue x
  refine ⟨n^37,lam_ramified.dvd.trans ?_⟩
  have h : (37:R) ∣ (x-n)^37 :=
    lam_ramified.symm.dvd.trans ((pow_dvd_pow lam (by decide : 18 ≤ 37)).trans
      (pow_dvd_pow_of_dvd hn _))
  let I : Ideal R := Ideal.span {37}
  let : CharP (R ⧸ I) 37 := by
    have hnu : (↑(37:ℕ):R) ∈ nonunits R := by
      rw [Nat.cast_ofNat]
      exact fun hu => lam_prime.not_isUnit (isUnit_of_dvd_unit
        ((dvd_pow_self lam (by decide : 18 ≠ 0)).trans lam_ramified.dvd) hu)
    simpa only [Nat.cast_ofNat] using CharP.quotient R 37 hnu
  have he : Ideal.Quotient.mk I ((x-n)^37) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [map_pow,map_sub,sub_pow_char] at he
  rw [Int.cast_pow,map_sub,map_pow,map_pow,he]

theorem ratio {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^37)
    (he : (37:R) ∣ x^37*u-y^37) : Primary u := by
  obtain ⟨m,hm⟩ := rational_pow x
  obtain ⟨n,hn⟩ := rational_pow y
  have hcm : IsCoprime (37:ℤ) m := by
    apply p37.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 18 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*37+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  refine ⟨hu,b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem extract (hc : ¬37 ∣ NumberField.classNumber K)
    {x y z : R} (hxy : IsCoprime x y) (he : Associated (z^37) (x*y)) :
    ∃ w : R, Associated (w^37) x := by
  have eq : Ideal.span {x} * Ideal.span {y} = Ideal.span {z} ^ 37 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr he.symm
  obtain ⟨I,hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime
    ((Ideal.isCoprime_span_singleton_iff x y).mpr hxy) eq
  have hIp : (I^37).IsPrincipal := by rw [←hI]; infer_instance
  have hp := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime
    ((by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr hc) hIp
  obtain ⟨w,hw⟩ := (Submodule.isPrincipal_iff I).mp hp
  refine ⟨w,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [hI,hw,Ideal.span_singleton_pow]

open Cyclo
def c (i : Fin 18) : R := ↑((unitA i).unit⁻¹)
theorem c_mul (i : Fin 18) : c i * A i = 1 := (unitA i).unit.inv_mul

theorem diff_c (i j : Fin 18) (h : i ≠ j) : IsUnit (c i - c j) := by
  have e : (c i-c j)*(A i*A j) = A j-A i := by
    linear_combination A j * c_mul i - A i * c_mul j
  exact isUnit_of_dvd_unit ⟨_,e.symm⟩ (diff_unit j i h.symm)

theorem cf_prod (b d : R) : H b (lam*d) = 37 * ∏ i, (b+c i*d) := by
  rw [H_prod,← prod_A,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  linear_combination -lam*d*c_mul i

theorem row {q b a d : R} (he : lam*d=a*q^2) (ρ : R →+* ZMod 149)
    (s : ℕ) (hs : s=1 ∨ s=2) (hr : ρ lam = T (16^s)) (i : Fin 18) :
    ρ (b+c i*d) = ρ b + ρ (a*q^2)*v s i := by
  have hm : ρ (lam*A i) * v s i = 1 := by
    rw [map_mul,A,u,map_U,hr,TU (by rcases hs with rfl|rfl <;> decide),←pow_mul]
    unfold T v
    apply mul_inv_cancel₀
    exact (show ∀ j : Fin 18, 2-(16:ZMod 149)^(s*(j.val+1))-
      ((16:ZMod 149)^(s*(j.val+1)))⁻¹ ≠ 0 by
      rcases hs with rfl|rfl <;> decide +kernel) i
  rw [map_add,←he]
  congr 1
  calc
    ρ (c i*d) = ρ (c i*d) * (ρ (lam*A i)*v s i) := by rw [hm,mul_one]
    _ = _ := by
      rw [←mul_assoc,←map_mul,show c i*d*(lam*A i)=lam*d by linear_combination lam*d*c_mul i]

theorem cp {b d : R} (h : IsCoprime b d) {i j : Fin 18} (hij : i ≠ j) :
    IsCoprime (b+c i*d) (b+c j*d) := by
  have hcp : IsCoprime (b+c i*d) ((c i-c j)*d) :=
    (isCoprime_mul_unit_left_right (diff_c i j hij) _ _).mpr (h.add_mul_right_left _)
  rw [show b+c j*d=(b+c i*d)-(c i-c j)*d by ring]
  simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1

theorem all_extract (hc : ¬37 ∣ NumberField.classNumber K)
    {q b d : R} (h5 : (5:R) ∣ q) (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (hbd : IsCoprime b d)
    (hp : Almost (q*H b (lam*d))) :
    Almost q ∧ ∀ i, ∃ x : R, ∃ e : Rˣ, b+c i*d=x^37*↑e := by
  let F := fun i => b+c i*d
  obtain ⟨m,z,hm,hz⟩ := hp
  have hs : Supported (37*m) :=
    Supported.mul (m:=37)
      ⟨18,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩ hm
  have hq : IsCoprime q (∏ i, F i) := by
    apply IsCoprime.prod_right
    intro i _
    obtain ⟨t,ht⟩ := hd
    unfold F
    rw [ht,←mul_assoc,mul_comm (c i) q,mul_assoc]
    exact hb.add_mul_left_right _
  have hcop : IsCoprime (q*(37*m)) (∏ i, F i) := by
    obtain ⟨n,hn⟩ := hs
    exact hq.mul_left (((hq.of_isCoprime_of_dvd_left h5).mul_left
      (hq.of_isCoprime_of_dvd_left hl)).pow_left.of_isCoprime_of_dvd_left hn)
  rw [cf_prod,show q*(37*∏ i, F i)*m=q*(37*m)*(∏ i,F i) by ring] at hz
  obtain ⟨w,hw⟩ := extract hc hcop hz
  refine ⟨⟨37*m,w,hs,hw⟩,?_⟩
  rw [mul_comm (q*(37*m))] at hz
  obtain ⟨v,hv⟩ := extract hc hcop.symm hz
  intro i
  rw [← Finset.mul_prod_erase _ F (Finset.mem_univ i)] at hv
  have hcp : IsCoprime (F i) (∏ j ∈ Finset.univ.erase i, F j) :=
    IsCoprime.prod_right (fun _ hj => cp hbd (Finset.mem_erase.mp hj).1.symm)
  obtain ⟨x,e,he⟩ := extract hc hcp hv
  exact ⟨x,e,he.symm⟩

theorem primary_ratio {b d : R} (hd : (37:R) ∣ d) (hbd : IsCoprime b d)
    {X : Fin 18 → R} {E : Fin 18 → Rˣ}
    (he : ∀ i, b+c i*d=X i^37*↑(E i)) (i j : Fin 18) :
    Primary (↑(E i / E j) : R) := by
  apply ratio (x:=X i) (y:=X j) (E i/E j).isUnit
  · intro hh
    apply lam_prime.not_isUnit
    have hld := (dvd_pow_self lam (by decide : 18 ≠ 0)).trans (lam_ramified.dvd.trans hd)
    exact (hbd.add_mul_right_left (c i)).isUnit_of_dvd'
      (by rw [he];exact dvd_mul_of_dvd_left hh _) hld
  · have eq : X i^37*↑(E i/E j)-X j^37 =
        d*((c i-c j)*(↑(E j)⁻¹:R)) := by
      rw [div_eq_mul_inv,Units.val_mul,←mul_assoc,←he]
      have h : (b+c j*d)*(↑(E j)⁻¹:R)=X j^37 := by rw [he,mul_assoc,(E j).mul_inv,mul_one]
      linear_combination h
    rw [eq]
    exact dvd_mul_of_dvd_left hd _

end Extract

open Extract in
theorem factorize (hc : ¬37 ∣ NumberField.classNumber K)
    {P : Places} {q b a : R} (h : Datum P q b a) : Nonempty (Factors P q b a) := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^37*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^18*t,by unfold d; rw [ht];ring⟩
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 19 ≠ 0)).trans h.ram
  have hd37 : (37:R) ∣ d := lam_ramified.symm.dvd.trans
    (((pow_dvd_pow lam (by decide : 18 ≤ 19)).trans h.ram).trans hd)
  have ha : a ∣ q := h.c.elim (fun e => e.symm ▸ one_dvd q) (fun e => e.symm ▸ h.five)
  have htb : IsCoprime b t := h.cp.symm.of_isCoprime_of_dvd_right
    (show t ∣ q by rw [ht]; exact dvd_mul_left _ _)
  have hdb : IsCoprime b d :=
    ((h.cp.symm.of_isCoprime_of_dvd_right ha).mul_right
      (h.cp.symm.of_isCoprime_of_dvd_right hld).pow_right).mul_right htb.pow_right
  obtain ⟨hq,hx⟩ := all_extract hc h.five hld h.cp hd hdb (by rw [he]; exact h.prod)
  choose X E hE using hx
  refine ⟨d,he,hq,fun i => b+c i*d,X,E,hE,primary_ratio hd37 hdb hE,?_,
    cp hdb (by decide),row he P.r 1 (.inl rfl) (by simpa [Cyclo.T] using P.rL),
    row he P.s 2 (.inr rfl) P.sL,?_⟩
  · exact ⟨(diff_c 0 1 (by decide)).unit,by
      rw [IsUnit.unit_spec]; ring⟩
  · rw [←he,cf_prod]

end F537Real
