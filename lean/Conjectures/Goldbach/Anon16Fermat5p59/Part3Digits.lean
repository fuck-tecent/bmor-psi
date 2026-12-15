import Conjectures.Goldbach.Anon16Fermat5p59.Part1Reduction

/- Adapted from Anon16Fermat5p37 Part5Extract, Part5Digits and Part5Cert
   (quietsmile, building on kkkkkkyle's Anon16Fermat5p13). -/
noncomputable section
namespace F559Real.Digits
open NumberField NumberField.InfinitePlace
open scoped NumberField
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 709) := ⟨by decide +kernel⟩

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (59:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 59 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 59)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

theorem rational_pow (x : R) : ∃ n : ℤ, lam^29 ∣ x^59-n := by
  obtain ⟨n,hn⟩ := lam_residue x
  refine ⟨n^59,lam_ramified.dvd.trans ?_⟩
  have h : (59:R) ∣ (x-n)^59 :=
    lam_ramified.symm.dvd.trans ((pow_dvd_pow lam (by decide : 29 ≤ 59)).trans
      (pow_dvd_pow_of_dvd hn _))
  let I : Ideal R := Ideal.span {59}
  let : CharP (R ⧸ I) 59 := by
    have hnu : (↑(59:ℕ):R) ∈ nonunits R := by
      rw [Nat.cast_ofNat]
      exact fun hu => lam_prime.not_isUnit (isUnit_of_dvd_unit
        ((dvd_pow_self lam (by decide : 29 ≠ 0)).trans lam_ramified.dvd) hu)
    simpa only [Nat.cast_ofNat] using CharP.quotient R 59 hnu
  have he : Ideal.Quotient.mk I ((x-n)^59) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [map_pow,map_sub,sub_pow_char] at he
  rw [Int.cast_pow,map_sub,map_pow,map_pow,he]

def Digit (i : ℕ) (u : R) : Prop :=
  ∃ e : R, ¬ lam ∣ e ∧ u = 1 + lam^i*e

theorem mk_digit {i : ℕ} (hi : i+1 ≤ 29) (u : R) (c : ℤ) (hc : ¬ (59:ℤ) ∣ c)
    (d w : R) (h : u = 1 + lam^i*(c:R) + lam^(i+1)*w + 59*d) : Digit i u := by
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow lam hi) lam_ramified.dvd
  refine ⟨c+lam*(w+t*d),?_,?_⟩
  · intro hd
    apply hc
    apply (lam_dvd_iff c).mp
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right lam (w+t*d))
  · rw [h,ht,pow_succ]
    ring

theorem power {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    ∃ e : R, ¬ lam ∣ e ∧ ∃ t : R, u^a=1+lam^i*(a*e+lam*t) := by
  obtain ⟨e,he,rfl⟩ := h
  refine ⟨e,he,?_⟩
  obtain ⟨b,hb⟩ := dvd_pow_self lam hi.ne'
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+b*e*(a*e+lam*t),?_⟩
    rw [pow_succ,ht,Nat.cast_succ,hb]
    ring

theorem near {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    lam^i ∣ u^a - 1 := by
  obtain ⟨e,_,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem sep {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u)
    {a : ℕ} (ha : a<59) (hd : lam^(i+1) ∣ u^a - 1) : a=0 := by
  obtain ⟨e,he,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left,pow_succ] at hd
  have hm := (mul_dvd_mul_iff_left (pow_ne_zero _ lam_prime.ne_zero)).mp hd
  have hd' : lam ∣ (a:R)*e := by
    simpa only [add_sub_cancel_right] using dvd_sub hm (dvd_mul_right lam t)
  have hc := (lam_dvd_iff a).mp (by rw [Int.cast_natCast]; exact (lam_prime.dvd_or_dvd hd').resolve_right he)
  omega

theorem mul_near {d x y : R} (hx : d ∣ x-1) (hy : d ∣ y-1) : d ∣ x*y-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

theorem peel {i : ℕ} (hi : 0 < i) (hj : i+1 ≤ 29) {u : R} (hu : IsUnit u)
    (h : Digit i u) {x y : R} (hx : lam^(i+1) ∣ x-1) (hy : lam^(i+1) ∣ y-1)
    {a b : Fin 59} (hd : lam^29 ∣ u^a.val*x-u^b.val*y) :
    a=b ∧ lam^29 ∣ x-y := by
  have hd' : lam^(i+1) ∣ u^a.val-u^b.val := by
    rw [show u^a.val-u^b.val = u^a.val*x-u^b.val*y-u^a.val*(x-1)+u^b.val*(y-1) by ring]
    exact dvd_add (dvd_sub ((pow_dvd_pow lam hj).trans hd) (dvd_mul_of_dvd_right hx _))
      (dvd_mul_of_dvd_right hy _)
  have step {a b : Fin 59} (hab : b.val ≤ a.val) (hh : lam^(i+1) ∣ u^a.val-u^b.val) : a=b := by
    have he : u^a.val-u^b.val = (u^(a.val-b.val)-1)*u^b.val := by
      rw [sub_mul,←pow_add,Nat.sub_add_cancel hab,one_mul]
    rw [he] at hh
    have hd'' := (hu.pow b.val).dvd_mul_right.mp hh
    have := sep hi h (a:=a.val-b.val) (by omega) hd''
    omega
  have he : a=b := by
    rcases le_total b.val a.val with hh|hh
    · exact step hh hd'
    · exact (step hh (dvd_sub_comm.mp hd')).symm
  subst b
  rw [←mul_sub] at hd
  exact ⟨rfl,(hu.pow a.val).dvd_mul_left.mp hd⟩

theorem rigid {x y t : R} (hx : lam ∣ x-1) (hy : lam ∣ y-1)
    (he : x=y*t) (ht : ∃ n : ℤ, lam^29 ∣ t-n) : lam^29 ∣ x-y := by
  obtain ⟨n,hn⟩ := ht
  have hn' : lam ∣ ((n-1:ℤ):R) := by
    rw [Int.cast_sub,Int.cast_one]
    rw [show (n:R)-1=x-1-(y-1)*t-(t-n) by rw [he];ring]
    exact dvd_sub (dvd_sub hx (dvd_mul_of_dvd_left hy _))
      ((dvd_pow_self lam (by decide : 29≠0)).trans hn)
  have h29 : lam^29 ∣ (n:R)-1 := by
    obtain ⟨k,hk⟩ := (lam_dvd_iff _).mp hn'
    apply lam_ramified.dvd.trans
    exact ⟨k,by exact_mod_cast hk⟩
  rw [he,show y*t-y=y*((t-n)+((n:R)-1)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add hn h29) _

theorem tor (x : NumberField.Units.torsion K) : ∃ y : Rˣ, x.val = y^59 := by
  have h : ¬59 ∣ orderOf x.val := by
    intro hd
    obtain ⟨m,hm⟩ := hd
    have hn := orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)
    have hm0 : m ≠ 0 := by intro he; rw [he,mul_zero] at hm;omega
    have hp : IsPrimitiveRoot ((x.val:R)^m) 59 := by
      have hh := IsPrimitiveRoot.orderOf (x.val:R)
      rw [orderOf_units,hm] at hh
      exact hh.pow (by omega) (by ring)
    have hk := hp.map_of_injective (f:=algebraMap R K) (IsFractionRing.injective R K)
    have ht := hk.lcm_totient_le_finrank hk (Polynomial.cyclotomic.irreducible_rat (by decide))
    rw [degree] at ht
    exact absurd ht (by decide)
  obtain ⟨a,b,hab⟩ := p59.coprime_iff_not_dvd.mpr (show ¬(59:ℤ) ∣ ↑(orderOf x.val) by exact_mod_cast h)
  refine ⟨x.val^a,?_⟩
  have he : x.val^(a*59 + b*↑(orderOf x.val)) = x.val := by rw [hab,zpow_one]
  rw [mul_comm b,zpow_add,zpow_mul,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow,mul_one] at he
  rw [←zpow_natCast]
  norm_num at he ⊢
  exact he.symm

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 59

theorem card : Fintype.card Bucket ≤ 59^28 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces]
  apply Nat.pow_le_pow_right (by decide)
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  omega

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^59 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨y,hy⟩ := tor ζ
  refine ⟨fun i => ⟨(e i % 59).toNat,by omega⟩,
    y * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 59),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,represent,mul_pow,←hy,mul_left_comm _ ζ.val,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val * ·)
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_add]
  congr 1
  norm_num
  omega

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 59^28)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^59 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^59 := by
  classical
  choose t v hv using fun i => decomp (f i)
  have hi : Function.Injective t := by
    intro i j he
    apply hinj i j (v i/v j)
    rw [hv i,hv j,he,div_pow]
    simp [mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,le_antisymm (Fintype.card_le_of_injective t hi) (card.trans hc.ge)⟩).2
  obtain ⟨c,w,hw⟩ := decomp u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,v i/w,?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

def valAt {B : Type*} [CommRing B] (t : B) : List ℤ → B
  | [] => 0
  | a::s => a+t*valAt t s

def ad : List ℤ → List ℤ → List ℤ
  | [],t => t
  | a::s,[] => a::s
  | a::s,b::t => (a+b)::ad s t

def sc (a : ℤ) (s : List ℤ) := s.map (a*·)

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::s,t => ad (sc a t) (0::times s t)

theorem ad_val (s t : List ℤ) :
    valAt lam (ad s t) = valAt lam s + valAt lam t := by
  induction s generalizing t with
  | nil => simp [ad,valAt]
  | cons a s ih =>
    cases t with
    | nil => simp [ad,valAt]
    | cons b t => rw [ad,valAt,ih,valAt,valAt,Int.cast_add];ring

theorem sc_val (a : ℤ) (s : List ℤ) : valAt lam (sc a s) = a * valAt lam s := by
  induction s with
  | nil => simp [sc,valAt]
  | cons b t ih =>
    rw [show sc a (b::t)=(a*b)::sc a t from rfl,valAt,ih,valAt,Int.cast_mul]
    ring

theorem times_val (s t : List ℤ) :
    valAt lam (times s t) = valAt lam s * valAt lam t := by
  induction s with
  | nil => simp [times,valAt]
  | cons a s ih => rw [times,ad_val,sc_val,valAt,ih,valAt,Int.cast_zero];ring

def shift (n : ℕ) (s : List ℤ) := List.replicate n (0:ℤ) ++ s
theorem shift_val (n : ℕ) (s : List ℤ) :
    valAt lam (shift n s) = lam^n * valAt lam s := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift (n+1) s=0::shift n s by simp [shift,List.replicate_succ],
      valAt,ih,Int.cast_zero,pow_succ];ring

def coeffs : List ℤ := [-59, 8555, -371287, 7637904, -91018356, 703323660, -3787127400, 14932102320, -44686512090, 104268528210, -193641552390, 290845019400, -357739373862, 363854576834, -308290577416, 218786861392, -130526252535, 65592184047, -27773267119, 9894929176, -2956411766, 736647450, -151794020, 25556440, -3455335, 365859, -29205, 1652, -59, 1]

set_option maxHeartbeats 4000000 in
theorem coeffs_val : valAt lam coeffs = 0 := by
  norm_num [coeffs,valAt]
  linear_combination lam_eq

theorem certified (s t q : List ℤ) (he : times s t = ad [1] (times coeffs q)) :
    IsUnit (valAt lam s) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨valAt lam t,?_⟩
  rw [←times_val,he,ad_val,times_val,coeffs_val]
  simp [valAt]

theorem digit_cert (i : ℕ) (hi : i+1 ≤ 29) (s t q d : List ℤ) (a : ℤ) (r : List ℤ)
    (he : times s t = ad [1] (times coeffs q)) (ha : ¬ (59:ℤ) ∣ a)
    (hs : s = ad [1] (ad (sc 59 d) (shift i (a::r)))) :
    ∃ u : Rˣ, Digit i (u:R) := by
  refine ⟨(certified s t q he).unit, mk_digit hi _ a ha (valAt lam d) (valAt lam r) ?_⟩
  rw [IsUnit.unit_spec,hs,ad_val,ad_val,sc_val,shift_val,valAt,valAt,valAt]
  norm_num
  ring

theorem val_map (ρ : R →+* ZMod 709) (s : List ℤ) :
    ρ (valAt lam s) = valAt (ρ lam) s := by
  induction s with
  | nil => simp [valAt]
  | cons a s ih => rw [valAt,map_add,map_intCast,map_mul,ih,valAt]

def FinalUnit (P : Places) (x : R) : Prop :=
  lam^29 ∣ x-1 ∧ (P.r x)^12 = 664 ∧ (P.s x)^12 = 584

theorem last_cert (P : Places) (s t q d : List ℤ)
    (he : times s t = ad [1] (times coeffs q))
    (hs : s = ad [1] (sc 59 d))
    (hr : valAt (2-20-(20:ZMod 709)⁻¹) s ^ 12 = 664)
    (ht : valAt (2-20^2-((20:ZMod 709)^2)⁻¹) s ^ 12 = 584) :
    ∃ u : Rˣ, FinalUnit P (u:R) := by
  refine ⟨(certified s t q he).unit,?_⟩
  rw [IsUnit.unit_spec]
  refine ⟨?_,by rw [val_map,P.rL,hr],by rw [val_map,P.sL,ht]⟩
  apply lam_ramified.dvd.trans
  refine ⟨valAt lam d,?_⟩
  rw [hs,ad_val,sc_val]
  norm_num [valAt]

end F559Real.Digits
end
