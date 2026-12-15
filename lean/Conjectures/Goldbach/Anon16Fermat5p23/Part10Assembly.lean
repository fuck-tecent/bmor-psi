import Conjectures.Goldbach.Anon16Fermat5p11.Part022
import Conjectures.Goldbach.Anon16Fermat5p23.Part9Units
import Conjectures.Goldbach.Anon16Fermat5p23.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p23.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p23.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p23.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p23.Part5RamifiedCharts

/- Arithmetic reduction adapted from Anon16Fermat5p11.Part022.
   We retain the quartic, the factorization, and the coprime rebalancing at five. -/

namespace F523Arithmetic

open F511Arithmetic

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^23) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz23 : (p : ℤ) ∣ z^23 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz23
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem five_dvd_sum (he : x^5+y^5 = z^23) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
  have hp : (5 : ℤ) ∣ (x+y)*H x y := by
    rw [factor, he]
    exact dvd_pow hz (by decide)
  rcases prime_five.dvd_or_dvd hp with hs|hh
  · exact hs
  · apply prime_five.dvd_of_dvd_pow (n := 4)
    have h : (x+y)^4 = H x y + 5*(x^3*y + x^2*y^2 + x*y^3) := by
      unfold H
      ring
    rw [h]
    exact dvd_add hh (dvd_mul_right _ _)

private theorem coprime_of_common_five {u v : ℤ} (h : ¬ (5 : ℤ) ∣ u ∨ ¬ (5 : ℤ) ∣ v)
    (hd : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ 5) : IsCoprime u v := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hu := Int.gcd_dvd_left u v
  have hv := Int.gcd_dvd_right u v
  have hd5 : u.gcd v ∣ 5 := Int.natCast_dvd_ofNat.mp (hd _ hu hv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5 with he|he
  · exact he
  · rw [he] at hu hv
    exact False.elim (h.elim (fun h' => h' hu) (fun h' => h' hv))

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^23)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 23)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem power_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^23) : ∃ a : ℤ, u = a^23 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^23 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^23) (b^23)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 23 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 23 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^23) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^23 ∧ H x y = b^23) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^23 ∧ H x y = 5*b^23) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^23 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := power_of_product hc hp
    obtain ⟨b, hb⟩ := power_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := power_of_product hc hf
    obtain ⟨b, hb⟩ := power_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, coprime_roots hc, ha, hb⟩

end F523Arithmetic

namespace Fermat523

open Fermat511

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 23) (hh : H5 x y = b ^ 23) :
    5 * ((x ^ 2 + y ^ 2) / a ^ 46) ^ 2 = 4 * (b / a ^ 4) ^ 23 + 1 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination h

theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x + y) = a ^ 23) (hh : H5 x y = 5 * b ^ 23) :
    ((5 : ℚ) ^ 23 * (x ^ 2 + y ^ 2) / a ^ 46) ^ 2 =
      4 * (25 * b / a ^ 4) ^ 23 + (5 : ℚ) ^ 41 := by
  have hs' : x + y = a ^ 23 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ) ^ 45 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 23) (hh : H5 x y = b ^ 23) :
    b / a ^ 4 ≠ 1 := by
  intro hb
  have hb' : b = a ^ 4 := by
    simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hb
  have hi := h5_id x y
  rw [hh, hb', hs] at hi
  have he : (x ^ 2 + y ^ 2) ^ 2 = ((x + y) ^ 2) ^ 2 := by
    rw [hs]
    linear_combination hi / 5
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have heq : x ^ 2 + y ^ 2 = (x + y) ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x + y)])
  exact hxy (by nlinarith [heq])

abbrev C23Affine : Prop :=
  ∀ u v : ℚ, 5 * v ^ 2 = 4 * u ^ 23 + 1 → u = 1

abbrev D23AffineEmpty : Prop :=
  ∀ u v : ℚ, v ^ 2 ≠ 4 * u ^ 23 + 5 ^ 41

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^23) : x+y ≠ 0 := by
  have h : (x+y) * F511Arithmetic.H x y ≠ 0 := by
    rw [F511Arithmetic.factor, he]
    exact pow_ne_zero 23 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^23

theorem from_D23 (hD : D23AffineEmpty) : NoRamified := by
  intro x y z hg hn h5 he
  rcases F523Arithmetic.split hg he with hu | ⟨_, a, b, _, ha, hb⟩
  · exact hu.1 h5
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
    exact sum_ne_zero hn he ha
  have hbQ : H5 (x:ℚ) (y:ℚ) = 5 * (b:ℚ)^23 := by
    rw [H5_cast]
    exact_mod_cast hb
  exact hD _ _ (ramified_map (a := (a:ℚ)) (by exact_mod_cast ha0) (by exact_mod_cast ha) hbQ)

theorem from_C23_and_branch (hC : C23Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23) := by
  intro x y z hg hn he
  rcases F523Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^23 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^23 := by exact_mod_cast ha
    exact unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

theorem from_curve_classification (hC : C23Affine) (hD : D23AffineEmpty) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23) :=
  from_C23_and_branch hC (from_D23 hD)

end Fermat523

/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 079, 084 and 089. -/
namespace Fermat523.UnitCert
open NumberField NumberField.InfinitePlace Fermat523.Cert
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 23)
    {x : K} (hx : x^23=2) : NumberField.Units.rank K = 11 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (23:ℕ))).injective
      change f.2.embedding x ^ 23 = g.2.embedding x ^ 23
      rw [← map_pow,← map_pow,hx,map_ofNat,map_ofNat]
    have hc : f.val.toRatAlgHom = g.val.toRatAlgHom := by
      apply pb.algHom_ext
      change f.val pb.gen = g.val pb.gen
      rw [hgen,←f.2.coe_embedding_apply,←g.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

variable (K) in
abbrev Bucket := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool)

noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem bucket_card (hd : Module.finrank ℚ K = 23)
    (hr : NumberField.Units.rank K = 11) : Fintype.card (Bucket K) = 4096 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

noncomputable def bucketRep (c : Bucket K) : (𝓞 K)ˣ :=
  c.1.val * ∏ i, if c.2 i then NumberField.Units.fundSystem K i else 1

theorem zpow_parity {G : Type*} [CommGroup G] (a : G) (n : ℤ) :
    a^n = (if decide (n % 2 = 1) then a else 1) * (a^(n / 2))^2 := by
  have h : a^n = a^(n % 2) * (a^(n / 2))^2 := by
    rw [←zpow_natCast,←zpow_mul,←zpow_add]
    congr 1
    norm_num
    omega
  rw [h]
  split
  · rename_i hh
    rw [of_decide_eq_true hh,zpow_one]
  · rename_i hh
    have hh' : n % 2 ≠ 1 := by simpa using hh
    rw [show n % 2 = 0 by omega,zpow_zero]

theorem bucket_exists (u : (𝓞 K)ˣ) : ∃ c : Bucket K, ∃ v : (𝓞 K)ˣ, u = bucketRep c * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨(ζ,fun i => decide (e i % 2 = 1)),∏ i, NumberField.Units.fundSystem K i ^ (e i / 2),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,bucketRep,mul_assoc,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact congrArg (ζ.val * ·) (Finset.prod_congr rfl (fun i _ => zpow_parity _ _))

theorem cover (hd : Module.finrank ℚ K = 23) (hr : NumberField.Units.rank K = 11)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 4096) (f : I → (𝓞 K)ˣ)
    (hinj : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2)
    (u : (𝓞 K)ˣ) : ∃ i, ∃ v : (𝓞 K)ˣ, u = f i * v^2 := by
  classical
  choose t v hv using fun i => bucket_exists (f i)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hh
    apply hinj i j hh (bucketRep (t j)*v i*v j)
    rw [hv i,hv j,he]
    simp only [sq]
    ac_rfl
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,hc.trans (bucket_card hd hr).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat523.UnitCert
namespace Fermat523.UnitCert
open Fermat523.C23 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 23) (he : b^23=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (23:ℕ))).injective
    change (Algebra.norm ℤ b)^23 = (2:ℤ)^23
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 23) (he : b^23=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, (r ≤ 11 ∨ r = 13) ∧ Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^23=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    apply g.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd (unit_rank hd hx) hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,hn,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat523.UnitCert
namespace Fermat523.C23
open NumberField Fermat523.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}


theorem global_bad (hd : Module.finrank ℚ K = 23) (hb : b^23=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=5*(1+b^2)) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 11 ∨ r=13 ∨ r=17) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  have h5 : ¬ b ∣ (5:𝓞 K) := by
    intro hdv
    have ht : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 23 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hdv (dvd_mul_of_dvd_left ht _)
  have hδ : ¬ b ∣ 5*(1+b^2) := by
    rw [sq]
    exact fun h => (hp.dvd_or_dvd h).elim h5 (tail_not_dvd hp b)
  obtain ⟨u,x,c,hc,hz⟩ := hc
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hr,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|rfl
    · exfalso;apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    exact ⟨_,17,delta_gap hp hb,hδ,by omega,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|rfl
    · exact ⟨u.val,r,hg,hu,by omega,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    exact ⟨u.val*(5*(1+b^2)),r,hg.mul_of_lt (delta_gap hp hb) hp hδ (by omega),
      fun h => (hp.dvd_or_dvd h).elim hu hδ,by omega,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]⟩

end Fermat523.C23

/- The local tests separate all 4096 classes of global units.
   The finite family argument adapts bangbangcow's Anon16Fermat5p11 Part025. -/
noncomputable section
namespace Fermat523.D23
open NumberField IsDedekindDomain NumberField.InfinitePlace
open Fermat523.UnitCert (Code cover)

theorem rank_eq : NumberField.Units.rank K = 11 := by
  classical
  let pb := AdjoinRoot.powerBasis monic_f.ne_zero
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro g h
    apply Subtype.ext
    have he : g.2.embedding θ = h.2.embedding θ := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (23:ℕ))).injective
      change g.2.embedding θ ^ 23 = h.2.embedding θ ^ 23
      rw [← map_pow,← map_pow,theta_eq]
      simp only [map_neg,map_div₀,map_pow,map_ofNat]
    have hc : g.val.toRatAlgHom = h.val.toRatAlgHom := by
      apply pb.algHom_ext
      change g.val pb.gen = h.val pb.gen
      have hgen : pb.gen = θ := AdjoinRoot.powerBasis_gen monic_f.ne_zero
      rw [hgen,←g.2.coe_embedding_apply,←h.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [field_degree] at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

section
variable {D : Type} [CommRing D] {φ : 𝓞 K →+* D}
variable {I : Type*} [Fintype I] {r : ℕ}

def Family (φ : 𝓞 K →+* D) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → (𝓞 K)ˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 11 ∨ n = 13) ∧
      Gap (φ lambda) n (φ (f i).val * φ (f j).val)

theorem family_empty (φ : 𝓞 K →+* D) : Family φ 14 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (hr : r ≤ 11 ∨ r = 13) (hlt : r < s) (h : BasisGap r)
    (hf : Family φ s m I) : Family φ r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  have hg := hu φ hp h5
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := hf
  have hnd (a : (𝓞 K)ˣ) : ¬φ lambda ∣ φ a.val :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (a.isUnit.map φ))
  have hh (i j : I) : Gap (φ lambda) r (φ u.val*(φ (g i).val*φ (g j).val)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hnd (g j))
    obtain ⟨n,hn,_,hij⟩ := hs i j he
    have hab := hnd (g i*g j)
    rw [Units.val_mul,map_mul] at hab
    exact Fermat523.C23.Gap.mul_of_lt (r:=r) (s:=n) hg hij hp hab (by omega)
  refine ⟨?_,fun p => if p.1 then u * g p.2 else g p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (g i).val*φ (u*(g j)).val)
    rw [Units.val_mul,map_mul,mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (u*(g i)).val*φ (g j).val)
    rw [Units.val_mul,map_mul,mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap _ n (φ (u*g i).val*φ (u*g j).val)
    simp only [Units.val_mul,map_mul]
    rw [show φ u.val * φ (g i).val * (φ u.val * φ (g j).val) =
      φ (g i).val * φ (g j).val * (φ u.val)^2 by ring]
    exact hij.mul_square hp (hnd u)

theorem family_full (hp : Prime (φ lambda)) (h5 : IsUnit (5:D)) : Family φ 0 12 Code := by
  apply family_add (r:=0) (s:=1) hp h5 (by decide) (by decide) row0
  apply family_add (r:=1) (s:=2) hp h5 (by decide) (by decide) row1
  apply family_add (r:=2) (s:=3) hp h5 (by decide) (by decide) row2
  apply family_add (r:=3) (s:=4) hp h5 (by decide) (by decide) row3
  apply family_add (r:=4) (s:=5) hp h5 (by decide) (by decide) row4
  apply family_add (r:=5) (s:=6) hp h5 (by decide) (by decide) row5
  apply family_add (r:=6) (s:=7) hp h5 (by decide) (by decide) row6
  apply family_add (r:=7) (s:=8) hp h5 (by decide) (by decide) row7
  apply family_add (r:=8) (s:=10) hp h5 (by decide) (by decide) row8
  apply family_add (r:=10) (s:=11) hp h5 (by decide) (by decide) row10
  apply family_add (r:=11) (s:=13) hp h5 (by decide) (by decide) row11
  apply family_add (r:=13) (s:=14) hp h5 (by decide) (by decide) row13
  exact family_empty φ
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem global_bad (hodd : NoTwo) {z : K} (hz : z ≠ 0) (hn : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z))
    (_hnm : IsSquare (Algebra.norm ℚ z)) (v : HeightOneSpectrum (𝓞 K))
    (hv2 : (2:𝓞 K) ∈ v.asIdeal) :
    let D := Localization.AtPrime v.asIdeal
    ∃ (c : 𝓞 K) (r : ℕ), Gap (algebraMap (𝓞 K) D lambda) r (algebraMap (𝓞 K) D c) ∧
      c ∉ v.asIdeal ∧ (r ≤ 11 ∨ r=13) ∧ ∃ x : K, z = (c:K)*x^2 := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have hp : Prime (φ lambda) := local_prime v hv2
  have h5 : IsUnit (5:D) := five_unit v hv2
  have he : (φ lambda)^23 ∣ 2 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
    obtain ⟨d,hd⟩ := (h5.pow 14).exists_right_inv
    exact ⟨d,by rw [mul_assoc,hd,mul_one]⟩
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := family_full hp h5
  have hi : ∀ i j, i ≠ j → ∀ w : (𝓞 K)ˣ, g i * g j ≠ w^2 := by
    intro i j hij w hw
    obtain ⟨n,_,hn',hg⟩ := hs i j hij
    apply hg.no_square hp he (by omega) (φ w.val)
    rw [←map_mul,←Units.val_mul,hw,Units.val_pow_eq_pow_val,map_pow]
  obtain ⟨u,x,hu⟩ := unit_square hodd hz hv
  obtain ⟨i,w,hw⟩ := cover field_degree rank_eq hc g hi u
  have heq : z = ((g i).val:K)*((w.val:K)*x)^2 := by
    rw [hu,hw,Units.val_mul,Units.val_pow_eq_pow_val]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    ring
  have hne : i ≠ i0 := by
    rintro rfl
    apply hn
    rw [heq,h0,Units.val_one,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨n,_,hr,hg⟩ := hs i i0 hne
  rw [h0,Units.val_one,map_one,mul_one] at hg
  exact ⟨(g i).val,n,hg,fun h => v.isPrime.ne_top
    (v.asIdeal.eq_top_of_isUnit_mem h (g i).isUnit),hr,_,heq⟩

end Fermat523.D23
end

/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 055, 117 and 118. -/
namespace Fermat523.Cert
theorem twist_roundtrip {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^23 = -(5^23/4)) : -5 / (-2 * x^11 / 5^11)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 23 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx
end Fermat523.Cert
namespace F523Half.COverlap
open Polynomial CLocalTwo Fermat523.C23 Fermat523.Cert Fermat523.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c23f) := ⟨F523C23.irreducible_twisted⟩

abbrev T := AdjoinRoot c23f
abbrev θ : T := AdjoinRoot.root c23f
def signed (p : B[X]) := AdjoinRoot.mk c23f ((-1)^(upP p).natDegree*upP p)

theorem cm : c23f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 23 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^23=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^23 = -(5^23/4) := F523Good.twist_equality (F:=c23f) rfl
  have hβ := F523Good.twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^23=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^23=2 := hβ
    rw [h,zero_pow (by decide : 23 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c23f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F523Good.c23_parity_except_five (F:=c23f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F511Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F523Half.COverlap
namespace F523Half.COverlap
open Polynomial CLocalTwo Fermat523.C23 Fermat523.Cert Fermat523.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c23f) := ⟨F523C23.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1

theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square F523C23.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad cd hb hns (factor_class hodd cd hb hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c23 (hodd : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^23+1) : x=1 :=
  c23_of_frontier (all_frontier hodd) hy

end
end F523Half.COverlap

/- The integral disc has gap index 12 or 17, whereas the pole produces
   a signal of index 11. The only possible nonzero unit signal has
   index 13 - 11 = 2. Adapted from Anon16Fermat5p11 Parts 117 and 118. -/
noncomputable section
namespace F523D
open Polynomial F523Half F523Half.DOverlap F523Half.DLocalTwo
open F523Half.LocalTwo (B up upP upInj down)
open NumberField IsDedekindDomain Fermat523.D23

def signed (p : B[X]) := AdjoinRoot.mk f ((-1)^(upP p).natDegree*upP p)

theorem signed_eval (p : B[X]) :
    signed p=(-1:K)^p.natDegree*p.eval₂ ((algebraMap ℚ K).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:K)^(p.map up).natDegree*eval₂ (algebraMap ℚ K) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  change u ∣ d23f-v^2 at hdiv
  change (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K
    (AdjoinRoot.mk d23f ((-1)^(upP p).natDegree*upP p)))) ∧
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk d23f ((-1)^(upP p).natDegree*upP p)))
  rw [signed_pin ha hu hp]
  constructor
  · intro w
    rw [map_mul,map_pow]
    exact (parity hu hdiv w).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (norm_square hu hdiv).mul (IsSquare.sq _)

theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  have hθ : (algebraMap D K (φ lambda))^2*θ= -125 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
    exact lambda_theta
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad hodd hz hns hv hnm w hw
  apply hpin.frontier hp hd hl hθ hunit
  refine ⟨φ c,r,hg,hn _ hbc,hr.imp_right Or.inl,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
  exact hx

theorem no_integral (hodd : NoTwo) (u : B) (hu : down u ≠ 0) {y : ℚ} (hy : y^2 = 4*up u^23 + 5^41) : False := by
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  let b := φ lambda
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  let j := algebraMap D K
  let z := algebraMap ℚ K (up u) - θ
  let a := 125 + b^2*ι u
  obtain ⟨ha,hg⟩ := integral_gap hd u hu
  change ¬ b ∣ a at ha
  change Gap b 12 a ∨ Gap b 17 a at hg
  have hdiv : X-C (up u) ∣ f-C (y/2)^2 := by
    rw [dvd_iff_isRoot]
    change eval (up u) (X^23-C (-(5^41/4))-C (y/2)^2)=0
    rw [eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
    linear_combination -hy/4
  have hv := parity (monic_X_sub_C _) hdiv
  have hnm := norm_square (monic_X_sub_C _) hdiv
  have hz : AdjoinRoot.mk f ((-1)^(X-C (up u)).natDegree*(X-C (up u))) = z := by
    rw [natDegree_X_sub_C,pow_one,neg_one_mul,map_neg,map_sub,AdjoinRoot.mk_X,
      AdjoinRoot.mk_C,neg_sub]
    rfl
  rw [hz] at hv hnm
  have ht' : j b = (lambda:K) :=
    (IsScalarTower.algebraMap_apply (𝓞 K) D K lambda).symm
  have hv' : j (ι u) = algebraMap ℚ K (up u) := DFunLike.congr_fun he u
  have hA : j a = z*(lambda:K)^2 := by
    unfold a z
    rw [map_add,map_ofNat,map_mul,map_pow,ht',hv']
    linear_combination lambda_theta
  have h0 : z ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at hA
    exact ha (by rw [hl (hA.trans (map_zero j).symm)];exact dvd_zero _)
  have hns : ¬ IsSquare z := by
    rintro ⟨x,hx⟩
    have heq : ∃ t : K, algebraMap D K a = algebraMap D K 1*t^2 := by
      refine ⟨x*(lambda:K),?_⟩
      change j a = _
      rw [hA,hx,map_one,mul_pow,one_mul,sq x]
    obtain ⟨t,ht,_⟩ := class_to_local hl ha isUnit_one heq
    rw [one_mul] at ht
    rcases hg with hg|hg <;> exact hg.no_square hd.prime hd.two (by decide) t ht
  obtain ⟨c,r,hgc,hbc,hr,x,hx⟩ := global_bad hodd h0 hns hv hnm w hw
  have heq : ∃ t : K, algebraMap D K a = algebraMap D K (φ c)*t^2 := by
    refine ⟨x*(lambda:K),?_⟩
    change j a = _
    rw [hA,hx,mul_pow,mul_assoc]
    exact congrArg (· * (x^2*(lambda:K)^2)) (IsScalarTower.algebraMap_apply (𝓞 K) D K c)
  obtain ⟨t,ht,hbt⟩ := class_to_local hl ha (hunit _ (hn _ hbc)) heq
  have hg' : Gap b r a := by rw [ht]; exact hgc.mul_square hd.prime hbt
  rcases hg with hg|hg <;>
    have := hg.unique hg' hd.prime hd.two (by decide) (by omega) <;> omega

theorem noD23 (hodd : NoTwo) : Fermat523.D23AffineEmpty := by
  intro x y hy
  have hh : ((y-95367431640625)/2)^2 + 95367431640625*((y-95367431640625)/2) =
      x^23+5^40 := by linear_combination hy/4
  by_cases hx : ∃ u : B, up u=x
  · obtain ⟨u,rfl⟩ := hx
    obtain ⟨l,_,hl⟩ := integral_y hh
    have hm := congrArg down hl
    simp only [map_add,map_mul,map_pow,map_ofNat] at hm
    have h : ∀ i j : ZMod 2, i^2+95367431640625*i=j^23+5^40 → j ≠ 0 := by decide
    exact no_integral hodd u (h _ _ hm) hy
  · obtain ⟨L,hL,hh',hf⟩ := exact_escape hh hx
    exact hf (all_frontier hodd L hL hh')

theorem noRamified (hodd : NoTwo) : Fermat523.NoRamified :=
  Fermat523.from_D23 (noD23 hodd)

end F523D
end

/-- The only global inputs are triviality of the two indicated 2-torsion subgroups. -/
theorem Fermat523.of_no_two
    (hC : F523Half.COverlap.NoTwo) (hD : Fermat523.D23.NoTwo) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23 :=
  Fermat523.from_C23_and_branch
    (fun _ _ h => F523Half.COverlap.c23 hC h) (F523D.noRamified hD)

section
open Fermat523.D23.Certificate F523Half.COverlap Fermat523.C23
local instance : Fact (Irreducible c23f) := ⟨F523C23.irreducible_twisted⟩
theorem Fermat523.of_remaining
    (hC : Remaining T 0 165183084498)
    (hD : Remaining Fermat523.D23.K 14 8065580297779646753) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^23 := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact Fermat523.of_no_two (Fermat523.Cert.no_two_of_remaining cd hb hC)
    (Fermat523.D23.no_two_of_remaining hD)
end
