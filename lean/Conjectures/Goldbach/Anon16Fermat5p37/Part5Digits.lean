import Conjectures.Goldbach.Anon16Fermat5p37.Part5Extract

/- The digit comparison is adapted from kkkkkkyle's Anon16Fermat5p13
BDigits, BBucket and BPrimary. The sixteenth depth is missing here.
A unit congruent to one at all eighteen depths is distinguished at 149. -/
noncomputable section
namespace F537Real.Digits
open NumberField NumberField.InfinitePlace Extract
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩
def Digit (i : ℕ) (u : R) : Prop :=
  ∃ e : R, ¬ lam ∣ e ∧ u = 1 + lam^i*e

theorem mk_digit {i : ℕ} (hi : i+1 ≤ 18) (u : R) (c : ℤ) (hc : ¬ (37:ℤ) ∣ c)
    (d w : R) (h : u = 1 + lam^i*(c:R) + lam^(i+1)*w + 37*d) : Digit i u := by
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
    {a : ℕ} (ha : a<37) (hd : lam^(i+1) ∣ u^a - 1) : a=0 := by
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

theorem peel {i : ℕ} (hi : 0 < i) (hj : i+1 ≤ 18) {u : R} (hu : IsUnit u)
    (h : Digit i u) {x y : R} (hx : lam^(i+1) ∣ x-1) (hy : lam^(i+1) ∣ y-1)
    {a b : Fin 37} (hd : lam^18 ∣ u^a.val*x-u^b.val*y) :
    a=b ∧ lam^18 ∣ x-y := by
  have hd' : lam^(i+1) ∣ u^a.val-u^b.val := by
    rw [show u^a.val-u^b.val = u^a.val*x-u^b.val*y-u^a.val*(x-1)+u^b.val*(y-1) by ring]
    exact dvd_add (dvd_sub ((pow_dvd_pow lam hj).trans hd) (dvd_mul_of_dvd_right hx _))
      (dvd_mul_of_dvd_right hy _)
  have step {a b : Fin 37} (hab : b.val ≤ a.val) (hh : lam^(i+1) ∣ u^a.val-u^b.val) : a=b := by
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
    (he : x=y*t) (ht : ∃ n : ℤ, lam^18 ∣ t-n) : lam^18 ∣ x-y := by
  obtain ⟨n,hn⟩ := ht
  have hn' : lam ∣ ((n-1:ℤ):R) := by
    rw [Int.cast_sub,Int.cast_one]
    rw [show (n:R)-1=x-1-(y-1)*t-(t-n) by rw [he];ring]
    exact dvd_sub (dvd_sub hx (dvd_mul_of_dvd_left hy _))
      ((dvd_pow_self lam (by decide : 18≠0)).trans hn)
  have h18 : lam^18 ∣ (n:R)-1 := by
    obtain ⟨k,hk⟩ := (lam_dvd_iff _).mp hn'
    apply lam_ramified.dvd.trans
    exact ⟨k,by exact_mod_cast hk⟩
  rw [he,show y*t-y=y*((t-n)+((n:R)-1)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add hn h18) _

theorem tor (x : NumberField.Units.torsion K) : ∃ y : Rˣ, x.val = y^37 := by
  have h : ¬37 ∣ orderOf x.val := by
    intro hd
    obtain ⟨m,hm⟩ := hd
    have hn := orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)
    have hm0 : m ≠ 0 := by intro he; rw [he,mul_zero] at hm;omega
    have hp : IsPrimitiveRoot ((x.val:R)^m) 37 := by
      have hh := IsPrimitiveRoot.orderOf (x.val:R)
      rw [orderOf_units,hm] at hh
      exact hh.pow (by omega) (by ring)
    have hk := hp.map_of_injective (f:=algebraMap R K) (IsFractionRing.injective R K)
    have ht := hk.lcm_totient_le_finrank hk (Polynomial.cyclotomic.irreducible_rat (by decide))
    rw [degree] at ht
    exact absurd ht (by decide)
  obtain ⟨a,b,hab⟩ := p37.coprime_iff_not_dvd.mpr (show ¬(37:ℤ) ∣ ↑(orderOf x.val) by exact_mod_cast h)
  refine ⟨x.val^a,?_⟩
  have he : x.val^(a*37 + b*↑(orderOf x.val)) = x.val := by rw [hab,zpow_one]
  rw [mul_comm b,zpow_add,zpow_mul,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow,mul_one] at he
  rw [←zpow_natCast]
  norm_num at he ⊢
  exact he.symm

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 37

theorem card : Fintype.card Bucket ≤ 37^17 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces]
  apply Nat.pow_le_pow_right (by decide)
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  omega

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^37 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨y,hy⟩ := tor ζ
  refine ⟨fun i => ⟨(e i % 37).toNat,by omega⟩,
    y * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 37),?_⟩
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

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 37^17)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^37 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^37 := by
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

end F537Real.Digits
