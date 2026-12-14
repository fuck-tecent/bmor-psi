import Conjectures.Erdos.Ms19PortraitGap.Transversality
import Conjectures.Erdos.Ms19PortraitGap.Tangents

/-!
The multiplier equation is transverse to a proper divisor cycle.
The factor lost on reduction to period d is at worst x_d - x_0.
No global irreducibility assumption is needed.
-/

namespace Portrait
open Finset
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
  {c z : R} {d n q : ℕ}

def payable (x : ℕ → R) (n : ℕ) (u : R) :=
  ∀ d : ℕ, d ∣ n → d < n → x d - x 0 ∣ u

def span₂ (A B u : R) := ∃ p q : R, u = p*A + q*B

omit [IsDomain R] in
lemma span_left {A : R} (e : IsUnit A) (B u : R) : span₂ A B u := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp e
  exact ⟨u*s,0,by linear_combination -u*hs⟩

omit [IsDomain R] in
lemma span_right {B : R} (e : IsUnit B) (A u : R) : span₂ A B u := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp e
  exact ⟨0,u*s,by linear_combination -u*hs⟩

omit [IsDomain R] in
lemma span_of_transverse {A B δ u v t : R} (hu : δ ∣ u)
    (ht : IsUnit t) (he : A*v+B = δ*t) : span₂ A B u := by
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp ht
  exact ⟨w*s*v,w*s,by linear_combination -w*s*he - δ*w*hs⟩

omit [IsDomain R] in
lemma inverses {x : ℕ → R} (h : ∀ i < n, IsUnit (x (i+d) + x i)) :
    ∃ w : ℕ → R, ∀ i < n, (x (i+d)+x i)*w i = 1 := by
  have hh (i : ℕ) : ∃ a : R, i < n → (x (i+d)+x i)*a = 1 := by
    by_cases hi : i < n
    · obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (h i hi)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose w hw using hh
  exact ⟨w,hw⟩

variable (f : R →+* K) (lift_unit : ∀ a, f a ≠ 0 → IsUnit a)
  (σ : K →+* ℂ)

include lift_unit σ in
lemma satellite_span (cyc : it c z (q*d) = z) (early : it c z d ≠ z)
    (hd : 0 < d) (hq : 0 < q)
    (hper : it (f c) (f z) d = f z)
    (hinj : Set.InjOn (it (f c) (f z)) (Set.Iio d))
    (hp : mult (it (f c) (f z)) d ^ q = 1) (hne : mult (it (f c) (f z)) d ≠ 1)
    (u : R) (hu : it c z d-z ∣ u) :
    span₂ (mult (it c z) (q*d)-1) (drive (it c z) (q*d)) u := by
  let x := it c z
  let y := it (f c) (f z)
  have hxy : f ∘ x = y := funext fun i => it_map f _ _ _
  have he : IsUnit (1-mult x d) := by
    apply lift_unit
    rw [map_sub,map_one,map_mult,hxy]
    exact sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp he
  let v := vel x (a*drive x d)
  have hv : v d = v 0 := by
    unfold v
    rw [vel_zero,vel]
    linear_combination -drive x d * ha
  have vstep (i : ℕ) : v (i+1) = 2*x i*v i+1 := vel_succ _ _ _
  have fvstep (i : ℕ) : (f ∘ v) (i+1) = 2*y i * (f ∘ v) i +1 := by
    rw [← hxy]
    simp [vstep,map_ofNat]
  obtain ⟨w,hw⟩ := inverses (x := x) (shift_unit cyc early)
  have fwi (i : ℕ) (hi : i < q*d) : (y (i+d)+y i)*(f ∘ w) i = 1 := by
    rw [← hxy]
    simpa using congrArg f (hw i hi)
  have fv0 : (f ∘ v) d = (f ∘ v) 0 := congrArg f hv
  have hpv : Function.Periodic (f ∘ v) d := by
    intro i
    induction i with
    | zero => simpa using fv0
    | succ i ih =>
      rw [show i+1+d=i+d+1 by omega,fvstep,fvstep,(show y (i+d) = y i from periodic hper i),ih]
  have hnz := satellite σ (x := y) hd hper (it_succ _ _) hinj hq hp hne (f ∘ v) fv0
    (fun i _ => fvstep i)
  have hv' : IsUnit (transverse d q x v w) := by
    apply lift_unit
    rw [map_transverse,hxy]
    exact residue_transverse (periodic hper) hpv fwi hq hp hne hnz
  exact span_of_transverse hu hv' (transverse_formula (c := c) (z := z)
    (x := x) (u := a*drive x d) rfl rfl hv hw)

include lift_unit σ in
lemma periodic_span (cyc : it c z n = z)
    (inj : Set.InjOn (it c z) (Set.Iio n)) (hn : 0 < n)
    (u : R) (hu : payable (it c z) n u) :
    span₂ (mult (it c z) n-1) (drive (it c z) n) u := by
  let y := it (f c) (f z)
  have hxy : f ∘ it c z = y := funext fun i => it_map f _ _ _
  by_cases hm : mult y n = 1
  case neg =>
    apply span_left
    apply lift_unit
    rw [map_sub,map_mult,hxy,map_one]
    exact sub_ne_zero.mpr hm
  let g := fun w : K => w^2 + f c
  have hp : Function.IsPeriodicPt g n (f z) := by
    change it (f c) (f z) n = f z
    rw [← it_map,cyc]
  let d := Function.minimalPeriod g (f z)
  have hd : 0 < d := hp.minimalPeriod_pos hn
  have hrel : d ∣ n := hp.minimalPeriod_dvd
  have hper : it (f c) (f z) d = f z := Function.isPeriodicPt_minimalPeriod _ _
  have hinj : Set.InjOn y (Set.Iio d) := Function.iterate_injOn_Iio_minimalPeriod
  obtain ⟨q,hq⟩ := hrel
  rw [Nat.mul_comm] at hq
  subst n
  have hq : 0 < q := Nat.pos_of_mul_pos_right hn
  rw [cycle_mult (periodic hper)] at hm
  by_cases he : mult y d = 1
  · apply span_right
    apply lift_unit
    rw [map_drive,hxy,drive_repeat (periodic hper) he]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
      (parabolic σ hd hper (it_succ _ _) hinj he)
  have hne : d < q*d := by
    have h1 : q ≠ 1 := fun e => he (by simpa [e] using hm)
    simpa using (Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) hd)
  have early : it c z d ≠ z := fun e =>
    hd.ne' (inj (Set.mem_Iio.mpr hne) (Set.mem_Iio.mpr hn) e)
  exact satellite_span f lift_unit σ cyc early hd hq hper hinj hm he u
    (hu d (dvd_mul_left d q) hne)

end Portrait
