import Mathlib

-- Divisibility in prime power rings and the two classes of points on a line.
open Finset
namespace MC
noncomputable section
variable {q : ℕ} [NeZero q]
def gg (a : ZMod q) := Nat.gcd a.val q
def Chain (n : ℕ) := ∀ a b : ZMod n, a ∣ b ∨ b ∣ a
lemma ggpos (a : ZMod q) : 0 < gg a := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
lemma castgg (m : ℕ) : gg (m : ZMod q) = m.gcd q := by
  rw [gg, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
lemma ggdvd (x : ZMod q) : (gg x : ZMod q) ∣ x := by
  simpa only [Nat.coe_castRingHom, ZMod.natCast_zmod_val] using (map_dvd (Nat.castRingHom (ZMod q))
    (Nat.gcd_dvd_left x.val q) : (gg x : ZMod q) ∣ (x.val : ZMod q))
lemma dvdgg (x : ZMod q) : x ∣ (gg x : ZMod q) := by
  have h := congrArg (fun t : ℤ => (t : ZMod q)) (Nat.gcd_eq_gcd_ab x.val q)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero] at h
  exact ⟨_, h⟩
lemma ggmono {x y : ZMod q} (h : x ∣ y) : gg x ∣ gg y := by
  obtain ⟨z,rfl⟩ := h
  unfold gg
  rw [ZMod.val_mul]
  exact Nat.dvd_gcd ((Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)) (Nat.gcd_dvd_right ..)
lemma ggle {x y : ZMod q} (h : x ∣ y) : gg x ≤ gg y :=
  Nat.le_of_dvd (ggpos y) (ggmono h)
lemma ggmul (x y : ZMod q) : gg (x*y) ≤ gg x * gg y := by
  unfold gg
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm q]
  exact Nat.le_of_dvd (Nat.mul_pos (ggpos x) (ggpos y)) (Nat.gcd_mul_left_dvd_mul_gcd ..)
lemma ggtwo (x : ZMod q) : gg (2*x) ≤ 2 * gg x := by
  refine (ggmul ..).trans (Nat.mul_le_mul_right _ ?_)
  rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), castgg]
  exact Nat.gcd_le_left _ (by decide)
lemma ggunit (x : ZMod q) : gg x = 1 ↔ IsUnit x := by
  simpa only [gg, Nat.Coprime, ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val q).symm
lemma chainPP {p e : ℕ} [NeZero (p^e)] (hp : p.Prime) : Chain (p^e) := by
  intro x y
  have aux (x y : ZMod (p^e)) (h : gg x ∣ gg y) : x ∣ y :=
    (dvdgg x).trans ((map_dvd (Nat.castRingHom (ZMod (p^e))) h).trans (ggdvd y))
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show gg x ∣ p^e from Nat.gcd_dvd_right ..)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (show gg y ∣ p^e from Nat.gcd_dvd_right ..)
  rcases le_total i j with h|h
  · exact .inl (aux x y (hi.symm ▸ hj.symm ▸ pow_dvd_pow p h))
  · exact .inr (aux y x (hj.symm ▸ hi.symm ▸ pow_dvd_pow p h))
lemma many {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (T : Finset β)
    (hf : ∀ x ∈ S, f x ∈ T) (n : ℕ)
    (h : ∀ b ∈ T, (S.filter fun x => f x = b).card ≤ n) :
    S.card ≤ n*T.card := card_le_mul_card_image_of_maps_to hf n h
lemma mults {d : ℕ} (hd : d ∣ q) :
    (univ.filter fun x : ZMod q => d ∣ x.val).card ≤ q/d := by
  refine card_le_card_of_injOn (t := range (q/d)) (fun x : ZMod q => x.val/d) ?_ ?_ |>.trans_eq (card_range _)
  · exact fun x _ => mem_range.mpr ((Nat.div_lt_div_right
      (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne' hd).mpr x.val_lt)
  · intro x hx y hy h
    apply ZMod.val_injective
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
lemma ker (a : ZMod q) :
    (univ.filter fun x : ZMod q => a*x = 0).card ≤ gg a := by
  let d := gg a
  have hd : d ∣ q := Nat.gcd_dvd_right ..
  have hd' : q/d ∣ q := Nat.div_dvd_of_dvd hd
  refine (card_le_card (t := univ.filter fun x : ZMod q => q/d ∣ x.val) ?_).trans
    ((mults hd').trans_eq (Nat.div_div_self hd (NeZero.ne q)))
  intro x hx
  have he : (d : ZMod q)*x = 0 := by
    obtain ⟨t,ht⟩ := dvdgg a
    change (gg a : ZMod q)*x = 0
    rw [ht, mul_right_comm, (mem_filter.mp hx).2, zero_mul]
  have hh : q ∣ d*x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, he]
  exact mem_filter.mpr ⟨mem_univ _, Nat.dvd_of_mul_dvd_mul_left (ggpos a)
    (show d*(q/d) ∣ d*x.val by rwa [Nat.mul_div_cancel' hd])⟩
abbrev Pt (n : ℕ) := ZMod n × ZMod n
def kill (a : ZMod q) (x y : Pt q) := a*(x.1-y.1) = 0 ∧ a*(x.2-y.2) = 0
lemma killD {a b : ZMod q} {x y : Pt q} (h : a ∣ b) (k : kill a x y) : kill b x y := by
  obtain ⟨u,rfl⟩ := h
  unfold kill
  rw [mul_right_comm, k.1, zero_mul, mul_right_comm a, k.2, zero_mul]
  exact ⟨rfl,rfl⟩
lemma cluster (hc : Chain q) (S : Finset (Pt q)) (J : Pt q → ZMod q)
    (h : ∀ x ∈ S, ∀ y ∈ S, kill (J x+J y) x y) (x : Pt q) (hx : x ∈ S)
    (N : ℕ) (bound : ∀ T : Finset (Pt q), T ⊆ S →
      (∀ y ∈ T, ∀ z ∈ T, kill (2*J x) y z) → T.card ≤ N) : S.card ≤ 2*N := by
  classical
  let P := fun y => kill (2*J x) x y
  rw [← card_filter_add_card_filter_not (s := S) P, two_mul]
  apply Nat.add_le_add
  · apply bound _ (filter_subset ..)
    intro y hy z hz
    have hy' : kill (2*J x) x y := (mem_filter.mp hy).2
    have hz' : kill (2*J x) x z := (mem_filter.mp hz).2
    constructor
    · linear_combination hz'.1 - hy'.1
    · linear_combination hz'.2 - hy'.2
  · apply bound _ (filter_subset ..)
    intro y hy z hz
    obtain ⟨hy,ny⟩ := mem_filter.mp hy
    obtain ⟨hz,nz⟩ := mem_filter.mp hz
    apply killD _ (h y hy z hz)
    by_contra hn
    have fy : ¬ J x + J y ∣ 2*J x := fun d => ny (killD d (h x hx y hy))
    have fz : ¬ J x + J z ∣ 2*J x := fun d => nz (killD d (h x hx z hz))
    have aux (a b c : ZMod q) (ha : ¬ a ∣ 2*J x) (hb : ¬ b ∣ 2*J x)
        (hc' : ¬ c ∣ 2*J x) (eq : a+b-c = 2*J x) : False := by
      have t : ¬ a+b ∣ 2*J x := by
        intro hd
        rcases hc a b with u|u
        · exact ha ((dvd_add (dvd_refl _) u).trans hd)
        · exact hb ((dvd_add u (dvd_refl _)).trans hd)
      rcases hc (a+b) c with u|u
      · exact t (eq ▸ (dvd_sub (dvd_refl _) u))
      · exact hc' (eq ▸ (dvd_sub u (dvd_refl _)))
    exact aux _ _ _ fy fz hn (by ring)
def Q (a c d : ZMod q) (x : Pt q) := a*x.1^2 + 2*c*x.1*x.2 + d*x.2^2
def lin (u v : ZMod q) (x : Pt q) := u*x.1 + v*x.2
def jac (a c d u v : ZMod q) := lin (a*v-c*u) (c*v-d*u)
lemma secant {a c d u v : ZMod q} {x y : Pt q}
    (h : Q a c d x = Q a c d y) (l : lin u v x = lin u v y) :
    kill (jac a c d u v x + jac a c d u v y) x y := by
  unfold Q at h
  unfold lin at l
  unfold kill jac lin
  constructor
  · linear_combination v*h - (c*(x.1+y.1)+d*(x.2+y.2))*l
  · linear_combination -u*h + (a*(x.1+y.1)+c*(x.2+y.2))*l
lemma kbound (T : Finset (Pt q)) (t : ZMod q)
    (_ht : ∀ y ∈ T, ∀ z ∈ T, kill t y z) (f : Pt q → ZMod q)
    (hf : Set.InjOn f T) (hf' : ∀ y ∈ T, ∀ z ∈ T, t*(f y-f z) = 0) :
    T.card ≤ gg t := by
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  refine (card_le_card_of_injOn (fun y => f y-f x) ?_ ?_).trans (ker t)
  · exact fun y hy => mem_filter.mpr ⟨mem_univ _,hf' y hy x hx⟩
  · exact fun y hy z hz he => hf hy hz (sub_left_inj.mp he)
lemma lineBound (hc : Chain q) (S : Finset (Pt q)) (a c d u v : ZMod q)
    (hq : ∀ x ∈ S, ∀ y ∈ S, Q a c d x = Q a c d y)
    (hl : ∀ x ∈ S, ∀ y ∈ S, lin u v x = lin u v y)
    (hu : IsUnit u ∨ IsUnit v) (x : Pt q) (hx : x ∈ S) :
    S.card ≤ 4 * gg (jac a c d u v x) := by
  refine (cluster hc S (jac a c d u v) (fun y hy z hz =>
    secant (hq y hy z hz) (hl y hy z hz)) x hx (gg (2*jac a c d u v x)) ?_).trans
    (by have := ggtwo (jac a c d u v x); omega)
  intro T hs ht
  rcases hu with hu|hu
  · refine kbound T _ ht Prod.snd ?_ (fun y hy z hz => (ht y hy z hz).2)
    intro y hy z hz h
    have l := hl y (hs hy) z (hs hz)
    unfold lin at l
    rw [h] at l
    exact Prod.ext (hu.mul_left_cancel (add_right_cancel l)) h
  · refine kbound T _ ht Prod.fst ?_ (fun y hy z hz => (ht y hy z hz).1)
    intro y hy z hz h
    have l := hl y (hs hy) z (hs hz)
    unfold lin at l
    rw [h] at l
    exact Prod.ext h (hu.mul_left_cancel (add_left_cancel l))
lemma thickBound (hc : Chain q) (S : Finset (Pt q)) (a c d u v : ZMod q)
    (hq : ∀ x ∈ S, ∀ y ∈ S, Q a c d x = Q a c d y)
    (hl : ∀ x ∈ S, ∀ y ∈ S, lin u v x = lin u v y)
    (x : Pt q) (hx : x ∈ S) :
    S.card ≤ 8 * gg (jac a c d u v x)^2 := by
  let t := 2 * jac a c d u v x
  refine (cluster hc S (jac a c d u v) (fun y hy z hz =>
    secant (hq y hy z hz) (hl y hy z hz)) x hx (gg t ^ 2) ?_).trans ?_
  · intro T _ ht
    rcases T.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simp
    let K := univ.filter fun z : ZMod q => t*z = 0
    refine (card_le_card_of_injOn (t := K ×ˢ K) (fun z => (z.1-y.1,z.2-y.2)) ?_ ?_).trans ?_
    · exact fun z hz => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(ht z hz y hy).1⟩,
        mem_filter.mpr ⟨mem_univ _,(ht z hz y hy).2⟩⟩
    · intro z _ w _ h
      simpa [Prod.ext_iff] using h
    · rw [card_product,sq]
      exact Nat.mul_le_mul (ker t) (ker t)
  · exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (ggtwo _) 2)).trans_eq (by ring)
lemma splitCard {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] (m n : ℕ)
    (hm : (S.filter P).card ≤ m) (hn : (S.filter fun x => ¬ P x).card ≤ n) : S.card ≤ m+n := by
  rw [← card_filter_add_card_filter_not (s := S) P]
  exact Nat.add_le_add hm hn
lemma total (hc : Chain q) (S : Finset (Pt q)) (a c d s : ZMod q)
    (hs : ∀ x ∈ S, Q a c d x = s) : S.card ≤ 8*gg s*q := by
  let U := jac a c d 0 1
  let V := jac a c d 1 0
  have aux (u v : ZMod q) (hu : IsUnit u ∨ IsUnit v)
      (T : Finset (Pt q)) (ht : T ⊆ S) (hj : ∀ x ∈ T, gg (jac a c d u v x) ≤ gg s) :
      T.card ≤ 4*gg s*q := by
    refine (many T (lin u v) univ (fun _ _ => mem_univ _) (4*gg s) ?_).trans_eq (by simp [ZMod.card])
    intro b _
    let F := T.filter fun x => lin u v x = b
    rcases F.eq_empty_or_nonempty with h|⟨x,hx⟩
    · change F.card ≤ _
      simp [h]
    have hF : F ⊆ T := filter_subset ..
    exact (lineBound hc F a c d u v
      (fun y hy z hz => (hs y (ht (hF hy))).trans (hs z (ht (hF hz))).symm)
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
      hu x hx).trans (Nat.mul_le_mul_left _ (hj x (hF hx)))
  refine (splitCard S (fun x => U x ∣ V x) (4*gg s*q) (4*gg s*q) ?_ ?_).trans_eq (by ring)
  · apply aux 0 1 (.inr isUnit_one) _ (filter_subset ..)
    intro x hx
    apply ggle
    rw [← hs x (mem_filter.mp hx).1, show Q a c d x = U x*x.1 - V x*x.2 by
      unfold U V jac lin Q; ring]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left (mem_filter.mp hx).2 _)
  · apply aux 1 0 (.inl isUnit_one) _ (filter_subset ..)
    intro x hx
    apply ggle
    rw [← hs x (mem_filter.mp hx).1, show Q a c d x = U x*x.1 - V x*x.2 by
      unfold U V jac lin Q; ring]
    exact dvd_sub (dvd_mul_of_dvd_left ((hc _ _).resolve_left (mem_filter.mp hx).2) _) (dvd_mul_right ..)

end
end MC

-- Summing gradient gcds over the conic by divisors of the modulus.
open Finset
namespace MC
noncomputable section
variable {q : ℕ} [NeZero q]
lemma weight (S : Finset (Pt q)) (f : Pt q → ZMod q) (m : ℕ)
    (h : ∀ b : ZMod q, (S.filter fun x => f x = b).card ≤ m) :
    ∑ x ∈ S, gg (f x) ≤ q.divisors.card * (m*q) := by
  rw [← sum_const_nat (s := q.divisors) (m := m*q) (f := fun _ => m*q) (fun _ _ => rfl)]
  calc
    _ ≤ ∑ x ∈ S, ∑ d ∈ q.divisors, if d ∣ (f x).val then d else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hd : gg (f x) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,NeZero.ne _⟩
      simpa only [if_pos (show gg (f x) ∣ (f x).val from Nat.gcd_dvd_left ..)] using
        (single_le_sum (f := fun d => if d ∣ (f x).val then d else 0)
          (fun _ _ => Nat.zero_le _) hd)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      have dd := (Nat.mem_divisors.mp hd).1
      refine (Nat.mul_le_mul_right d (many _ f (univ.filter fun t : ZMod q => d ∣ t.val)
        (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) m
        (fun b _ => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (h b)))).trans ?_
      exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left m (mults dd))).trans_eq
        (by rw [mul_assoc,Nat.div_mul_cancel dd])
def curve (a c d s : ZMod q) := univ.filter fun x : Pt q => Q a c d x = s
def fib (a c d s u v b : ZMod q) := (curve a c d s).filter fun x => lin u v x = b
def energy (a c d s u v : ZMod q) := ∑ b : ZMod q, (fib a c d s u v b).card^2
lemma emain (hc : Chain q) (a c d s u v : ZMod q) (hu : IsUnit u ∨ IsUnit v) :
    energy a c d s u v ≤ 4 * ∑ x ∈ curve a c d s, gg (jac a c d u v x) := by
  rw [← sum_fiberwise_of_maps_to (g := lin u v) (t := univ) (s := curve a c d s)
    (fun _ _ => mem_univ _) (fun x => gg (jac a c d u v x)), mul_sum]
  refine sum_le_sum fun b _ => ?_
  let F := fib a c d s u v b
  change F.card^2 ≤ 4 * ∑ x ∈ F, _
  rw [mul_sum, sq, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => lineBound hc F a c d u v ?_ ?_ hu x hx
  · exact fun _ hy _ hz => (mem_filter.mp (mem_filter.mp hy).1).2.trans
      (mem_filter.mp (mem_filter.mp hz).1).2.symm
  · exact fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
lemma linearDvd {a c d u v : ZMod q} (x : Pt q) (hu : IsUnit u ∨ IsUnit v)
    (t : ZMod q) (h : t ∣ jac a c d u v x) (l : t ∣ lin u v x) : t ∣ Q a c d x := by
  rcases hu with hu|hu
  · apply (hu.dvd_mul_left).mp
    rw [show u * Q a c d x = (a*x.1+c*x.2)*lin u v x - x.2*jac a c d u v x by
      unfold Q jac lin; ring]
    exact dvd_sub (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right h _)
  · apply (hu.dvd_mul_left).mp
    rw [show v * Q a c d x = (c*x.1+d*x.2)*lin u v x + x.1*jac a c d u v x by
      unfold Q jac lin; ring]
    exact dvd_add (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right h _)
lemma ppEnergy (hc : Chain q) (a c d s u v : ZMod q) (hu : IsUnit u ∨ IsUnit v)
    (g : ℕ) (hg : gg (a*d-c^2) ≤ g) (hs : gg s ≤ g) :
    energy a c d s u v ≤ q*g^6*(64*q.divisors.card) := by
  let S := curve a c d s
  let J := jac a c d u v
  let P := fun x => gg (J x) ≤ g
  have hS : ∀ x ∈ S, Q a c d x = s := fun _ hx => (mem_filter.mp hx).2
  have h1 : ∑ x ∈ S.filter P, gg (J x) ≤ 8*g*q*g := by
    refine (sum_le_card_nsmul _ _ g (fun x hx => (mem_filter.mp hx).2)).trans ?_
    exact Nat.mul_le_mul_right g ((card_filter_le ..).trans
      ((total hc S a c d s hS).trans (by gcongr)))
  let T := S.filter fun x => ¬ P x
  have h2 : ∑ x ∈ T, gg (J x) ≤ q.divisors.card * (8*(g*g)^2*q) := by
    apply weight
    intro b
    let F := T.filter fun x => J x = b
    rcases F.eq_empty_or_nonempty with hf|⟨x,hx⟩
    · change F.card ≤ _
      simp [hf]
    have hF : F ⊆ S := (filter_subset ..).trans (filter_subset ..)
    have hl : gg (lin u v x) ≤ g := by
      rcases hc (lin u v x) (J x) with h|h
      · apply le_trans _ hs
        rw [← hS x (hF hx)]
        exact ggle (linearDvd x hu _ h (dvd_refl _))
      · exfalso
        apply (mem_filter.mp (mem_filter.mp hx).1).2
        apply le_trans _ hs
        rw [← hS x (hF hx)]
        exact ggle (linearDvd x hu _ (dvd_refl _) h)
    refine (thickBound hc F a c d (a*v-c*u) (c*v-d*u)
      (fun y hy z hz => (hS y (hF hy)).trans (hS z (hF hz)).symm)
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) x hx).trans ?_
    rw [show jac a c d (a*v-c*u) (c*v-d*u) x = -((a*d-c^2)*lin u v x) by
      unfold jac lin; ring]
    have hneg : gg (-((a*d-c^2)*lin u v x)) ≤ gg ((a*d-c^2)*lin u v x) :=
      ggle (by simp)
    have hh := hneg.trans ((ggmul ..).trans (Nat.mul_le_mul hg hl))
    gcongr
  have hg1 := (ggpos s).trans_le hs
  have hd1 : 1 ≤ q.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩⟩
  refine (emain hc a c d s u v hu).trans ?_
  change 4 * (∑ x ∈ S, gg (J x)) ≤ _
  rw [← sum_filter_add_sum_filter_not S P]
  refine (Nat.mul_le_mul_left 4 (Nat.add_le_add h1 h2)).trans ?_
  calc
    _ = 32*q*g^2*1 + 32*q*g^4*q.divisors.card := by ring
    _ ≤ 32*q*g^6*q.divisors.card + 32*q*g^6*q.divisors.card := by gcongr <;> norm_num
    _ = _ := by ring
lemma diag (hc : Chain q) (D s : ZMod q) (hs : gg s = 1) :
    energy 1 0 D s 1 0 ≤ 64*q.divisors.card*gg D*q := by
  let S := curve 1 0 D s
  have hS : ∀ x ∈ S, Q 1 0 D x = s := fun _ hx => (mem_filter.mp hx).2
  have ha (x : Pt q) : gg (jac 1 0 D 1 0 x) ≤ gg D * gg x.2 := by
    refine le_trans (ggle (y := D*x.2) ?_) (ggmul ..)
    simp [jac,lin]
  let P := fun x : Pt q => gg x.2 = 1
  have h1 : ∑ x ∈ S.filter P, gg (jac 1 0 D 1 0 x) ≤ 8*q*gg D := by
    refine (sum_le_card_nsmul _ _ (gg D) (fun x hx => (ha x).trans_eq
      (by rw [show gg x.2 = 1 from (mem_filter.mp hx).2,mul_one]))).trans ?_
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans
      ((total hc S 1 0 D s hS).trans_eq (by rw [hs,mul_one])))
  let T := S.filter fun x => ¬ P x
  have h2 : ∑ x ∈ T, gg x.2 ≤ q.divisors.card * (4*q) := by
    apply weight T Prod.snd
    intro b
    let F := T.filter fun x => x.2 = b
    rcases F.eq_empty_or_nonempty with hf|⟨x,hx⟩
    · change F.card ≤ _
      simp [hf]
    have hF : F ⊆ S := (filter_subset ..).trans (filter_subset ..)
    have hu : gg x.1 = 1 := by
      have aux (t : ZMod q) (h : t ∣ x.1) (k : t ∣ x.2) : gg t = 1 := by
        have hh : t ∣ s := by
          rw [← hS x (hF hx)]
          simp only [Q, one_mul,mul_zero,zero_mul,add_zero,sq]
          exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left k _) _)
        exact Nat.dvd_one.mp (hs ▸ ggmono hh)
      rcases hc x.1 x.2 with h|h
      · exact aux _ (dvd_refl _) h
      · exact False.elim ((mem_filter.mp (mem_filter.mp hx).1).2 (aux _ h (dvd_refl _)))
    refine (lineBound hc F 1 0 D 0 1
      (fun y hy z hz => (hS y (hF hy)).trans (hS z (hF hz)).symm)
      (fun y hy z hz => by simpa [lin] using
        (show y.2 = b from (mem_filter.mp hy).2).trans (mem_filter.mp hz).2.symm)
      (.inr isUnit_one) x hx).trans_eq (by simp [jac,lin,hu])
  have h3 : ∑ x ∈ T, gg (jac 1 0 D 1 0 x) ≤ gg D * (q.divisors.card*(4*q)) :=
    (sum_le_sum (fun x _ => ha x)).trans (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ h2)
  have hd1 : 1 ≤ q.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩⟩
  refine (emain hc 1 0 D s 1 0 (.inl isUnit_one)).trans ?_
  change 4 * (∑ x ∈ S, gg (jac 1 0 D 1 0 x)) ≤ _
  rw [← sum_filter_add_sum_filter_not S P]
  refine (Nat.mul_le_mul_left 4 (Nat.add_le_add h1 h3)).trans ?_
  calc
    _ ≤ 4*(8*q*gg D*q.divisors.card + gg D*(q.divisors.card*(4*q))) := by
      apply Nat.mul_le_mul_left; apply Nat.add_le_add_right; exact Nat.le_mul_of_pos_right _ hd1
    _ = 48*q.divisors.card*gg D*q := by ring
    _ ≤ _ := by gcongr; norm_num

end
end MC

-- Count points over a prime field using a slope through a chosen point.
open Finset
namespace MC
noncomputable section
variable {p : ℕ} [Fact p.Prime]
lemma circle (D s : ZMod p) (hs : s ≠ 0) (ht : (2 : ZMod p) ≠ 0)
    (T : Finset (Pt p)) (h : ∀ x ∈ T, x.1^2+D*x.2^2=s^2) :
    T.card ≤ (if D = 0 then 2 else 1)*(p+1) := by
  by_cases hd : D = 0
  · rw [if_pos hd]
    refine (card_le_card_of_injOn (t := ({s,-s} : Finset (ZMod p)) ×ˢ univ)
      id ?_ (Set.injOn_id _)).trans ?_
    · intro x hx
      have he : x.1^2=s^2 := by simpa [hd] using h x hx
      exact mem_product.mpr ⟨by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he,mem_univ _⟩
    · rw [card_product,card_univ,ZMod.card]
      exact Nat.mul_le_mul (card_le_two) (Nat.le_succ _)
  rw [if_neg hd,one_mul]
  let f := fun x : Pt p => if x.1 = -s then (none : Option (ZMod p)) else some (x.2/(x.1+s))
  have special (x : Pt p) (hx : x ∈ T) (he : x.1 = -s) : x.2 = 0 := by
    have hh := h x hx
    rw [he,neg_sq] at hh
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (add_eq_left.mp hh)).resolve_left hd)
  have param (x : Pt p) (hx : x ∈ T) (k : ZMod p) (hk : x.2/(x.1+s) = k)
      (he : x.1 ≠ -s) : (1+D*k^2)*(x.1+s) = 2*s ∧ x.2=k*(x.1+s) := by
    have hu := mt eq_neg_iff_add_eq_zero.mpr he
    have hy := (div_eq_iff hu).mp hk
    refine ⟨mul_right_cancel₀ hu ?_,hy⟩
    have hh := h x hx
    rw [hy] at hh
    linear_combination hh
  refine (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_).trans_eq
    (by simp [ZMod.card])
  intro x hx y hy eq
  unfold f at eq
  split_ifs at eq with h₁ h₂ h₂
  · exact Prod.ext (h₁.trans h₂.symm) ((special x hx h₁).trans (special y hy h₂).symm)
  · obtain ⟨a,b⟩ := param x hx _ (Option.some.inj eq) h₁
    obtain ⟨c,d⟩ := param y hy _ rfl h₂
    have hn := left_ne_zero_of_mul (a.trans_ne (mul_ne_zero ht hs) : (1+D*(y.2/(y.1+s))^2)*(x.1+s) ≠ 0)
    have e := mul_left_cancel₀ hn (a.trans c.symm)
    exact Prod.ext (add_right_cancel e) (b.trans ((congrArg (_ * ·) e).trans d.symm))

set_option maxHeartbeats 600000 in
lemma fieldBound (a c d s : ZMod p) (hs : s ≠ 0) (ht : (2 : ZMod p) ≠ 0)
    (T : Finset (Pt p)) (h : ∀ x ∈ T, Q a c d x = s) :
    T.card ≤ (if a*d-c^2 = 0 then 2 else 1)*(p+1) := by
  rcases T.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · simp
  let f := fun x : Pt p =>
    ((a*r.1+c*r.2)*x.1+(c*r.1+d*r.2)*x.2, r.1*x.2-r.2*x.1)
  have hf (x : Pt p) : (f x).1^2+(a*d-c^2)*(f x).2^2 = Q a c d r * Q a c d x := by
    unfold f Q
    ring
  refine (card_image_of_injOn (f := f) (s := T) ?_).symm.le.trans
    (circle _ _ hs ht _ ?_)
  · intro x _ y _ e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    dsimp [f] at e₁ e₂
    have hn : Q a c d r ≠ 0 := (h r hr).trans_ne hs
    apply Prod.ext
    · apply mul_left_cancel₀ hn
      unfold Q
      linear_combination r.1*e₁ - (c*r.1+d*r.2)*e₂
    · apply mul_left_cancel₀ hn
      unfold Q
      linear_combination r.2*e₁ + (a*r.1+c*r.2)*e₂
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [hf,h r hr,h x hx,sq]

end
end MC

-- Lift one residue class by projecting onto a free coordinate.
open Finset
namespace MC
noncomputable section
variable {q h p e : ℕ} [NeZero q]
abbrev red (h : p ∣ q) := ZMod.castHom h (ZMod p)
def down (h : p ∣ q) (x : Pt q) : Pt p := (red h x.1,red h x.2)
def Fixed (S : Finset (Pt q)) (hh : h ∣ q) :=
  ∀ x ∈ S, ∀ y ∈ S, down hh x = down hh y
lemma comp {m : ℕ} (d : m ∣ p) (k : p ∣ q) (x : ZMod q) :
    red d (red k x) = red (d.trans k) x := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  simp only [map_intCast]
lemma downQ (k : p ∣ q) (a c d : ZMod q) (x : Pt q) :
    Q (red k a) (red k c) (red k d) (down k x) = red k (Q a c d x) := by
  simp only [Q,down,map_ofNat,map_add,map_mul,map_pow]
lemma unitPP [NeZero (p^e)] (hp : p.Prime) (k : p ∣ p^e) (x : ZMod (p^e))
    (hx : red k x ≠ 0) : IsUnit x := by
  have hn : ¬ p ∣ x.val := by
    intro h
    apply hx
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact h
  rw [← ggunit]
  exact ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e).gcd_eq_one
lemma rangeBound (S : Finset (Pt q)) (hh : h ∣ q) (f : Pt q → ZMod q)
    (hf : ∀ x ∈ S, ∀ y ∈ S, red hh (f x) = red hh (f y))
    (N : ℕ) (hn : ∀ b : ZMod q, (S.filter fun x => f x = b).card ≤ N) :
    S.card ≤ N*(q/h) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · simp
  refine (card_le_mul_card_image (f := f) S N (fun b _ => hn b)).trans
    (Nat.mul_le_mul_left _ ((card_le_card_of_injOn (fun y => y - f r) ?_ ?_).trans (mults hh)))
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (red hh),ZMod.natCast_zmod_val,
      map_sub,hf x hx r hr,sub_self]
  · exact fun _ _ _ _ he => sub_left_inj.mp he
lemma linearFixed (S : Finset (Pt q)) (hh : h ∣ q) (H : Fixed S hh) (u v : ZMod q) :
    ∀ x ∈ S, ∀ y ∈ S, red hh (lin u v x) = red hh (lin u v y) := by
  intro x hx y hy
  have e := H x hx y hy
  simp only [down,Prod.mk.injEq] at e
  simp only [lin,map_add,map_mul,e.1,e.2]
lemma evenBound (hc : Chain q) (S : Finset (Pt q)) (hh : h ∣ q) (H : Fixed S hh)
    (a c d s : ZMod q) (hs : ∀ x ∈ S, Q a c d x = s) (hu : IsUnit s) :
    S.card ≤ 8*(q/h) := by
  let P := fun x => gg (jac a c d 0 1 x) ≤ 1
  have aux (u v : ZMod q) (huv : IsUnit u ∨ IsUnit v) (T : Finset (Pt q)) (ht : T ⊆ S)
      (hj : ∀ x ∈ T, gg (jac a c d u v x) ≤ 1) : T.card ≤ 4*(q/h) := by
    refine rangeBound T hh _ (linearFixed T hh (fun _ hx _ hy => H _ (ht hx) _ (ht hy)) u v) 4 ?_
    intro b
    let F := T.filter fun x => lin u v x = b
    rcases F.eq_empty_or_nonempty with hf|⟨x,hx⟩
    · change F.card ≤ _
      simp [hf]
    have hF : F ⊆ T := filter_subset ..
    exact (lineBound hc F a c d u v
      (fun y hy z hz => (hs y (ht (hF hy))).trans (hs z (ht (hF hz))).symm)
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
      huv x hx).trans (by have := hj x (hF hx); omega)
  classical
  rw [show 8 = 4+4 by decide,add_mul]
  apply splitCard S P
  · exact aux 0 1 (.inr isUnit_one) _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
  · apply aux 1 0 (.inl isUnit_one) _ (filter_subset ..)
    intro x hx
    let U := jac a c d 0 1 x
    let V := jac a c d 1 0 x
    have eq : s = U*x.1 - V*x.2 := by
      rw [← hs x (mem_filter.mp hx).1]
      unfold U V jac lin Q
      ring
    have one := (ggunit _).mpr hu
    rcases hc U V with h|h
    · apply False.elim ( (mem_filter.mp hx).2 ?_)
      change gg U ≤ 1
      rw [← one]
      exact ggle (eq.symm ▸ dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left h _))
    · rw [← one,eq]
      exact ggle (dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_right ..))
lemma oddFixed [NeZero (p^e)] (hp : p.Prime) [Fact p.Prime] (k : p ∣ p^e)
    (ht : (2 : ZMod p) ≠ 0) (S : Finset (Pt (p^e))) (hh : h ∣ p^e) (H : Fixed S hh)
    (K : Fixed S k) (a c d s : ZMod (p^e)) (hs : ∀ x ∈ S, Q a c d x = s) (hu : IsUnit s) :
    S.card ≤ p^e/h := by
  rcases S.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · simp
  have aux (u v : ZMod (p^e)) (hj : red k (jac a c d u v r) ≠ 0) :
      S.card ≤ p^e/h := by
    refine (rangeBound S hh _ (linearFixed S hh H u v) 1 ?_).trans_eq (one_mul _)
    intro b
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    have hh' := secant ((hs x hx).trans (hs y hy).symm) (ex.trans ey.symm)
    have hf := linearFixed S k K (a*v-c*u) (c*v-d*u)
    have hw : IsUnit (jac a c d u v x + jac a c d u v y) := by
      apply unitPP hp k
      rw [map_add]
      unfold jac at hj ⊢
      rw [hf x hx r hr,hf y hy r hr,← two_mul]
      exact mul_ne_zero ht hj
    exact Prod.ext (sub_eq_zero.mp (hw.mul_left_cancel (hh'.1.trans (mul_zero _).symm)))
      (sub_eq_zero.mp (hw.mul_left_cancel (hh'.2.trans (mul_zero _).symm)))
  by_cases hz : red k (jac a c d 0 1 r) = 0
  · apply aux 1 0
    intro hz'
    apply (hu.map (red k)).ne_zero
    rw [← hs r hr, show Q a c d r = jac a c d 0 1 r*r.1-jac a c d 1 0 r*r.2 by
      unfold Q jac lin; ring, map_sub,map_mul,map_mul,hz,hz',zero_mul,zero_mul,sub_zero]
  · exact aux 0 1 hz

lemma oddTotal [NeZero (p^e)] (hp : p.Prime) [Fact p.Prime] (k : p ∣ p^e)
    (ht : (2 : ZMod p) ≠ 0) (S : Finset (Pt (p^e)))
    (a c d s : ZMod (p^e)) (hs : ∀ x ∈ S, Q a c d x = s) (hu : IsUnit s) :
    S.card ≤ p^e/p*((if red k (a*d-c^2) = 0 then 2 else 1)*(p+1)) := by
  refine (card_le_mul_card_image (f := down k) S (p^e/p) ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro b _
    let T := S.filter fun x => down k x = b
    have H : Fixed T k := fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact oddFixed hp k ht T k H H a c d s (fun x hx => hs x (mem_filter.mp hx).1) hu
  · rw [map_sub,map_mul,map_pow]
    apply fieldBound _ _ _ _ (hu.map (red k)).ne_zero ht
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [downQ,hs x hx]

end
end MC

-- Sharp local constants for odd primes and the prime two.
open Finset
namespace MC
noncomputable section
def factor (D p : ℕ) : ℚ := (if p = 2 then 8 else 1)*(if p ∣ D then 2 else 1)*(1+1/(p:ℚ))
lemma low (D p : ℕ) : (if p = 2 then 8 else 1 : ℚ) ≤ factor D p := by
  have h : (1 : ℚ) ≤ 1+1/(p:ℚ) := by simp [show 0 ≤ 1/(p:ℚ) by positivity]
  unfold factor
  split_ifs <;> linarith
lemma scale (a b q h : ℕ) (hh : h ∣ q) (ha : a ≤ b*(q/h)) :
    (a : ℚ)*h ≤ (b : ℚ)*q := by
  exact_mod_cast (Nat.mul_le_mul_right h ha).trans_eq (by rw [mul_assoc,Nat.div_mul_cancel hh])
lemma localLift {p e h : ℕ} [NeZero (p^e)] (hp : p.Prime) (he : e ≠ 0)
    (D : ℕ) (S : Finset (Pt (p^e))) (hh : h ∣ p^e) (H : Fixed S hh)
    (a c d s : ZMod (p^e)) (hs : ∀ x ∈ S, Q a c d x = s) (hu : IsUnit s)
    (hD : a*d-c^2 = D) :
    (S.card : ℚ)*h ≤ factor D p*(↑(p^e : ℕ) : ℚ) := by
  have k := dvd_pow_self p he
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases ht : p = 2
  · refine (scale _ 8 _ _ hh (evenBound (chainPP hp) S hh H a c d s hs hu)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [ht] using low D p
  have ht' : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => ht (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  by_cases hd : p ∣ h
  · have K : Fixed S k := by
      intro x hx y hy
      have t := H x hx y hy
      simp only [down,Prod.mk.injEq] at t ⊢
      rw [← comp hd hh,← comp hd hh,← comp hd hh,← comp hd hh,t.1,t.2]
      exact ⟨rfl,rfl⟩
    refine (scale _ 1 _ _ hh (by rw [one_mul]; exact oddFixed hp k ht' S hh H K a c d s hs hu)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [ht] using low D p
  have heq : h = 1 := by
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hh
    by_cases hi : i = 0
    · simp [hi]
    · exact (hd (dvd_pow_self p hi)).elim
  have b := oddTotal hp k ht' S a c d s hs hu
  simp only [hD,map_natCast,ZMod.natCast_eq_zero_iff] at b
  rw [heq,Nat.cast_one,mul_one]
  refine (Nat.cast_le.mpr b).trans_eq ?_
  have hmul : (↑(p^e/p : ℕ) : ℚ) * (p:ℚ) = (↑(p^e : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel k
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← hmul]
  unfold factor
  split_ifs <;> push_cast <;> field_simp <;> ring

end
end MC

-- Chinese remaindering of the projected second moment.
open Finset
namespace MC
noncomputable section
variable {m n q : ℕ} [NeZero m] [NeZero n] [NeZero q]
lemma crtEq (hc : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.chineseRemainder hc x = (red (dvd_mul_right m n) x,red (dvd_mul_left n m) x) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  simp only [map_intCast]
  rfl
lemma crtCard (hc : m.Coprime n) (S : Finset (Pt (m*n))) (T : Finset (Pt m)) (U : Finset (Pt n))
    (ht : ∀ x ∈ S, down (dvd_mul_right m n) x ∈ T)
    (hu : ∀ x ∈ S, down (dvd_mul_left n m) x ∈ U) : S.card ≤ T.card * U.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (down (dvd_mul_right m n) x,down (dvd_mul_left n m) x))
    (fun x hx => mem_product.mpr ⟨ht x hx,hu x hx⟩) ?_
  intro x _ y _ he
  simp only [down,Prod.mk.injEq] at he
  apply Prod.ext <;> apply (ZMod.chineseRemainder hc).injective <;>
    rw [crtEq,crtEq] <;> simp only [he.1.1,he.1.2,he.2.1,he.2.2]
lemma mapFib (k : m ∣ q) (a c d s u v b : ZMod q) (x : Pt q)
    (hx : x ∈ fib a c d s u v b) :
    down k x ∈ fib (red k a) (red k c) (red k d) (red k s) (red k u) (red k v) (red k b) := by
  simp only [fib,curve,mem_filter,mem_univ,true_and] at hx ⊢
  rw [downQ,hx.1,← hx.2]
  simp only [lin,down,map_add,map_mul,and_self]
lemma crtEnergy (hc : m.Coprime n) (a c d s u v : ZMod (m*n)) :
    energy a c d s u v ≤
      energy (red (dvd_mul_right m n) a) (red (dvd_mul_right m n) c)
        (red (dvd_mul_right m n) d) (red (dvd_mul_right m n) s)
        (red (dvd_mul_right m n) u) (red (dvd_mul_right m n) v) *
      energy (red (dvd_mul_left n m) a) (red (dvd_mul_left n m) c)
        (red (dvd_mul_left n m) d) (red (dvd_mul_left n m) s)
        (red (dvd_mul_left n m) u) (red (dvd_mul_left n m) v) := by
  let l := red (dvd_mul_right m n)
  let r := red (dvd_mul_left n m)
  let F := fun b => (fib (l a) (l c) (l d) (l s) (l u) (l v) b).card^2
  let G := fun b => (fib (r a) (r c) (r d) (r s) (r u) (r v) b).card^2
  change _ ≤ (∑ b, F b)*(∑ b, G b)
  rw [sum_mul_sum, ← Fintype.sum_prod_type (fun z : ZMod m × ZMod n => F z.1 * G z.2),
    ← Equiv.sum_comp (ZMod.chineseRemainder hc).toEquiv]
  apply sum_le_sum
  intro b _
  change (fib a c d s u v b).card^2 ≤ F (ZMod.chineseRemainder hc b).1 * G (ZMod.chineseRemainder hc b).2
  rw [crtEq]
  unfold F G l r
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (crtCard hc _ _ _ (mapFib _ _ _ _ _ _ _ _) (mapFib _ _ _ _ _ _ _ _)) _
lemma globalEnergy (D : ℕ) (u v : ℤ) (q : ℕ) [nq : NeZero q]
    (a c d s : ZMod q) (hD : a*d-c^2 = D) (hs : s ∣ (D : ZMod q))
    (hu : Nat.Coprime (Nat.gcd u.natAbs v.natAbs) q) :
    energy a c d s u v ≤ q*(D.gcd q)^6*(64^q.primeFactors.card*q.divisors.card) := by
  revert nq
  induction q using Nat.recOnPrimeCoprime with
  | zero => intro nq; exact (NeZero.ne 0 rfl).elim
  | prime_pow p e hp =>
    intro nq
    by_cases he : e = 0
    · subst e
      have aux (b : ZMod (p^0)) : (fib a c d s u v b).card ≤ 1 :=
        (card_le_univ _).trans_eq (by simp [Pt,ZMod.card])
      refine (sum_le_sum (fun b _ => Nat.pow_le_pow_left (aux b) 2)).trans ?_
      rw [sum_const,card_univ,ZMod.card]; simp
    have k := dvd_pow_self p he
    have hunit : IsUnit (u : ZMod (p^e)) ∨ IsUnit (v : ZMod (p^e)) := by
      by_cases h : red k (u : ZMod (p^e)) = 0
      · right
        apply unitPP hp k
        intro h'
        rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at h h'
        exact hp.ne_one (Nat.dvd_one.mp (hu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd h h') k))
      · exact .inl (unitPP hp k _ h)
    rw [Nat.primeFactors_prime_pow he hp,card_singleton,pow_one]
    refine ppEnergy (chainPP hp) a c d s _ _ hunit _ ?_ ?_
    · rw [hD,castgg]
    · exact (ggle hs).trans_eq (castgg _)
  | coprime m n hm hn hc ih jh =>
    intro nq
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero n := ⟨by omega⟩
    have l := dvd_mul_right m n
    have r := dvd_mul_left n m
    have step {t : ℕ} (k : t ∣ m*n) :
        red k a*red k d-red k c^2 = (D : ZMod t) ∧ red k s ∣ (D : ZMod t) := by
      rw [← map_mul,← map_pow,← map_sub,hD,map_natCast]
      exact ⟨rfl,by simpa only [map_natCast] using map_dvd (red k) hs⟩
    refine (crtEnergy hc a c d s u v).trans ?_
    simp only [map_intCast]
    refine (Nat.mul_le_mul (ih _ _ _ _ (step l).1 (step l).2 (hu.of_dvd_right l))
      (jh _ _ _ _ (step r).1 (step r).2 (hu.of_dvd_right r))).trans_eq ?_
    rw [hc.gcd_mul,hc.card_divisors_mul,Nat.primeFactors_mul (NeZero.ne m) (NeZero.ne n),
      card_union_of_disjoint hc.disjoint_primeFactors,pow_add]
    ring

end
end MC

-- Chinese remaindering of the restricted lifts.
open Finset
namespace MC
noncomputable section
lemma fixedDown {h m q : ℕ} [NeZero q] (S : Finset (Pt q)) (k : m ∣ q)
    (H : Fixed S (Nat.gcd_dvd_right h q)) :
    Fixed (S.image (down k)) (Nat.gcd_dvd_right h m) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have t := H x hx y hy
  have w := Nat.gcd_dvd_gcd_of_dvd_right h k
  simp only [down,Prod.mk.injEq] at t ⊢
  exact ⟨by simpa only [comp] using congrArg (red w) t.1,
    by simpa only [comp] using congrArg (red w) t.2⟩

lemma globalLift (h D q : ℕ) [nq : NeZero q] (S : Finset (Pt q))
    (H : Fixed S (Nat.gcd_dvd_right h q)) (a c d s : ZMod q)
    (hs : ∀ x ∈ S, Q a c d x = s) (hu : IsUnit s) (hD : a*d-c^2 = D) :
    (S.card : ℚ)*(h.gcd q : ℕ) ≤ (∏ p ∈ q.primeFactors, factor D p)*(q:ℚ) := by
  revert nq
  induction q using Nat.recOnPrimeCoprime with
  | zero => intro nq; exact (NeZero.ne 0 rfl).elim
  | prime_pow p e hp =>
    intro nq
    by_cases he : e = 0
    · subst e
      have h1 : S.card ≤ 1 := (card_le_univ S).trans_eq (by simp [Pt])
      simpa using (Nat.cast_le (α := ℚ)).mpr h1
    rw [Nat.primeFactors_prime_pow he hp,prod_singleton]
    exact localLift hp he D S _ H a c d s hs hu hD
  | coprime m n hm hn hc ih jh =>
    intro nq
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have l := dvd_mul_right m n
    have r := dvd_mul_left n m
    have step {t : ℕ} (k : t ∣ m*n) :
        ∀ x ∈ S.image (down k), Q (red k a) (red k c) (red k d) x = red k s := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      rw [downQ,hs x hx]
    have det {t : ℕ} (k : t ∣ m*n) :
        red k a*red k d-red k c^2 = (D : ZMod t) := by
      rw [← map_mul,← map_pow,← map_sub,hD,map_natCast]
    have A := ih _ (fixedDown S l H) _ _ _ _ (step l) (hu.map _) (det l)
    have B := jh _ (fixedDown S r H) _ _ _ _ (step r) (hu.map _) (det r)
    have C := crtCard hc S (S.image (down l)) (S.image (down r))
      (fun _ hx => mem_image_of_mem _ hx) (fun _ hx => mem_image_of_mem _ hx)
    rw [hc.gcd_mul,Nat.primeFactors_mul (NeZero.ne m) (NeZero.ne n),
      prod_union hc.disjoint_primeFactors,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm _ _ (m : ℚ)]
    refine le_trans ?_ (mul_le_mul A B (by positivity) ((by positivity : (0 : ℚ) ≤
      ((S.image (down l)).card : ℚ) * (↑(h.gcd m) : ℚ)).trans A))
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C) (by positivity)

lemma prodBound (D q : ℕ) [NeZero q] :
    (∏ p ∈ q.primeFactors, factor D p) ≤
      8 * (2:ℚ)^(D.gcd q).primeFactors.card *
      ∏ p ∈ q.primeFactors, (1 + 1/(p:ℚ)) := by
  have h : (q.primeFactors.filter fun p => p ∣ D) = (D.gcd q).primeFactors := by
    ext p
    rw [mem_filter,Nat.mem_primeFactors_of_ne_zero (NeZero.ne q),
      Nat.mem_primeFactors_of_ne_zero (Nat.gcd_pos_of_pos_right D (NeZero.pos q)).ne',
      Nat.dvd_gcd_iff]
    tauto
  unfold factor
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',← prod_filter, h,prod_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split <;> norm_num

end
end MC

open Finset MC
lemma MC.diagFib {q : ℕ} [NeZero q] (D a b : ZMod q) :
    (univ.filter fun v : ZMod q => b^2 + D*v^2 = a).card = (fib 1 0 D a 1 0 b).card := by
  refine card_bij (fun v _ => (b,v)) ?_ ?_ ?_
  · intro v hv
    simpa [fib,curve,lin,Q] using hv
  · intro x _ y _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y⟩ h
    simp [fib,curve,lin,Q] at h
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [← h.2]; exact h.1⟩,Prod.ext h.2.symm rfl⟩
theorem Conjectures.Goldbach.Ms12PrimitiveConicLiftsAndProjectionSecondMoment : (letI := Classical.propDecidable;
(∀ (a0 c d : ℤ),
  0 < a0 →
  0 < a0 * d - c ^ 2 →
  Nat.gcd a0.natAbs (Nat.gcd (2 * c).natAbs d.natAbs) = 1 →
  let D : ℕ := (a0 * d - c ^ 2).toNat
  (∀ (q h : ℕ) [NeZero q] [NeZero h] (hh : h ∣ q) (s : ZMod q) (δ1 δ2 : ZMod h),
    Nat.Coprime s.val q →
    ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun x =>
      ((a0 : ZMod q) * x.1 ^ 2 + 2 * (c : ZMod q) * x.1 * x.2 + (d : ZMod q) * x.2 ^ 2 = s) ∧
      ZMod.castHom hh (ZMod h) x.1 = δ1 ∧
      ZMod.castHom hh (ZMod h) x.2 = δ2)).card : ℚ) ≤
      (8 : ℚ) * ((2 : ℚ) ^ (Nat.gcd D q).primeFactors.card) *
        ((q : ℚ) / (h : ℚ)) *
        (q.primeFactors.prod (fun p => (1 : ℚ) + 1 / (p : ℚ))))) ∧
  (∀ (h : ℕ) [NeZero h] (ξ1 ξ2 : ℤ) (s : ZMod h),
    Nat.gcd (Nat.gcd ξ1.natAbs ξ2.natAbs) h = 1 →
    Nat.gcd s.val h ∣ D →
    let n_h : ZMod h → ℕ := fun b =>
      ((Finset.univ : Finset (ZMod h × ZMod h)).filter (fun x =>
        ((a0 : ZMod h) * x.1 ^ 2 + 2 * (c : ZMod h) * x.1 * x.2 + (d : ZMod h) * x.2 ^ 2 = s) ∧
        (ξ1 : ZMod h) * x.1 + (ξ2 : ZMod h) * x.2 = b)).card
    ((Finset.univ : Finset (ZMod h)).sum (fun b => (n_h b) ^ 2)) ≤
      h * (Nat.gcd D h) ^ 6 *
        (h.primeFactors.prod (fun p => 64 * (h.factorization p + 1))))) ∧
(∀ (D p e : ℕ) [NeZero (p ^ e)] (a : ZMod (p ^ e)),
  1 ≤ D → p.Prime →
  Nat.Coprime a.val (p ^ e) →
  let rho : ZMod (p ^ e) → ℕ := fun b =>
    ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun v =>
      b ^ 2 + (D : ZMod (p ^ e)) * v ^ 2 = a)).card
  ((Finset.univ : Finset (ZMod (p ^ e))).sum (fun b => (rho b) ^ 2)) ≤
    64 * (e + 1) * Nat.gcd D (p ^ e) * (p ^ e))) := by
  constructor
  · intro a c d _ hdet _ D
    have det (q : ℕ) : (a : ZMod q)*d-(c : ZMod q)^2 = D := by
      have e : (D : ℤ) = a*d-c^2 := Int.toNat_of_nonneg hdet.le
      simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,Int.cast_pow] using
        congrArg (fun z : ℤ => (z : ZMod q)) e.symm
    constructor
    · intro q h _ _ hh s u v hs
      let S := univ.filter fun x : Pt q => Q a c d x = s ∧ red hh x.1 = u ∧ red hh x.2 = v
      have H : Fixed S hh := by
        intro x hx y hy
        obtain ⟨_,_,hx,hy'⟩ := mem_filter.mp hx
        obtain ⟨_,_,hz,hw⟩ := mem_filter.mp hy
        exact Prod.ext (hx.trans hz.symm) (hy'.trans hw.symm)
      have H' : Fixed S (Nat.gcd_dvd_right h q) := by
        have aux (t : ℕ) (ht : t ∣ q) (he : t = h) : Fixed S ht := by
          subst t
          exact H
        exact aux _ _ (Nat.gcd_eq_left hh)
      have B := globalLift h D q S H' a c d s (fun _ hx => (mem_filter.mp hx).2.1)
        ((ggunit s).mp hs) (det q)
      rw [Nat.gcd_eq_left hh] at B
      refine le_trans (le_of_eq (b := (S.card : ℚ)) ?_) ?_
      · apply congrArg (fun k : ℕ => (k : ℚ))
        apply congrArg Finset.card
        ext x
        simp only [S,Pt,Q,red,mem_filter]
        exact ⟨fun h => mem_filter.mpr h,fun h => mem_filter.mp h⟩
      have hp : 0 < (h:ℚ) := by exact_mod_cast NeZero.pos h
      apply le_of_mul_le_mul_right _ hp
      refine (B.trans (mul_le_mul_of_nonneg_right (prodBound D q) (by positivity))).trans_eq ?_
      field_simp
    · intro h _ u v s hu hs n
      have hdiv : s ∣ (D : ZMod h) :=
        (dvdgg s).trans (map_dvd (Nat.castRingHom (ZMod h)) hs)
      have B := globalEnergy D u v h a c d s (det h) hdiv hu
      rw [prod_mul_distrib,prod_const,← Nat.card_divisors (NeZero.ne h)]
      refine le_trans (le_of_eq (sum_congr rfl (fun b _ => ?_))) B
      apply congrArg (fun k : ℕ => k^2)
      apply congrArg Finset.card
      ext x
      simp only [fib,curve,Pt,mem_filter,mem_univ,true_and,Q,lin]
      exact ⟨fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,h.2⟩,
        fun h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
  · intro D p e _ a _ hp ha rho
    have B := diag (chainPP hp) (D : ZMod (p^e)) a ha
    rw [castgg,Nat.divisors_prime_pow hp,card_map,card_range] at B
    refine le_trans (le_of_eq (sum_congr rfl (fun b _ => ?_))) B
    apply congrArg (fun k : ℕ => k^2)
    refine Eq.trans ?_ (diagFib D a b)
    apply congrArg Finset.card
    ext x
    simp only [mem_filter]
