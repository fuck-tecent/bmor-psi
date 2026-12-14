import Mathlib
namespace Conjectures.Goldbach.Tp18Admissibility_aux
open Finset
variable (c d : ℤ) (m : ℕ)
def S (a : ℤ) :=
  (((range m) ×ˢ (range m)).filter (fun x =>
    Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
def w (a : ℤ) := if Int.gcd a m = 1 then (S c d m a : ℚ) else 0
def R (a : ℤ) := w c d m a / (∑ x ∈ range m, w c d m x)
def G (j : Bool) (N : ℤ) :=
  (m : ℚ) * ∑ a ∈ range m, R c d m a *
    (if j then R c d m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
def U (a : ℤ) := Int.gcd a m = 1
def T (a : ℤ) := U m a ∧ ∃ x y : ℤ, U m x ∧ Int.ModEq (m : ℤ) (c*x^2 + d*y^2) a
def P (j : Bool) (N : ℤ) := ∃ a : ℤ, T c d m a ∧ (if j then T c d m (N-a) else U m (N-a))
variable {m} {a b : ℤ}
lemma um (h : Int.ModEq (m : ℤ) a b) : U m a ↔ U m b := by
  unfold U
  rw [← Int.gcd_emod a, ← Int.gcd_emod b, show a % (m:ℤ) = b % m from h]
lemma tm (h : Int.ModEq (m : ℤ) a b) : T c d m a → T c d m b := by
  rintro ⟨u,x,y,v,e⟩
  exact ⟨(um h).mp u,x,y,v,e.trans h⟩
lemma rep (hm : 0 < m) (a : ℤ) : ∃ n ∈ range m, Int.ModEq (m:ℤ) a n := by
  have h : (0:ℤ) < m := by omega
  refine ⟨(a % m).toNat, mem_range.mpr (by have := Int.emod_lt_of_pos a h; omega), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg a h.ne')]
  exact (Int.emod_emod a m).symm
lemma wn (a : ℤ) : 0 ≤ w c d m a := by unfold w; split <;> positivity
lemma wp (hm : 0 < m) : 0 < w c d m a ↔ T c d m a := by
  unfold w S
  split
  next h =>
    rw [Nat.cast_pos, card_pos]
    constructor
    · rintro ⟨⟨x,y⟩,hx⟩
      obtain ⟨_,u,e⟩ := mem_filter.mp hx
      exact ⟨h,x,y,by simpa [U] using u.gcd_eq_one,e⟩
    · rintro ⟨_,x,y,u,e⟩
      obtain ⟨i,hi,ei⟩ := rep hm x
      obtain ⟨k,hk,ek⟩ := rep hm y
      refine ⟨(i,k),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,?_,?_⟩⟩
      · simpa [U,Nat.Coprime] using (um ei).mp u
      · exact (((ei.pow 2).mul_left c).add ((ek.pow 2).mul_left d)).symm.trans e
  next h => simp [T,U,h]
lemma rn (a : ℤ) : 0 ≤ R c d m a :=
  div_nonneg (wn c d a) (sum_nonneg fun _ _ => wn c d _)
lemma rp (hm : 0 < m) : 0 < R c d m a ↔ T c d m a := by
  constructor
  · intro h
    exact (wp c d hm).mp ((div_pos_iff.mp h).elim And.left fun t => absurd t.1 (wn c d a).not_gt)
  · intro h
    obtain ⟨i,hi,e⟩ := rep hm a
    exact div_pos ((wp c d hm).mpr h) (sum_pos' (fun _ _ => wn c d _)
      ⟨i,hi,(wp c d hm).mpr (tm c d e h)⟩)
lemma gp (hm : 0 < m) (j : Bool) (N : ℤ) : 0 < G c d m j N ↔ P c d m j N := by
  have hφ : (0:ℚ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  let f := fun b : ℤ => if j then R c d m b else if Int.gcd b m = 1 then 1/(Nat.totient m : ℚ) else 0
  have fn (b) : 0 ≤ f b := by unfold f; split; exact rn c d b; split <;> positivity
  have fp (b) : 0 < f b ↔ (if j then T c d m b else U m b) := by
    unfold f
    split
    · exact rp c d hm
    · split
      next h => exact iff_of_true (by positivity) h
      next h => exact iff_of_false (lt_irrefl _) h
  change 0 < (m:ℚ) * ∑ a ∈ range m, R c d m a * f (N-a) ↔ _
  rw [mul_pos_iff_of_pos_left (by positivity : (0:ℚ) < m),
    sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (rn c d _) (fn _))]
  constructor
  · rintro ⟨i,_,hi⟩
    rcases mul_pos_iff.mp hi with h|h
    · exact ⟨i,(rp c d hm).mp h.1,(fp _).mp h.2⟩
    · exact absurd h.1 (rn c d _).not_gt
  · rintro ⟨a,ha,hb⟩
    obtain ⟨i,hi,e⟩ := rep hm a
    refine ⟨i,hi,mul_pos ((rp c d hm).mpr (tm c d e ha)) ((fp _).mpr ?_)⟩
    have ee := (Int.ModEq.refl N).sub e
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    · exact (um ee).mp hb
    · exact tm c d ee hb
variable {n p : ℕ}
lemma uc : U m a ↔ a.natAbs.Coprime m := by
  simp [U,Int.gcd_eq_natAbs_gcd_natAbs,Nat.Coprime]
lemma joinU (u : U m a) (v : U n a) : U (m*n) a :=
  uc.mpr (Nat.coprime_mul_iff_right.mpr ⟨uc.mp u,uc.mp v⟩)
lemma crt (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (a b : ℤ) :
    ∃ z : ℤ, Int.ModEq (m:ℤ) a z ∧ Int.ModEq (n:ℤ) b z := by
  obtain ⟨i,_,hi⟩ := rep hm a
  obtain ⟨k,_,hk⟩ := rep hn b
  obtain ⟨z,hz,ez⟩ := Nat.chineseRemainder co i k
  exact ⟨z,hi.trans (Int.natCast_modEq_iff.mpr hz.symm),hk.trans (Int.natCast_modEq_iff.mpr ez.symm)⟩
lemma joinT (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (u : T c d m a) (v : T c d n a) : T c d (m*n) a := by
  obtain ⟨ua,x,y,ux,e⟩ := u
  obtain ⟨va,z,t,vz,f⟩ := v
  obtain ⟨i,hi,ki⟩ := crt hm hn co x z
  obtain ⟨k,hk,kk⟩ := crt hm hn co y t
  refine ⟨joinU ua va,i,k,joinU ((um hi).mp ux) ((um ki).mp vz),?_⟩
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  exact co.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp ((((hi.pow 2).mul_left c).add ((hk.pow 2).mul_left d)).symm.trans e).dvd)
    (Int.natCast_dvd.mp ((((ki.pow 2).mul_left c).add ((kk.pow 2).mul_left d)).symm.trans f).dvd)
lemma joinP (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (j : Bool) (N : ℤ)
    (u : P c d m j N) (v : P c d n j N) : P c d (m*n) j N := by
  obtain ⟨a,ua,ub⟩ := u
  obtain ⟨b,va,vb⟩ := v
  obtain ⟨z,e,f⟩ := crt hm hn co a b
  refine ⟨z,joinT c d hm hn co (tm c d e ua) (tm c d f va),?_⟩
  have i := (Int.ModEq.refl N).sub e
  have k := (Int.ModEq.refl N).sub f
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at ub vb ⊢
  · exact joinU ((um i).mp ub) ((um k).mp vb)
  · exact joinT c d hm hn co (tm c d i ub) (tm c d k vb)
lemma up (u : U p a) (k : ℕ) : U (p^k) a := uc.mpr ((uc.mp u).pow_right k)
lemma downU (h : n ∣ m) (u : U m a) : U n a := uc.mpr ((uc.mp u).of_dvd_right h)
lemma downT (h : n ∣ m) (u : T c d m a) : T c d n a := by
  obtain ⟨v,x,y,w,e⟩ := u
  exact ⟨downU h v,x,y,downU h w,e.of_dvd (Int.natCast_dvd_natCast.mpr h)⟩
lemma stepT {k : ℕ} (hk : 0 < k) (u : T c d (p^k) a)
    (z l : ℤ) (hz : (p:ℤ) ∣ z) (hl : U p l)
    (eq : 2*z = (p:ℤ)^k*l) (sq : (p:ℤ)^(k+1) ∣ z^2) :
    T c d (p^(k+1)) a := by
  obtain ⟨ua,x,y,ux,e⟩ := u
  have dp := dvd_pow_self p hk.ne'
  have ub := downU dp ((um e).mpr ua)
  let b := c*x^2+d*y^2
  have co : IsCoprime (l*b) (p:ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hl).mul_left (Int.isCoprime_iff_gcd_eq_one.mpr ub)
  obtain ⟨s,t,hst⟩ := co
  have E : (p:ℤ)^k ∣ a-b := by simpa only [Nat.cast_pow] using e.dvd
  obtain ⟨r,hr⟩ := E
  let v := 1+z*s*r
  have ev : Int.ModEq (p:ℤ) 1 v := by
    rw [Int.modEq_iff_dvd,show v-1=z*s*r by unfold v;ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _
  refine ⟨up (downU dp ua) _,v*x,v*y,up ((um (ev.mul_right x)).mp (by simpa using downU dp ux)) _,?_⟩
  rw [Int.modEq_iff_dvd,Nat.cast_pow]
  obtain ⟨w,hw⟩ := sq
  use t*r-w*s^2*r^2*b
  rw [show c*(v*x)^2+d*(v*y)^2 = v^2*b by unfold b; ring]
  unfold v
  linear_combination hr - s*r*b*eq - (p:ℤ)^k*r*hst - s^2*r^2*b*hw
lemma liftT (hp : p.Prime) (k : ℕ) (u : T c d (if p = 2 then 8 else p) a) :
    T c d (p^k) a := by
  induction k with
  | zero => exact downT c d (by simp) u
  | succ k ih =>
    by_cases h : p = 2
    · subst p
      simp only [ite_true] at u
      by_cases hk : k < 3
      · exact downT c d (show 2^(k+1) ∣ 2^3 from pow_dvd_pow 2 hk) u
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
      apply stepT c d (by omega) ih (2^(2+i)) 1
      · exact dvd_pow_self _ (by omega)
      · unfold U; decide
      · ring
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
    · rw [if_neg h] at u
      by_cases hk : k = 0
      · simpa [hk] using u
      apply stepT c d (by omega) ih ((p:ℤ)^k) 2
      · exact dvd_pow_self _ hk
      · exact uc.mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h)))
      · ring
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
open Polynomial
lemma fieldRep [Fact p.Prime] (odd : p % 2 = 1) (A B D : ZMod p)
    (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) : ∃ x y, x ≠ 0 ∧ B*x^2+D*y^2=A := by
  have f : degree (C B * X^2) = 2 := by simpa using degree_C_mul_X_pow 2 hb
  have g : degree (C D * X^2 - C A) = 2 := by
    have e : degree (C D * X^2) = 2 := by simpa using degree_C_mul_X_pow 2 hd
    rw [degree_sub_C (by rw [e]; norm_num),e]
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic f g (by rw [ZMod.card];exact odd)
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,← add_sub_assoc,sub_eq_zero] at h
  by_cases hx : x = 0
  · subst x
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at h
    have hy : y ≠ 0 := by rintro rfl; simp at h; exact ha h.symm
    have ex : ∃ t : ZMod p, t ≠ 0 ∧ B+D*t^2 ≠ 0 := by
      by_cases e : B+D*1^2 = 0
      · refine ⟨2,h2,fun he => mul_ne_zero h3 hd ?_⟩
        linear_combination he - e
      · exact ⟨1,one_ne_zero,e⟩
    obtain ⟨t,ht,he⟩ := ex
    refine ⟨2*D*t*y/(B+D*t^2),(B-D*t^2)*y/(B+D*t^2),by exact div_ne_zero (by repeat' first | apply mul_ne_zero | assumption) he,?_⟩
    rw [← h]
    field_simp
    ring
  · exact ⟨x,y,hx,h⟩
lemma uz (hp : p.Prime) : U p a ↔ (a : ZMod p) ≠ 0 := by
  rw [uc,Nat.coprime_comm,hp.coprime_iff_not_dvd,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
lemma good (hp : p.Prime) (h : 2 < p) (bad : ¬ (p:ℤ) ∣ 3*c*d) (j : Bool) (N : ℤ) :
    P c d p j N := by
  let : Fact p.Prime := ⟨hp⟩
  have e := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (3*c*d) p).mp bad
  push_cast at e
  obtain ⟨hbc,hd⟩ := mul_ne_zero_iff.mp e
  obtain ⟨h3,hc⟩ := mul_ne_zero_iff.mp hbc
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (uz (a := 2) hp).mp (uc.mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)))
  have all (a : ℤ) (ha : (a:ZMod p) ≠ 0) : T c d p a := by
    obtain ⟨x,y,hx,he⟩ := fieldRep odd a c d ha hc hd h2 h3
    refine ⟨(uz hp).mpr ha,x.val,y.val,(uz hp).mpr (by simpa using hx),?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using he
  have ex : ∃ a : ℤ, (a:ZMod p) ≠ 0 ∧ ((N-a:ℤ):ZMod p) ≠ 0 := by
    by_cases hn : (N:ZMod p) = 1
    · refine ⟨2,by simpa using h2,?_⟩
      push_cast
      rw [hn,show (1:ZMod p)-2 = -1 by ring]
      simp
    · exact ⟨1,by simp,by simpa using sub_ne_zero.mpr hn⟩
  obtain ⟨a,ha,hb⟩ := ex
  exact ⟨a,all a ha,by split; exact all _ hb; exact (uz hp).mpr hb⟩
lemma liftP (hp : p.Prime) (k : ℕ) (j : Bool) (N : ℤ)
    (h : P c d (if p = 2 then 8 else p) j N) : P c d (p^k) j N := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨a,liftT c d hp k ha,?_⟩
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · have dp : p ∣ (if p = 2 then 8 else p) := by
      split
      next e => subst p; decide
      next => exact dvd_refl _
    exact up (downU dp hb) k
  · exact liftT c d hp k hb
end Conjectures.Goldbach.Tp18Admissibility_aux
open Conjectures.Goldbach.Tp18Admissibility_aux
theorem Conjectures.Goldbach.Tp18Admissibility : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    ∀ (j : Bool) (N : ℤ),
      ((∀ m : ℕ, 0 < m → 0 < G m j N) ↔
      (0 < G 8 j N ∧ ∀ p : ℕ, p.Prime → 2 < p → (p : ℤ) ∣ 3*c*d → 0 < G p j N))) := by
  intro c d _ _ _
  dsimp only
  intro j N
  change (∀ m : ℕ, 0 < m → 0 < G c d m j N) ↔
    (0 < G c d 8 j N ∧ ∀ p : ℕ, p.Prime → 2 < p → (p : ℤ) ∣ 3*c*d → 0 < G c d p j N)
  constructor
  · exact fun h => ⟨h 8 (by decide),fun p hp _ _ => h p hp.pos⟩
  rintro ⟨h8,hp⟩ m hm
  apply (gp c d hm j N).mpr
  revert hm
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k pr =>
    intro _
    apply liftP c d pr k
    by_cases e : p = 2
    · rw [if_pos e]
      exact (gp c d (by decide) j N).mp h8
    rw [if_neg e]
    have h : 2 < p := lt_of_le_of_ne pr.two_le (Ne.symm e)
    by_cases bad : (p:ℤ) ∣ 3*c*d
    · exact (gp c d pr.pos j N).mp (hp p pr h bad)
    · exact good c d pr h bad j N
  | coprime a b ha hb co ia ib =>
    intro _
    exact joinP c d (by omega) (by omega) co j N (ia (by omega)) (ib (by omega))
