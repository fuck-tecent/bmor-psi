import Mathlib
namespace ArcMS
open Finset

lemma rot {d n a b : ℤ} (h : d ∣ n^2+1) (u : d ∣ b*n+a) :
    d ∣ a*n-b := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := u
  exact ⟨n*l-b*k, by linear_combination n*hl-b*hk⟩

lemma bez {d n a b : ℤ} (hd : 0 < d) (h : d ∣ n^2+1) (u : d ∣ b*n+a)
    (v : a^2+b^2=d) : IsCoprime a b ∧ b ∣ ((b*n+a)/d)*a-1 := by
  obtain ⟨l,hl⟩ := rot h u
  have hk := Int.ediv_mul_cancel u
  let k := (b*n+a)/d
  have e : k*a + (-l)*b = 1 := by
    apply mul_right_cancel₀ hd.ne'
    dsimp [k]
    linear_combination a*hk+b*hl+v
  exact ⟨⟨k,-l,e⟩, l, by change k*a-1=b*l; linarith⟩

lemma small {d n : ℕ} (hd : 2 ≤ d) (h : (d : ℤ) ∣ (n : ℤ)^2+1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a^2+b^2=d ∧ (d : ℤ) ∣ b*n+a := by
  let s := d.sqrt
  let f : Fin (s+1) × Fin (s+1) → Fin d := fun p =>
    ⟨(p.2.val*n+p.1.val) % d, Nat.mod_lt _ (by omega)⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [Fintype.card_prod,s] using Nat.lt_succ_sqrt d)
  let a := (x.1.val : ℤ)-y.1.val
  let b := (x.2.val : ℤ)-y.2.val
  have u : (d : ℤ) ∣ b*n+a := by
    have t : (y.2.val*n+y.1.val) ≡ (x.2.val*n+x.1.val) [MOD d] :=
      congrArg Fin.val eq.symm
    have w := Nat.modEq_iff_dvd.mp t
    push_cast at w
    convert w using 1
    dsimp [a,b]
    ring
  have v := rot h u
  have z : (d : ℤ) ∣ a^2+b^2 := by
    convert dvd_sub (dvd_mul_of_dvd_right u a) (dvd_mul_of_dvd_right v b) using 1
    ring
  have lo : 0 < a^2+b^2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => ne (Prod.ext (Fin.ext (by unfold a at ha; omega))
        (Fin.ext (by unfold b at hb; omega)))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  have bound (i j : Fin (s+1)) : ((i.val : ℤ)-j.val)^2 ≤ (d : ℤ) := by
    have hs : (s : ℤ)*s ≤ d := by exact_mod_cast Nat.sqrt_le d
    nlinarith [show (i.val : ℤ)-j.val ≤ s by omega, show -(s : ℤ) ≤ (i.val : ℤ)-j.val by omega,
      mul_nonneg (show 0 ≤ (s : ℤ)-((i.val : ℤ)-j.val) by omega)
        (show 0 ≤ (s : ℤ)+((i.val : ℤ)-j.val) by omega)]
  have ba : a^2 ≤ (d : ℤ) := bound _ _
  have bb : b^2 ≤ (d : ℤ) := bound _ _
  have bad (r : ℤ) (hr : r^2 = d) (w : (d : ℤ) ∣ 2*r) : False := by
    obtain ⟨i,hi⟩ := w
    have t : 2 = r*i := mul_left_cancel₀ (show r ≠ 0 by rintro rfl; norm_num at hr; omega)
      (by rw [← hr] at hi; nlinarith)
    have : (d : ℤ) ∣ 4 := ⟨i^2, by rw [← hr, ← mul_pow, ← t]; norm_num⟩
    have : (d : ℤ) ≤ 4 := Int.le_of_dvd (by decide) this
    have : d = 4 := by
      have : r ≤ -2 ∨ 2 ≤ r := by by_contra! hn; obtain ⟨p,q⟩ := hn; nlinarith
      rcases this with t|t <;> nlinarith
    subst d
    have t' : 4 ∣ n^2+1 := by exact_mod_cast h
    have h4 := Nat.dvd_iff_mod_eq_zero.mp t'
    rw [Nat.add_mod, Nat.pow_mod] at h4
    have hm := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases n % 4 <;> norm_num at h4
  have norm : a^2+b^2=d := by
    obtain ⟨k,hk⟩ := z
    have : k = 1 ∨ k = 2 := by
      have : (d : ℤ) ≥ 2 := by omega
      by_contra! tt
      rcases (show k ≤ 0 ∨ k ≥ 3 by omega) with t|t <;> nlinarith
    rcases this with rfl|rfl
    · simpa using hk
    have aa : a^2=d := by linarith
    have ab : a=b ∨ a= -b := eq_or_eq_neg_of_sq_eq_sq a b (by linarith)
    apply (bad a aa _).elim
    rcases ab with e|e
    · convert dvd_sub u v using 1; rw [e]; ring
    · convert dvd_add u v using 1; rw [e]; ring
  have az : a ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_sub] at v
    exact bad b (by rw [e] at norm; simpa using norm) (dvd_mul_of_dvd_right (dvd_neg.mp v) _)
  have bz : b ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at u
    exact bad a (by rw [e] at norm; simpa using norm) (dvd_mul_of_dvd_right u _)
  rcases lt_or_gt_of_ne az with ha|ha <;> rcases lt_or_gt_of_ne bz with hb|hb
  · exact ⟨-a,-b,by omega,by omega,by simpa using norm,by convert dvd_neg.mpr u using 1; ring⟩
  · exact ⟨b,-a,hb,by omega,by simpa [add_comm] using norm,by convert dvd_neg.mpr v using 1; ring⟩
  · exact ⟨-b,a,by omega,ha,by simpa [add_comm] using norm,by simpa [sub_eq_add_neg] using v⟩
  · exact ⟨a,b,ha,hb,norm,u⟩

lemma canon {d n : ℕ} (hd : 3 ≤ d) (h : (d : ℤ) ∣ (n : ℤ)^2+1) :
    ∃ a b : ℤ, 2 ≤ b ∧ a.natAbs < b.toNat ∧ a^2+b^2=d ∧ (d : ℤ) ∣ b*n+a := by
  obtain ⟨a,b,ha,hb,v,u⟩ := small (by omega : 2 ≤ d) h
  rcases lt_trichotomy a b with t|rfl|t
  · exact ⟨a,b,by omega,by omega,v,u⟩
  · obtain ⟨k,l,e⟩ := (bez (by omega) h u v).1
    have : a ∣ 1 := ⟨k+l,by linarith⟩
    have := Int.le_of_dvd (by decide) this
    nlinarith
  · exact ⟨-b,a,by omega,by omega,by linarith,by simpa [sub_eq_add_neg] using rot h u⟩

lemma unique {d n a b c e : ℤ} (_hd : 0 < d) (h : d ∣ n^2+1)
    (ha : |a| < b) (hc : |c| < e) (v : a^2+b^2=d) (w : c^2+e^2=d)
    (u : d ∣ b*n+a) (t : d ∣ e*n+c) : a=c ∧ b=e := by
  have dv : d ∣ a*c+b*e := by
    convert dvd_sub (dvd_mul_of_dvd_right u c) (dvd_mul_of_dvd_right (rot h t) b) using 1
    ring
  have pos : 0 < a*c+b*e := by
    have z := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha.le hc (abs_nonneg c)
      ((abs_nonneg a).trans_lt ha)
    rw [← abs_mul] at z
    linarith [(abs_lt.mp z).1]
  have m := Int.le_of_dvd pos dv
  exact ⟨by nlinarith [sq_nonneg (b-e)], by nlinarith [sq_nonneg (a-c)]⟩

lemma cop {d a b : ℤ} (v : a^2+b^2=d) (g : IsCoprime a b) : IsCoprime d b := by
  rw [← v,sq b]
  exact (g.symm.pow_right.add_mul_left_right b).symm

lemma nuEq {d n m : ℕ} {a b : ℤ} (hn : n < d) (hm : m < d)
    (g : IsCoprime (d : ℤ) b) (u : (d : ℤ) ∣ b*n+a) (t : (d : ℤ) ∣ b*m+a) : n=m := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hn hm
  apply Nat.modEq_iff_dvd.mpr
  apply g.dvd_of_dvd_mul_left
  convert dvd_sub t u using 1
  ring

lemma inverse {d : ℕ} {a b : ℤ} (hd : 0 < (d : ℤ)) (v : a^2+b^2=d) (g : IsCoprime a b) :
    ∃! n : ℕ, n < d ∧ d ∣ n^2+1 ∧ (d : ℤ) ∣ b*n+a := by
  have c := cop v g
  obtain ⟨r,s,e⟩ := c
  let x := -s*a
  let n := (x % d).toNat
  have en : (n : ℤ) = x % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hn : n < d := by have := Int.emod_lt_of_pos x hd; omega
  have u : (d : ℤ) ∣ b*n+a := by
    rw [en,Int.emod_def]
    refine ⟨r*a-b*(x/d), ?_⟩
    dsimp [x]
    linear_combination -a*e
  refine ⟨n,⟨hn,?_,u⟩,fun m hm => nuEq hm.1 hn (cop v g) hm.2.2 u⟩
  suffices (d : ℤ) ∣ (n : ℤ)^2+1 by exact_mod_cast this
  apply (cop v g).pow_right (n := 2) |>.dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := u
  exact ⟨k*(b*n-a)+1, by linear_combination (b*n-a)*hk+v⟩

lemma total (X : ℕ) (hX : 1 ≤ X) :
    (Finset.Icc 1 X).sum (fun d =>
      ((Finset.range d).filter (fun ν => d ∣ ν ^ 2 + 1)).card) ≤ X := by
  let S := (Icc 1 X).sigma fun d => (range d).filter fun n => d ∣ n^2+1
  let s := (X-1).sqrt
  let U := Icc 1 s
  let V := insert (0,0) (U ×ˢ U)
  have aux (p : Σ _ : ℕ, ℕ) (hp : p ∈ S) :
      ∃ z : ℕ × ℕ, z ∈ V ∧ p.2 < p.1 ∧
        (p.1 = 1 ∧ z = (0,0) ∨ 0 < z.1 ∧ (z.1:ℤ)^2+(z.2:ℤ)^2=p.1 ∧
        IsCoprime (p.1:ℤ) (z.2:ℤ) ∧ (p.1:ℤ) ∣ (z.2:ℤ)*p.2+z.1) := by
    obtain ⟨d,n⟩ := p
    simp only [S,mem_sigma,mem_Icc,mem_filter,mem_range] at hp
    obtain ⟨⟨hd,hx⟩,hn,h⟩ := hp
    by_cases e : d=1
    · exact ⟨(0,0),mem_insert_self ..,hn,Or.inl ⟨e,rfl⟩⟩
    have h' : (d : ℤ) ∣ (n : ℤ)^2+1 := by exact_mod_cast h
    obtain ⟨a,b,ha,hb,v,u⟩ := small (by omega : 2 ≤ d) h'
    have g := cop v (bez (by omega) h' u v).1
    have ma : (a.toNat:ℤ)=a := by omega
    have mb : (b.toNat:ℤ)=b := by omega
    refine ⟨(a.toNat,b.toNat),?_,hn,Or.inr ?_⟩
    · apply mem_insert_of_mem
      have v' : a.toNat*a.toNat+b.toNat*b.toNat=d := by
        exact_mod_cast (show (a.toNat:ℤ)*a.toNat+(b.toNat:ℤ)*b.toNat=d by rw [ma,mb]; nlinarith)
      have aa : 0 < a.toNat*a.toNat := Nat.mul_pos (by omega) (by omega)
      have bb : 0 < b.toNat*b.toNat := Nat.mul_pos (by omega) (by omega)
      simp only [U,mem_product,mem_Icc,s,Nat.le_sqrt]
      omega
    · simp only [ma,mb]
      exact ⟨by omega,v,g,u⟩
  choose! f hf using aux
  have inj : Set.InjOn f ↑S := by
    intro p hp q hq e
    obtain ⟨_,hn,t⟩ := hf p hp
    obtain ⟨_,hm,w⟩ := hf q hq
    rw [← e] at w
    obtain ⟨d,n⟩ := p
    obtain ⟨r,m⟩ := q
    dsimp only at hn hm t w
    rcases t with ⟨a,b⟩|⟨a,b,g,u⟩ <;> rcases w with ⟨c,l⟩|⟨c,l,i,j⟩
    · congr <;> omega
    · rw [b] at c; simp at c
    · rw [l] at a; simp at a
    · have : d=r := by omega
      subst r
      rw [nuEq hn hm g u j]
  rw [← card_sigma]
  refine (card_le_card_of_injOn f (fun p hp => (hf p hp).1) inj).trans ?_
  have vv : V.card ≤ (U ×ˢ U).card+1 := card_insert_le .. 
  simp only [card_product,U,Nat.card_Icc] at vv
  have := Nat.sqrt_le (X-1)
  change s*s ≤ X-1 at this
  simpa using vv.trans (by simpa using (show s*s+1 ≤ X by omega) : (s+1-1)*(s+1-1)+1 ≤ X)

lemma firstPart : (letI := Classical.propDecidable;
((∀ (d ν : ℕ), 3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
    ∃! ab : ℤ × ℕ,
      2 ≤ ab.2 ∧
      ab.1.natAbs < ab.2 ∧
      Nat.Coprime ab.1.natAbs ab.2 ∧
      ab.1 ^ 2 + (ab.2 : ℤ) ^ 2 = (d : ℤ) ∧
      (d : ℤ) ∣ (ab.2 : ℤ) * (ν : ℤ) + ab.1) ∧
  (∀ (d ν : ℕ) (a : ℤ) (b : ℕ),
    3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
    2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
    a ^ 2 + (b : ℤ) ^ 2 = (d : ℤ) →
    (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a →
    let k : ℤ := ((b : ℤ) * (ν : ℤ) + a) / (d : ℤ)
    b ^ 2 < d ∧
    1 ≤ k ∧ k < (b : ℤ) ∧
    (b : ℤ) ∣ k * a - 1 ∧
    ((ν : ℚ) / (d : ℚ) = (k : ℚ) / (b : ℚ) - (a : ℚ) / ((b : ℚ) * (d : ℚ)))) ∧
  (∀ (a : ℤ) (b : ℕ),
    2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
    let d : ℕ := a.natAbs ^ 2 + b ^ 2
    ∃! ν : ℕ, ν < d ∧ d ∣ ν ^ 2 + 1 ∧ (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a) ∧
  (∀ (X : ℕ), 1 ≤ X →
    (Finset.Icc 1 X).sum (fun d =>
      ((Finset.range d).filter (fun ν => d ∣ ν ^ 2 + 1)).card) ≤ X))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d n hd _ h
    have h' : (d:ℤ) ∣ (n:ℤ)^2+1 := by exact_mod_cast h
    obtain ⟨a,b,hb,t,v,u⟩ := canon hd h'
    have g := (bez (by omega) h' u v).1
    have eb : (b.toNat:ℤ)=b := by omega
    refine ⟨(a,b.toNat),⟨by dsimp; omega,t,?_,?_,?_⟩,?_⟩
    · simpa [show b.natAbs=b.toNat by omega] using Int.isCoprime_iff_nat_coprime.mp g
    · simpa only [eb] using v
    · simpa only [eb] using u
    · rintro ⟨c,e⟩ ⟨_,he,_,w,y⟩
      dsimp only at he w y
      obtain ⟨r,s⟩ := unique (by omega) h' (show |c| < (e:ℤ) by rw [abs_lt]; omega)
        (show |a| < b by rw [abs_lt]; omega) w v y u
      exact Prod.ext r (by dsimp; omega)
  · intro d n a b hd hn h hb t g v u k
    have az : a ≠ 0 := by
      rintro rfl
      simp at g
      omega
    have nz : n ≠ 0 := by
      rintro rfl
      simp at h
      omega
    have eq : k*(d:ℤ)=b*n+a := Int.ediv_mul_cancel u
    have hi : (b:ℤ)*n+a < (b:ℤ)*d := by
      nlinarith [show (n:ℤ)+1 ≤ d by omega, show a < (b:ℤ) by omega]
    have lo : 0 < (b:ℤ)*n+a := by
      nlinarith [show (1:ℤ) ≤ n by omega, show -(b:ℤ) < a by omega]
    have dp : (0:ℤ) < d := by omega
    have bp : (0:ℤ) < b := by omega
    refine ⟨?_,?_,?_,(bez dp (by exact_mod_cast h) u v).2,?_⟩
    · exact_mod_cast (show (b:ℤ)^2 < d by linarith [sq_pos_of_ne_zero az])
    · have : 0 < k := by nlinarith
      omega
    · nlinarith
    · have q : (k:ℚ)*d=b*n+a := by exact_mod_cast eq
      field_simp
      linarith
  · intro a b hb _ g d
    apply inverse (b := (b:ℤ)) (a := a)
    · dsimp [d]; positivity
    · dsimp [d]; push_cast; rw [sq_abs]
    · simpa [Int.isCoprime_iff_nat_coprime] using g
  · intro X hx
    convert total X hx using 1
    apply Finset.sum_congr rfl
    intro d _
    congr 2

noncomputable def pt (d n q : ℕ) : ℝ :=
  ((((n : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ)

lemma liftPt {d n q : ℕ} (hd : 0 < d) (g : d.Coprime q) (k : ℤ) :
    ∃ a : ℤ, (d:ℤ) ∣ a-n ∧ (a:ℝ) = q*(pt d n q+k)*d := by
  have : NeZero d := ⟨hd.ne'⟩
  let z := (n : ZMod d) * (q : ZMod d)⁻¹
  refine ⟨q*((z.val:ℤ)+k*d),?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
    dsimp [z]
    rw [mul_left_comm,ZMod.coe_mul_inv_eq_one q g.symm,mul_one,sub_self]
  · change _ = (q:ℝ)*((z.val:ℝ)/d+k)*d
    push_cast
    field_simp

lemma normLift {d n D : ℕ} {a : ℤ} (h : d ∣ n^2+D) (u : (d:ℤ) ∣ a-n) :
    (d:ℤ) ∣ a^2+D := by
  have w : (d:ℤ) ∣ (n:ℤ)^2+D := by exact_mod_cast h
  convert dvd_add w (dvd_mul_of_dvd_left u (a+n)) using 1
  ring

-- Generalization of Ogp12FiWeighted.TypeIArcSpacing to a positive discriminant parameter.
lemma det {d e n m q D : ℕ} (hd : 0 < d) (he : 0 < e) (hD : 0 < D)
    (g : d.Coprime q) (f : e.Coprime q) (hn : n < d) (hm : m < e)
    (h : d ∣ n^2+D) (w : e ∣ m^2+D) (ne : d ≠ e ∨ n ≠ m) (k l : ℤ) :
    (d:ℝ)*e ≤ ((q:ℝ)*((pt d n q+k)-(pt e m q+l))*d*e)^2+D*((d:ℝ)-e)^2 := by
  obtain ⟨a,u,ha⟩ := liftPt (n := n) hd g k
  obtain ⟨b,t,hb⟩ := liftPt (n := m) he f l
  obtain ⟨i,hi⟩ := normLift h u
  obtain ⟨j,hj⟩ := normLift w t
  have dvd : (d:ℤ)*e ∣ (a*e-b*d)^2+D*((d:ℤ)-e)^2 := by
    exact ⟨i*e+j*d-2*(a*b+D),by linear_combination (e:ℤ)^2*hi+(d:ℤ)^2*hj⟩
  have pos : 0 < (a*e-b*d)^2+D*((d:ℤ)-e)^2 := by
    by_cases r : d=e
    · subst e
      have ab : a ≠ b := by
        rintro rfl
        apply ne.resolve_left (by simp)
        apply Nat.ModEq.eq_of_lt_of_lt _ hn hm
        apply Nat.modEq_iff_dvd.mpr
        convert dvd_sub u t using 1
        ring
      rw [← sub_mul]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab)
        (by positivity))) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast r))))
  have res : (d:ℝ)*e ≤ ((a:ℝ)*e-b*d)^2+D*((d:ℝ)-e)^2 := by
    exact_mod_cast Int.le_of_dvd pos dvd
  rw [ha,hb] at res
  convert res using 1
  ring

lemma sqBound {q d e C x y : ℝ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hc : 0 < C)
    (h : d*e ≤ (q*x*d*e)^2+y) (u : (d*e)^2 < C^2*(d*e-y)) :
    1/(C*q) < |x| := by
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ d*e by positivity)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [one_mul,mul_pow (|x| * _),mul_pow |x|,sq_abs]
  linarith only [u,mul_le_mul_of_nonneg_left (show d*e-y ≤ (q*x*d*e)^2 by linarith)
    (sq_nonneg C)]

lemma arcPoly {d e T : ℝ} (ht : 0 < T) (hd : T ≤ d) (he : T ≤ e)
    (ud : d < 2*T) (ue : e < 2*T) :
    (d*e)^2 < (2*T)^2*(d*e-(d-e)^2) := by
  have a : 2*T*|d-e| ≤ d*e := by
    rcases le_total d e with h|h
    · rw [abs_of_nonpos (by linarith : d-e ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ e by linarith)]
    · rw [abs_of_nonneg (by linarith : 0 ≤ d-e)]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ d by linarith)]
  have b : 2*T*|d-e| < (2*T)^2-d*e := by
    rcases le_total d e with h|h
    · rw [abs_of_nonpos (by linarith : d-e ≤ 0)]
      nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ d-e)]
      nlinarith
  have w := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a b (by positivity)
    (mul_pos (ht.trans_le hd) (ht.trans_le he))
  rw [← sq,mul_pow,sq_abs] at w
  linarith

lemma pack {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ) (a b δ : ℝ)
    (hd : 0 < δ) (hab : a ≤ b) (hf : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ < |f i-f j|) :
    (s.card:ℝ)*δ ≤ b-a+δ := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image s f h
      have c := card_erase_add_one hi
      have cr : ((s.erase i).card:ℝ)+1 = s.card := by exact_mod_cast c
      rw [← cr]
      by_cases e : (s.erase i).Nonempty
      · have t (j) (hj : j ∈ s.erase i) : f i+δ ≤ f j ∧ f j ≤ b := by
          obtain ⟨ne,hj⟩ := mem_erase.mp hj
          have r := sep j hj i hi ne
          rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj))] at r
          exact ⟨by linarith,(hf j hj).2⟩
        obtain ⟨j,hj⟩ := e
        have w := ih _ (erase_ssubset hi) _ ((t j hj).1.trans (t j hj).2) t
          (fun x hx y hy => sep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
        linarith [(hf i hi).1]
      · rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      linarith

lemma arcCount {q T : ℕ} (hq : 0 < q) (ht : 0 < T) (x : ℝ) (S : Finset (Σ _ : ℕ, ℕ))
    (hs : ∀ p ∈ S, ((T ≤ p.1 ∧ p.1 < 2*T) ∧ p.1.Coprime q) ∧ p.2 < p.1 ∧
      p.1 ∣ p.2^2+1 ∧ ∃ k : ℤ, x ≤ pt p.1 p.2 q+k ∧
      pt p.1 p.2 q+k ≤ x+1/((q:ℝ)*Real.sqrt T)) :
    (S.card:ℝ) ≤ 9/4*Real.sqrt T+4 := by
  have aux (p) (hp : p ∈ S) := (hs p hp).2.2.2
  choose! k hk using aux
  let f := fun p : Σ _ : ℕ, ℕ => pt p.1 p.2 q + k p
  have t : (0:ℝ) < T := by positivity
  have r : (0:ℝ) < q := by positivity
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/(2*(T:ℝ)*q) < |f i-f j| := by
    rintro ⟨d,n⟩ hi ⟨e,m⟩ hj ne
    obtain ⟨⟨⟨hd,ud⟩,g⟩,hn,h,_⟩ := hs _ hi
    obtain ⟨⟨⟨he,ue⟩,l⟩,hm,w,_⟩ := hs _ hj
    dsimp only at hd ud g hn h he ue l hm w
    have diff : d ≠ e ∨ n ≠ m := by by_contra! z; apply ne; rw [z.1,z.2]
    have b := det (ht.trans_le hd) (ht.trans_le he) (by decide : 0 < 1) g l hn hm h w diff
      (k ⟨d,n⟩) (k ⟨e,m⟩)
    rw [Nat.cast_one,one_mul] at b
    exact sqBound r (Nat.cast_pos.mpr (ht.trans_le hd)) (Nat.cast_pos.mpr (ht.trans_le he)) (by positivity) b
      (arcPoly t (by exact_mod_cast hd) (by exact_mod_cast he)
        (by exact_mod_cast ud) (by exact_mod_cast ue))
  have y := pack S f x _ _ (by positivity : 0 < 1/(2*(T:ℝ)*q))
    (by apply le_add_of_nonneg_right; positivity) hk sep
  have z : (S.card:ℝ) ≤ 2*Real.sqrt T+1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1/(2*(T:ℝ)*q) by positivity)
    refine y.trans_eq ?_
    have sq := Real.sq_sqrt t.le
    field_simp
    nlinarith
  linarith [Real.sqrt_nonneg (T:ℝ)]

lemma arcPart : (letI := Classical.propDecidable;
(∀ (q T : ℕ) (x0 : ℝ),
    1 ≤ q → 1 ≤ T →
    ((((Finset.Ico T (2 * T)).filter (fun d => Nat.Coprime d q)).sum (fun d =>
      ((Finset.range d).filter (fun ν =>
        d ∣ ν ^ 2 + 1 ∧
        ∃ k : ℤ,
          x0 ≤ ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ∧
          ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ≤
            x0 + 1 / ((q : ℝ) * Real.sqrt (T : ℝ)))).card) : ℕ) : ℝ) ≤
      (9 / 4 : ℝ) * Real.sqrt (T : ℝ) + 4)) := by
  intro q T x hq ht
  rw [← card_sigma]
  apply arcCount hq ht x
  intro p hp
  simpa only [pt,mem_sigma,mem_filter,mem_Ico,mem_range] using hp

lemma bucket {T D d e : ℕ} (ht : 0 < T) (hd : T ≤ d) (he : T ≤ e)
    (z : (Nat.sqrt (2 * D) + 1) * (d - T) / T = (Nat.sqrt (2 * D) + 1) * (e - T) / T) :
    2*(D:ℝ)*((d:ℝ)-e)^2 < (T:ℝ)^2 := by
  let s := Nat.sqrt (2*D)+1
  have m (a b : ℕ) (ha : T ≤ a) (hb : T ≤ b)
      (u : s*(a-T)/T = s*(b-T)/T) : (s:ℝ)*((a:ℝ)-b) < T := by
    have w : s*(a-T) < s*(b-T)+T := by
      have x := Nat.mod_add_div (s*(a-T)) T
      rw [u] at x
      have y := Nat.mod_add_div (s*(b-T)) T
      have p := Nat.mod_lt (s*(a-T)) ht
      omega
    have v : (s:ℝ)*↑(a-T) < (s:ℝ)*↑(b-T)+T := by exact_mod_cast w
    rw [Nat.cast_sub ha,Nat.cast_sub hb] at v
    linarith
  have b : |(s:ℝ)*((d:ℝ)-e)| < T := abs_lt.mpr ⟨by linarith [m e d he hd z.symm],m d e hd he z⟩
  have a : 2*(D:ℝ) ≤ (s:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt (2*D)).le
  have v := mul_self_lt_mul_self (abs_nonneg _) b
  rw [← sq,sq_abs,mul_pow,← sq] at v
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (sq_nonneg _)) v

lemma spacing :
  (∀ (D q T d1 d2 ν1 ν2 : ℕ),
    1 ≤ D → 1 ≤ q → 1 ≤ T →
    T ≤ d1 → d1 < 2 * T → T ≤ d2 → d2 < 2 * T →
    Nat.Coprime d1 q → Nat.Coprime d2 q →
    ν1 < d1 → ν2 < d2 →
    d1 ∣ ν1 ^ 2 + D → d2 ∣ ν2 ^ 2 + D →
    (d1 ≠ d2 ∨ ν1 ≠ ν2) →
    (Nat.sqrt (2 * D) + 1) * (d1 - T) / T = (Nat.sqrt (2 * D) + 1) * (d2 - T) / T →
    ∀ k : ℤ,
      1 / (2 * Real.sqrt 2 * (q : ℝ) * (T : ℝ)) <
        |((((ν1 : ZMod d1) * (q : ZMod d1)⁻¹).val : ℕ) : ℝ) / (d1 : ℝ) -
          ((((ν2 : ZMod d2) * (q : ZMod d2)⁻¹).val : ℕ) : ℝ) / (d2 : ℝ) - (k : ℝ)|) := by
  intro D q T d e n m hD hq ht hd ud he ue g l hn hm h w diff z k
  have t : (0:ℝ) < T := by positivity
  have r : (0:ℝ) < q := by positivity
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le ht hd)
  have ep : (0:ℝ) < e := Nat.cast_pos.mpr (lt_of_lt_of_le ht he)
  have b := det (lt_of_lt_of_le ht hd) (lt_of_lt_of_le ht he) hD g l hn hm h w diff 0 k
  rw [Int.cast_zero,add_zero,← sub_sub] at b
  rw [show 2*Real.sqrt 2*(q:ℝ)*T = (2*Real.sqrt 2*T)*q by ring]
  apply sqBound r dp ep (by positivity) b
  have lo : (T:ℝ)^2 ≤ (d:ℝ)*e := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hd he
  have up : (d:ℝ)*e < (2*(T:ℝ))^2 := by
    rw [sq]; exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt ud ue
  have a : (d:ℝ)*e < 2*((d:ℝ)*e-D*((d:ℝ)-e)^2) := by linarith [bucket ht hd he z]
  have v := mul_lt_mul_of_pos_right up (mul_pos dp ep)
  have u := mul_lt_mul_of_pos_left a (show 0 < (2*(T:ℝ))^2 by positivity)
  rw [mul_pow (2*Real.sqrt 2), mul_pow 2 (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith
lemma witnesses (A B : ℤ) (h : A*B-3*(B-A)^2=1) :
    ∃ x y : ℤ, A ∣ x^2+3 ∧ B ∣ y^2+3 ∧ y*A-x*B=1 := by
  refine ⟨3*(B-A),B+3*(B-A),⟨3*B,?_⟩,⟨B+6*(B-A)+3*A,?_⟩,?_⟩
  · linear_combination -3*h
  · linear_combination -3*h
  · linear_combination h

lemma pellPart :
(let pell : ℕ → ℕ × ℕ := fun j =>
   Nat.rec (1, 0) (fun _ p => (469 * p.1 + 1080 * p.2, 360 * p.1 + 829 * p.2)) j
 ∀ j : ℕ, 1 ≤ j →
   let d : ℕ := (pell j).1
   let c : ℕ := (pell j).2
   let D0 : ℕ := d ^ 2 + 3 * c ^ 2
   let D1 : ℕ := (c + d) ^ 2 + 3 * c ^ 2
   ((d : ℤ) ^ 2 + (c : ℤ) * (d : ℤ) - 3 * (c : ℤ) ^ 2 = 1) ∧
   (D0 < D1 ∧ D1 < 2 * D0) ∧
   Nat.Coprime (D0 * D1) 6 ∧
   (D0 < (pell (j + 1)).1 ^ 2 + 3 * (pell (j + 1)).2 ^ 2) ∧
   (∃ N0 N1 : ℤ,
     (D0 : ℤ) ∣ N0 ^ 2 + 3 ∧
     (D1 : ℤ) ∣ N1 ^ 2 + 3 ∧
     N1 * (D0 : ℤ) - N0 * (D1 : ℤ) = 1)) := by
  intro p j hj
  have inv (i : ℕ) : ((p i).1:ℤ)^2+(p i).2*(p i).1-3*((p i).2:ℤ)^2=1 ∧
      (p i).1 % 6 = 1 ∧ (p i).2 % 6 = 0 ∧ 0 < (p i).1 ∧ (0 < i → 0 < (p i).2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      obtain ⟨e,f,g,l,_⟩ := ih
      rw [show p (i+1) = (469*(p i).1+1080*(p i).2,360*(p i).1+829*(p i).2) by rfl]
      dsimp only
      push_cast
      exact ⟨by linear_combination e,by omega,by omega,by omega,by omega⟩
  obtain ⟨e,f,g,l,t⟩ := inv j
  have u := t hj
  dsimp only
  refine ⟨e,⟨by nlinarith, by nlinarith [Nat.le_add_of_sub_le (show (p j).1 - (p j).2 ≤ (p j).1 by omega), two_mul_le_add_sq (p j).1 (p j).2]⟩,?_,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    have a : (p j).1 ≡ 1 [MOD 6] := f
    have b : (p j).2 ≡ 0 [MOD 6] := g
    have m := (Nat.ModEq.refl (n := 6) 3).mul (b.pow 2)
    have z := ((a.pow 2).add m).mul (((b.add a).pow 2).add m)
    unfold Nat.ModEq at z
    rw [z]
    decide
  · rw [show p (j+1) = (469*(p j).1+1080*(p j).2,360*(p j).1+829*(p j).2) by rfl]
    dsimp only
    nlinarith
  · apply witnesses
    push_cast
    linear_combination ((p j).1^2+((p j).2:ℤ)*(p j).1-3*((p j).2:ℤ)^2+1)*e
end ArcMS

theorem Conjectures.Goldbach.Ms12Type1ShortArcRootSpacingAndD3PellObstruction : (letI := Classical.propDecidable;
((∀ (d ν : ℕ), 3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
    ∃! ab : ℤ × ℕ,
      2 ≤ ab.2 ∧
      ab.1.natAbs < ab.2 ∧
      Nat.Coprime ab.1.natAbs ab.2 ∧
      ab.1 ^ 2 + (ab.2 : ℤ) ^ 2 = (d : ℤ) ∧
      (d : ℤ) ∣ (ab.2 : ℤ) * (ν : ℤ) + ab.1) ∧
  (∀ (d ν : ℕ) (a : ℤ) (b : ℕ),
    3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
    2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
    a ^ 2 + (b : ℤ) ^ 2 = (d : ℤ) →
    (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a →
    let k : ℤ := ((b : ℤ) * (ν : ℤ) + a) / (d : ℤ)
    b ^ 2 < d ∧
    1 ≤ k ∧ k < (b : ℤ) ∧
    (b : ℤ) ∣ k * a - 1 ∧
    ((ν : ℚ) / (d : ℚ) = (k : ℚ) / (b : ℚ) - (a : ℚ) / ((b : ℚ) * (d : ℚ)))) ∧
  (∀ (a : ℤ) (b : ℕ),
    2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
    let d : ℕ := a.natAbs ^ 2 + b ^ 2
    ∃! ν : ℕ, ν < d ∧ d ∣ ν ^ 2 + 1 ∧ (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a) ∧
  (∀ (X : ℕ), 1 ≤ X →
    (Finset.Icc 1 X).sum (fun d =>
      ((Finset.range d).filter (fun ν => d ∣ ν ^ 2 + 1)).card) ≤ X)) ∧
((∀ (q T : ℕ) (x0 : ℝ),
    1 ≤ q → 1 ≤ T →
    ((((Finset.Ico T (2 * T)).filter (fun d => Nat.Coprime d q)).sum (fun d =>
      ((Finset.range d).filter (fun ν =>
        d ∣ ν ^ 2 + 1 ∧
        ∃ k : ℤ,
          x0 ≤ ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ∧
          ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ≤
            x0 + 1 / ((q : ℝ) * Real.sqrt (T : ℝ)))).card) : ℕ) : ℝ) ≤
      (9 / 4 : ℝ) * Real.sqrt (T : ℝ) + 4) ∧
  (∀ (D q T d1 d2 ν1 ν2 : ℕ),
    1 ≤ D → 1 ≤ q → 1 ≤ T →
    T ≤ d1 → d1 < 2 * T → T ≤ d2 → d2 < 2 * T →
    Nat.Coprime d1 q → Nat.Coprime d2 q →
    ν1 < d1 → ν2 < d2 →
    d1 ∣ ν1 ^ 2 + D → d2 ∣ ν2 ^ 2 + D →
    (d1 ≠ d2 ∨ ν1 ≠ ν2) →
    (Nat.sqrt (2 * D) + 1) * (d1 - T) / T = (Nat.sqrt (2 * D) + 1) * (d2 - T) / T →
    ∀ k : ℤ,
      1 / (2 * Real.sqrt 2 * (q : ℝ) * (T : ℝ)) <
        |((((ν1 : ZMod d1) * (q : ZMod d1)⁻¹).val : ℕ) : ℝ) / (d1 : ℝ) -
          ((((ν2 : ZMod d2) * (q : ZMod d2)⁻¹).val : ℕ) : ℝ) / (d2 : ℝ) - (k : ℝ)|)) ∧
(let pell : ℕ → ℕ × ℕ := fun j =>
   Nat.rec (1, 0) (fun _ p => (469 * p.1 + 1080 * p.2, 360 * p.1 + 829 * p.2)) j
 ∀ j : ℕ, 1 ≤ j →
   let d : ℕ := (pell j).1
   let c : ℕ := (pell j).2
   let D0 : ℕ := d ^ 2 + 3 * c ^ 2
   let D1 : ℕ := (c + d) ^ 2 + 3 * c ^ 2
   ((d : ℤ) ^ 2 + (c : ℤ) * (d : ℤ) - 3 * (c : ℤ) ^ 2 = 1) ∧
   (D0 < D1 ∧ D1 < 2 * D0) ∧
   Nat.Coprime (D0 * D1) 6 ∧
   (D0 < (pell (j + 1)).1 ^ 2 + 3 * (pell (j + 1)).2 ^ 2) ∧
   (∃ N0 N1 : ℤ,
     (D0 : ℤ) ∣ N0 ^ 2 + 3 ∧
     (D1 : ℤ) ∣ N1 ^ 2 + 3 ∧
     N1 * (D0 : ℤ) - N0 * (D1 : ℤ) = 1))) := by
  exact ⟨ArcMS.firstPart, ⟨ArcMS.arcPart, ArcMS.spacing⟩, ArcMS.pellPart⟩
