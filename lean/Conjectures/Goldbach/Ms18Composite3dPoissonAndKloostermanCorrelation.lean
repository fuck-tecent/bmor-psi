import Mathlib
open Finset
noncomputable section
namespace MSxyz
def E (q : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ))
def V (q : ℕ) (n : ℤ) : ℤ := ((n : ZMod q)⁻¹).val
def U (q : ℕ) := (range q).filter (fun x => Nat.Coprime x q)
def S (u v : ℤ) (q : ℕ) := ∑ x ∈ U q, E q (u*x + v*V q x)
def C (q : ℕ) (b i j k : ℤ) :=
  ∑ x ∈ range q, ∑ y ∈ range q, ∑ z ∈ range q,
    E q (b*x*y*z + i*x + j*y + k*z)
lemma ea (q : ℕ) (a b : ℤ) : E q (a+b) = E q a * E q b := by
  unfold E
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring
lemma ec (q : ℕ) (a : ℤ) : starRingEnd ℂ (E q a) = E q (-a) := by
  unfold E
  rw [← Complex.exp_conj]
  simp [map_ofNat]
@[simp] lemma ez (q : ℕ) : E q 0 = 1 := by simp [E]
lemma esc {g : ℕ} (hg : 0 < g) (d : ℕ) (a : ℤ) : E (g*d) (g*a) = E d a := by
  unfold E
  push_cast
  congr 1
  have h : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [← div_div]; field_simp
lemma eo {q : ℕ} (hq : 0 < q) (a : ℤ) : E q a = 1 ↔ (a : ZMod q) = 0 := by
  rw [E, Complex.exp_eq_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n, ?_⟩
    apply Int.cast_injective (α := ℂ)
    apply mul_left_cancel₀ hp
    rw [Int.cast_mul, Int.cast_natCast, (div_eq_iff h).mp hn]
    ring
  · rintro ⟨n,rfl⟩
    use n
    push_cast
    field_simp
lemma ee {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : (a : ZMod q) = b) : E q a = E q b := by
  rw [← sub_add_cancel a b, ea, (eo hq _).mpr (by rw [Int.cast_sub,h,sub_self]), one_mul]
lemma orth {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ z ∈ range q, E q (a*z) = if (a : ZMod q) = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [fun z : ℕ => (eo hq (a*z)).mpr (by simp [h])]
  · let F := fun z : ℕ => E q (a*z)
    have hs : ∑ z ∈ range q, F (z+1) = ∑ z ∈ range q, F z := by
      have t := sum_range_succ' F q
      rw [sum_range_succ] at t
      have e : F q = F 0 := by apply ee hq; simp
      rw [e] at t
      exact (add_right_cancel t).symm
    apply (mul_eq_zero.mp (show (∑ z ∈ range q, E q (a*z)) * (E q a - 1) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr (mt (eo hq a).mp h))
    rw [mul_sub,mul_one,sum_mul,sub_eq_zero,← show ∑ z ∈ range q, F (z+1) = ∑ z ∈ range q, E q (a*z) from hs]
    simp [F,mul_add,ea]
lemma unitB {q : ℕ} {b : ℤ} (hb : Int.gcd b q = 1) : IsUnit (b : ZMod q) := by
  obtain ⟨u,v,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hb
  have t := congrArg (fun i : ℤ => (i : ZMod q)) h
  simp at t
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact t)
lemma vi {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsUnit (a : ZMod q)) :
    (a : ZMod q) * (V q a : ZMod q) = 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  simpa [V] using ZMod.mul_inv_of_unit _ ha
lemma blocks (g d : ℕ) (F : ℕ → ℂ) :
    ∑ x ∈ range (g*d), F x = ∑ x ∈ range d, ∑ t ∈ range g, F (t*d+x) := by
  rw [sum_comm]
  induction g with
  | zero => simp
  | succ g ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
lemma liftSum {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (a j : ℤ) :
    ∑ y ∈ range (g*d), E (g*d) (g*(a*y)+j*y) =
    if (g : ℤ) ∣ j then (g : ℂ) * ∑ y ∈ range d, E d (a*y+(j/g)*y) else 0 := by
  rw [blocks]
  have H (x t : ℕ) :
      E (g*d) (g*(a*↑(t*d+x))+j*↑(t*d+x)) =
      E (g*d) (g*(a*x)+j*x) * E g (j*t) := by
    rw [← esc hd g (j*t), Nat.mul_comm d g, ← ea]
    apply ee (Nat.mul_pos hg hd)
    push_cast
    have hz : (g : ZMod (g*d)) * d = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
    linear_combination (a : ZMod (g*d)) * t * hz
  simp only [H, ← mul_sum, orth hg, ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← esc hg d]
    congr 2
    rw [mul_add,← mul_assoc (g : ℤ) (j / g),Int.mul_ediv_cancel' h]
  · simp
def T (q : ℕ) (a j k : ℤ) :=
  ∑ y ∈ range q, ∑ z ∈ range q, E q (a*y*z+j*y+k*z)
lemma Tswap (q : ℕ) (a j k : ℤ) : T q a j k = T q a k j := by
  unfold T
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  congr 1
  ring
lemma Tlift {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (a j k : ℤ) :
    T (g*d) (g*a) j k =
    if (g : ℤ) ∣ k then
      (g : ℂ) * ∑ y ∈ range (g*d), E (g*d) (j*y) *
        ∑ z ∈ range d, E d (a*y*z+(k/g)*z) else 0 := by
  unfold T
  have H (y z : ℕ) : E (g*d) (g*a*y*z+j*y+k*z) =
      E (g*d) (j*y) * E (g*d) (g*(a*y*z)+k*z) := by rw [← ea]; congr 1; ring
  simp only [H,← mul_sum,liftSum hg hd]
  split_ifs
  · rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  · simp
lemma Tred {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (a j k : ℤ)
    (hj : (g : ℤ) ∣ j) (hk : (g : ℤ) ∣ k) :
    T (g*d) (g*a) j k = (g : ℂ) * (g * T d a (j/g) (k/g)) := by
  rw [Tlift hg hd,ite_eq_left hk]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  unfold T
  rw [sum_comm (s := range d) (t := range d)]
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have H (y : ℕ) : E (g*d) (j*y) * E d (a*y*z+k/g*z) =
      E d (k/g*z) * E (g*d) (g*(a*z*y)+j*y) := by
    rw [ea d,← esc hg d (a*y*z),ea (g*d) _ (j*y)]
    ring_nf
  simp only [H,← mul_sum,liftSum hg hd,ite_eq_left hj]
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← ea]
  congr 1
  ring
lemma Tu {d : ℕ} (hd : 0 < d) (a j k v : ℤ)
    (hv : (a : ZMod d) * v = 1) :
    T d a j k = (d : ℂ) * E d (-(j*k*v)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let r : ZMod d := -(k*v)
  have hr : (a : ZMod d) * r + k = 0 := by
    dsimp [r]
    linear_combination -(k : ZMod d) * hv
  have H (y z : ℕ) : E d (a*y*z+j*y+k*z) = E d (j*y) * E d ((a*y+k)*z) := by
    rw [← ea]; congr 1; ring
  unfold T
  simp only [H,← mul_sum,orth hd]
  rw [sum_eq_single_of_mem r.val (mem_range.mpr r.val_lt)]
  · rw [ite_eq_left (by push_cast; simpa using hr),mul_comm]
    congr 1
    apply ee hd
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [r]
    ring
  · intro y hy hne
    rw [ite_eq_right, mul_zero]
    intro he
    push_cast at he
    apply hne
    have heq : (y : ZMod d) = r := by
      dsimp [r]
      linear_combination (v : ZMod d) * he - (y : ZMod d) * hv
    rw [← heq,ZMod.val_natCast_of_lt (mem_range.mp hy)]
lemma fiber {g d : ℕ} (hg : 0 < g) (F : ℕ → ℂ) :
    ∑ x ∈ range (g*d) with x.gcd (g*d) = g, F x =
    ∑ x ∈ U d, F (g*x) := by
  symm
  apply sum_bij (fun x _ => g*x)
  · intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hx) hg),
      by rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨x,rfl⟩ := show g ∣ y from he ▸ Nat.gcd_dvd_left y (g*d)
    rw [Nat.gcd_mul_left] at he
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr (lt_of_mul_lt_mul_left (mem_range.mp hy) (by omega)),
      Nat.eq_of_mul_eq_mul_left hg (he.trans (mul_one g).symm)⟩,rfl⟩
  · intros; rfl
def G (q : ℕ) (j k : ℤ) := q.divisors.filter (fun g : ℕ => (g : ℤ) ∣ j ∧ (g : ℤ) ∣ k)
lemma part {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (b i j k : ℤ) (hb : IsUnit (b : ZMod d)) :
    ∑ x ∈ U d, E (g*d) (i*(↑(g*x) : ℤ)) * T (g*d) (b*↑(g*x)) j k =
      if (g : ℤ) ∣ j ∧ (g : ℤ) ∣ k then
        (↑(g*d) : ℂ) * (g * S i (-(j/g*(k/g)*V d b)) d) else 0 := by
  split_ifs with h
  · unfold S
    simp only [mul_sum]
    apply sum_congr rfl
    intro x hx
    have ux : IsUnit ((x : ℤ) : ZMod d) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime x d).mpr (mem_filter.mp hx).2
    have hv : ((b*(x : ℤ) : ℤ) : ZMod d) * ((V d b * V d x : ℤ) : ZMod d) = 1 := by
      rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm,vi hd hb,vi hd ux,one_mul]
    rw [Nat.cast_mul,show b*((g : ℤ)*x) = g*(b*x) by ring,
      show i*((g : ℤ)*x) = g*(i*x) by ring,esc hg,Tred hg hd _ _ _ h.1 h.2,Tu hd _ _ _ _ hv,ea]
    rw [show -(j/↑g*(k/↑g)*(V d b*V d x)) = -(j/↑g*(k/↑g)*V d b)*V d x by ring]
    push_cast
    ring
  · apply sum_eq_zero
    intro x _
    rw [Nat.cast_mul,show b*((g : ℤ)*x) = g*(b*x) by ring]
    by_cases hk : (g : ℤ) ∣ k
    · rw [Tswap,Tlift hg hd,ite_eq_right (fun hj => h ⟨hj,hk⟩),mul_zero]
    · rw [Tlift hg hd,ite_eq_right hk,mul_zero]
lemma main {q : ℕ} (hq : 0 < q) (b i j k : ℤ) (hb : Int.gcd b q = 1) :
    C q b i j k = (q : ℂ) * ∑ g ∈ G q j k,
      (g : ℂ) * S i (-(j/g*(k/g)*V (q/g) b)) (q/g) := by
  have hmap : ∀ x ∈ range q, Nat.gcd x q ∈ q.divisors :=
    fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x q,hq.ne'⟩
  have hC : C q b i j k = ∑ x ∈ range q, E q (i*x)*T q (b*x) j k := by
    unfold C T
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [← ea]; congr 1; ring
  rw [hC,← sum_fiberwise_of_maps_to hmap,G,sum_filter,mul_sum]
  apply sum_congr rfl
  intro g hg
  have dv := (Nat.mem_divisors.mp hg).1
  have gp := Nat.pos_of_dvd_of_pos dv hq
  have dp := Nat.div_pos (Nat.le_of_dvd hq dv) gp
  have ub : IsUnit (b : ZMod (q/g)) := by
    simpa using (unitB hb).map (ZMod.castHom (Nat.div_dvd_of_dvd dv) (ZMod (q/g)))
  have t := part gp dp b i j k ub
  have w := fiber (d := q/g) gp (fun x => E q (i*x)*T q (b*x) j k)
  rw [Nat.mul_div_cancel' dv] at t w
  rw [w,t,mul_ite,mul_zero]
def W (q : ℕ) (j k : ℤ) (g x : ℕ) := (g : ℤ)*(j/g*(k/g))*V (q/g) x
def L (q : ℕ) (i j k : ℤ) (g x b : ℕ) :=
  (g : ℂ)*E (q/g) (i*x)*E q (-(W q j k g x * V q b))
lemma expandC {q : ℕ} (hq : 0 < q) (i j k : ℤ) {b : ℕ} (hb : b ∈ U q) :
    C q b i j k = (q : ℂ) * ∑ g ∈ G q j k, ∑ x ∈ U (q/g), L q i j k g x b := by
  have hc : Int.gcd (b : ℤ) q = 1 := by
    simpa [Int.gcd_eq_natAbs] using (mem_filter.mp hb).2.gcd_eq_one
  rw [main hq _ _ _ _ hc]
  congr 1
  apply sum_congr rfl
  intro g hg
  have dv := (Nat.mem_divisors.mp (mem_filter.mp hg).1).1
  have gp := Nat.pos_of_dvd_of_pos dv hq
  have dp := Nat.div_pos (Nat.le_of_dvd hq dv) gp
  let m := ZMod.castHom (Nat.div_dvd_of_dvd dv) (ZMod (q/g))
  have hu : IsUnit ((b : ℤ) : ZMod (q/g)) := by simpa using (unitB hc).map m
  have eq : (V (q/g) b : ZMod (q/g)) = (V q b : ZMod (q/g)) := by
    apply hu.mul_left_cancel
    rw [vi dp hu]
    symm
    simpa using congrArg m (vi hq (unitB hc))
  have hs (a : ℤ) : E q (g*a) = E (q/g) a := by
    simpa only [Nat.mul_div_cancel' dv] using esc gp (q/g) a
  unfold S
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold L W
  rw [ea,← mul_assoc]
  congr 1
  rw [show -(↑g*(j/↑g*(k/↑g))*V (q/g) x*V q b) =
      (g : ℤ)*(-(j/g*(k/g))*V (q/g) x*V q b) by ring,hs]
  apply ee dp
  simp only [Int.cast_mul,Int.cast_neg,eq]
  ring
lemma pair (q : ℕ) (f i j k l m n : ℤ) (g h x y b : ℕ) :
    E q (f*b) * ((q : ℂ)*L q i j k g x b) *
      starRingEnd ℂ ((q : ℂ)*L q l m n h y b) =
    (q : ℂ)^2 * (g*h : ℂ) * (E (q/g) (i*x) * E (q/h) (-(l*y)) *
      E q (f*b + (W q m n h y - W q j k g x)*V q b)) := by
  simp only [L,map_mul,map_natCast,ec,neg_neg]
  rw [show f*b + (W q m n h y - W q j k g x)*V q b =
    f*b + -(W q j k g x * V q b) + W q m n h y * V q b by ring,ea,ea]
  ring
lemma corr {q : ℕ} (hq : 0 < q) (f i j k l m n : ℤ) :
    ∑ b ∈ U q, E q (f*b)*C q b i j k * starRingEnd ℂ (C q b l m n) =
    (q : ℂ)^2 * ∑ g ∈ G q j k, ∑ h ∈ G q m n,
      (g : ℂ)*h * ∑ x ∈ U (q/g), ∑ y ∈ U (q/h),
        E (q/g) (i*x)*E (q/h) (-(l*y))*S f (W q m n h y - W q j k g x) q := by
  trans ∑ b ∈ U q, ∑ g ∈ G q j k, ∑ x ∈ U (q/g), ∑ h ∈ G q m n, ∑ y ∈ U (q/h),
      E q (f*b) * ((q : ℂ)*L q i j k g x b) * starRingEnd ℂ ((q : ℂ)*L q l m n h y b)
  · apply sum_congr rfl
    intro b hb
    rw [expandC hq i j k hb,expandC hq l m n hb]
    simp only [← mul_sum,← map_sum,← sum_mul]
  rw [sum_comm]
  simp only [mul_sum,S]
  apply sum_congr rfl
  intro g _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  rw [pair]
  ring
def F (q : ℕ) (f : ℕ → ℂ) (i : ℤ) := ∑ x ∈ range q, E q (i*x)*f x
lemma pl {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    ∑ i ∈ range q, F q f i * starRingEnd ℂ (F q f i) =
    (q : ℂ) * ∑ x ∈ range q, f x * starRingEnd ℂ (f x) := by
  unfold F
  simp only [map_sum,map_mul, sum_mul,ec]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  have H (i y : ℕ) : E q (i*x) * f x * (E q (-(i*y)) * starRingEnd ℂ (f y)) =
      E q (((x : ℤ)-y)*i) * (f x*starRingEnd ℂ (f y)) := by
    rw [show ((x : ℤ)-y)*i = i*x + -(i*y) by ring,ea]; ring
  simp only [H,← sum_mul,orth hq]
  rw [sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hn
    rw [ite_eq_right,zero_mul]
    intro he
    push_cast at he
    exact hn ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp he).symm |>.eq_of_lt_of_lt
      (mem_range.mp hy) (mem_range.mp hx))
lemma pl3 {q : ℕ} (hq : 0 < q) (b : ℤ) :
    ∑ i ∈ range q, ∑ j ∈ range q, ∑ k ∈ range q, ‖C q b i j k‖^2 = (q : ℝ)^6 := by
  let A := fun x y z : ℕ => E q (b*x*y*z)
  let B := fun x y k => F q (A x y) k
  let D := fun x j k => F q (fun y => B x y k) j
  have H (i j k : ℤ) : C q b i j k = F q (fun x => D x j k) i := by
    unfold C
    simp only [D,B,A,F,mul_sum,← ea]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    congr 1; ring
  have u (x y z : ℕ) : A x y z * starRingEnd ℂ (A x y z) = 1 := by
    simp [A,ec,← ea]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,Complex.ofReal_pow,
    Complex.ofReal_natCast,H]
  rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]; arg 2; ext k; rw [pl hq]
  simp only [← mul_sum]
  conv_lhs => arg 2; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; rw [sum_comm]
  conv_lhs => arg 2; arg 2; ext x; rw [sum_comm]; arg 2; ext k; unfold D; rw [pl hq]
  simp only [← mul_sum]
  conv_lhs => arg 2; arg 2; arg 2; ext x; rw [sum_comm]; arg 2; ext y; unfold B; rw [pl hq]
  simp [u]
  ring
def J (m n x y : ℕ) := (n*x+m*y) % (m*n)
lemma splitR {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (f : ℕ → ℂ) :
    ∑ x ∈ range (m*n), f x = ∑ x ∈ range m, ∑ y ∈ range n, f (J m n x y) := by
  let p := fun a : ℕ × ℕ => J m n a.1 a.2
  let s := range m ×ˢ range n
  have hi : Set.InjOn p s := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    simp [s] at h h'
    change n*x+m*y ≡ n*u+m*v [MOD m*n] at he
    have z (a b c : ℕ) : a*b ≡ a*c [MOD a] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a b)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a c)).symm
    exact Prod.ext ((Nat.ModEq.cancel_left_of_coprime hc
      ((z m y v).add_right_cancel (he.of_dvd (dvd_mul_right m n)))).eq_of_lt_of_lt h.1 h'.1)
      ((Nat.ModEq.cancel_left_of_coprime hc.symm
      ((z n x u).add_left_cancel (he.of_dvd (dvd_mul_left n m)))).eq_of_lt_of_lt h.2 h'.2)
  have hs : s.image p = range (m*n) := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn))
    · simp [card_image_of_injOn hi,s]
  rw [← hs,sum_image hi]
  exact sum_product' _ _ (fun x y => f (J m n x y))
lemma jr (m n x y : ℕ) :
    (J m n x y : ZMod (m*n)) = n*x+m*y := by
  rw [J,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
lemma sep {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b i j k : ℤ) (x y z u v w : ℕ) :
    E (m*n) (b*J m n x u*J m n y v*J m n z w+i*J m n x u+j*J m n y v+k*J m n z w) =
    E m ((n : ℤ)^2*b*x*y*z+i*x+j*y+k*z) * E n ((m : ℤ)^2*b*u*v*w+i*u+j*v+k*w) := by
  rw [← esc hn m, Nat.mul_comm n m,← esc hm n,← ea]
  apply ee (Nat.mul_pos hm hn)
  push_cast
  rw [jr,jr,jr]
  have hz : (m : ZMod (m*n))*n = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  linear_combination (b : ZMod (m*n)) *
    (n*(x*y*w+x*v*z+u*y*z)+m*(u*v*z+u*y*w+x*v*w)) * hz
lemma crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (b i j k : ℤ) :
    C (m*n) b i j k = C m ((n : ℤ)^2*b) i j k * C n ((m : ℤ)^2*b) i j k := by
  unfold C
  simp only [splitR hm hn hc,sep hm hn]
  apply Eq.trans _ (sum_mul _ _ _).symm
  apply sum_congr rfl
  intro x _
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro y _
  conv_lhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro z _
  simp only [mul_sum]
lemma swap1 (q : ℕ) (b i j k : ℤ) : C q b i j k = C q b j i k := by
  unfold C
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  congr 1; ring
lemma swap2 (q : ℕ) (b i j k : ℤ) : C q b i j k = C q b i k j := by
  unfold C
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  congr 1; ring
lemma perm (q : ℕ) (b : ℤ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    C q b (k (σ 0)) (k (σ 1)) (k (σ 2)) = C q b (k 0) (k 1) (k 2) := by
  have a : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have c : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have d : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize σ 0 = x, σ 1 = y, σ 2 = z at *
  have cases3 : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨
      (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨
      (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by decide
  rcases cases3 x y z a c d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · rw [swap2]
  · rw [swap1]
  · rw [swap2,swap1]
  · rw [swap1,swap2]
  · rw [swap1,swap2,swap1]
lemma opt : (∀ (θ a b : ℝ),
  0 ≤ θ → θ < (1 / 4 : ℝ) → 0 ≤ a → 0 ≤ b →
  let obj : ℝ → ℝ := fun s =>
    min ((a - max (s - b) 0) / 4 - s * θ / 2) (((1 / 4 : ℝ) - θ) * s)
  let sstar : ℝ := min (a / (1 - 2 * θ)) ((a + b) / (2 - 2 * θ))
  let zstar : ℝ := ((1 / 4 : ℝ) - θ) * sstar
  0 ≤ sstar ∧
  obj sstar = zstar ∧
  (∀ s : ℝ, 0 ≤ s → obj s ≤ zstar) ∧
  (θ = (7 / 64 : ℝ) →
    sstar = min (32 * (a + b) / 57) (32 * a / 25) ∧
    zstar = min (3 * (a + b) / 38) (9 * a / 50)) ∧
  (θ = 0 → b = 0 → zstar = a / 8)) := by
  intro t a b ht ht' ha hb obj s z
  have hp : 0 < 1 - 2*t := by linarith
  have hq : 0 < 2 - 2*t := by linarith
  have hr : 0 ≤ 1/4 - t := by linarith
  have hs : 0 ≤ s := le_min (div_nonneg ha hp.le) (div_nonneg (by linarith) hq.le)
  have h1 : s*(1-2*t) ≤ a := (le_div_iff₀ hp).mp (min_le_left _ _)
  have h2 : s*(2-2*t) ≤ a+b := (le_div_iff₀ hq).mp (min_le_right _ _)
  refine ⟨hs, min_eq_right ?_, ?_, ?_, ?_⟩
  · rcases max_choice (s-b) 0 with h|h <;> rw [h] <;> linarith
  · intro u _
    rcases le_total u s with h|h
    · exact min_le_of_right_le (mul_le_mul_of_nonneg_left h hr)
    apply min_le_of_left_le
    change _ ≤ (1/4-t)*s
    have hu := mul_le_mul_of_nonneg_right h ht
    rcases min_choice (a/(1-2*t)) ((a+b)/(2-2*t)) with he|he
    · have heq : s*(1-2*t) = a := (eq_div_iff hp.ne').mp he
      linarith [le_max_right (u-b) (0 : ℝ)]
    · have heq : s*(2-2*t) = a+b := (eq_div_iff hq.ne').mp he
      linarith [le_max_left (u-b) (0 : ℝ)]
  · intro he
    dsimp [z,s]
    rw [mul_min_of_nonneg _ _ hr,min_comm (a / _),min_comm ((1/4-t)*_),he]
    constructor <;> congr 1 <;> ring
  · intro he he'
    dsimp [z,s]
    rw [he,he']
    norm_num
    rw [min_eq_right (by linarith)]
    ring
end MSxyz
end
lemma unifyFilter (s : Finset ℕ) (p : ℕ → Prop) [h : DecidablePred p] :
    s.filter p = @Finset.filter ℕ p (fun _ => Classical.propDecidable _) s := by
  congr
theorem Conjectures.Goldbach.Ms18Composite3dPoissonAndKloostermanCorrelation : (letI := Classical.propDecidable;
let e_q : ℕ → ℤ → ℂ := fun q n =>
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ))
let S_kloos : ℤ → ℤ → ℕ → ℂ := fun u v d =>
  ((Finset.range d).filter (fun x => Nat.Coprime x d)).sum (fun x =>
    e_q d (u * (x : ℤ) + v * ((ZMod.val ((x : ZMod d)⁻¹) : ℕ) : ℤ)))
let C_q : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ := fun q b k1 k2 k3 =>
  (Finset.range q).sum (fun x =>
    (Finset.range q).sum (fun y =>
      (Finset.range q).sum (fun z =>
        e_q q (b * (x : ℤ) * (y : ℤ) * (z : ℤ) +
          k1 * (x : ℤ) + k2 * (y : ℤ) + k3 * (z : ℤ)))))
(∀ (u v : ℤ), S_kloos u v 1 = 1) ∧
(∀ (q : ℕ) (b k1 k2 k3 : ℤ),
  1 ≤ q → Int.gcd b q = 1 →
  C_q q b k1 k2 k3 =
    (q : ℂ) *
      ((Nat.divisors q).filter (fun (g : ℕ) => (g : ℤ) ∣ k2 ∧ (g : ℤ) ∣ k3)).sum (fun (g : ℕ) =>
        (g : ℂ) *
          S_kloos k1
            (-((k2 / (g : ℤ)) * (k3 / (g : ℤ)) *
              ((ZMod.val ((b : ZMod (q / g))⁻¹) : ℕ) : ℤ)))
            (q / g))) ∧
(∀ (q : ℕ) (b : ℤ) (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)),
  1 ≤ q →
  C_q q b (k (σ 0)) (k (σ 1)) (k (σ 2)) = C_q q b (k 0) (k 1) (k 2)) ∧
(∀ (q : ℕ) (b : ℤ),
  1 ≤ q →
  (Finset.range q).sum (fun k1 =>
    (Finset.range q).sum (fun k2 =>
      (Finset.range q).sum (fun k3 =>
        ‖C_q q b (k1 : ℤ) (k2 : ℤ) (k3 : ℤ)‖ ^ 2))) = (q : ℝ) ^ 6) ∧
(∀ (q1 q2 : ℕ) (b k1 k2 k3 : ℤ),
  1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 →
  C_q (q1 * q2) b k1 k2 k3 =
    C_q q1 ((q2 : ℤ) ^ 2 * b) k1 k2 k3 * C_q q2 ((q1 : ℤ) ^ 2 * b) k1 k2 k3) ∧
(∀ (q : ℕ) (f k1 k2 k3 k1' k2' k3' : ℤ),
  1 ≤ q →
  ((Finset.range q).filter (fun b => Nat.Coprime b q)).sum (fun b =>
    e_q q (f * (b : ℤ)) * C_q q (b : ℤ) k1 k2 k3 *
      starRingEnd ℂ (C_q q (b : ℤ) k1' k2' k3')) =
  ((q : ℂ) ^ 2) *
    ((Nat.divisors q).filter (fun (g : ℕ) => (g : ℤ) ∣ k2 ∧ (g : ℤ) ∣ k3)).sum (fun (g : ℕ) =>
      ((Nat.divisors q).filter (fun (g' : ℕ) => (g' : ℤ) ∣ k2' ∧ (g' : ℤ) ∣ k3')).sum (fun (g' : ℕ) =>
        (g : ℂ) * (g' : ℂ) *
          ((Finset.range (q / g)).filter (fun x => Nat.Coprime x (q / g))).sum (fun x =>
            ((Finset.range (q / g')).filter (fun y => Nat.Coprime y (q / g'))).sum (fun y =>
              e_q (q / g) (k1 * (x : ℤ)) *
              e_q (q / g') (-(k1' * (y : ℤ))) *
              S_kloos f
                ((g' : ℤ) * ((k2' / (g' : ℤ)) * (k3' / (g' : ℤ))) *
                  ((ZMod.val ((y : ZMod (q / g'))⁻¹) : ℕ) : ℤ) -
                 (g : ℤ) * ((k2 / (g : ℤ)) * (k3 / (g : ℤ))) *
                  ((ZMod.val ((x : ZMod (q / g))⁻¹) : ℕ) : ℤ))
                q))))) ∧
(∀ (θ a b : ℝ),
  0 ≤ θ → θ < (1 / 4 : ℝ) → 0 ≤ a → 0 ≤ b →
  let obj : ℝ → ℝ := fun s =>
    min ((a - max (s - b) 0) / 4 - s * θ / 2) (((1 / 4 : ℝ) - θ) * s)
  let sstar : ℝ := min (a / (1 - 2 * θ)) ((a + b) / (2 - 2 * θ))
  let zstar : ℝ := ((1 / 4 : ℝ) - θ) * sstar
  0 ≤ sstar ∧
  obj sstar = zstar ∧
  (∀ s : ℝ, 0 ≤ s → obj s ≤ zstar) ∧
  (θ = (7 / 64 : ℝ) →
    sstar = min (32 * (a + b) / 57) (32 * a / 25) ∧
    zstar = min (3 * (a + b) / 38) (9 * a / 50)) ∧
  (θ = 0 → b = 0 → zstar = a / 8))) := by
  intro e S₀ C₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, MSxyz.opt⟩
  · intro u v
    simp [S₀,e,Finset.range_one,Subsingleton.elim ((0 : ZMod 1)⁻¹) 0]
  · intro q b i j k hq hb
    have h := MSxyz.main hq b i j k hb
    simp only [MSxyz.S,MSxyz.V,Int.cast_natCast] at h
    simpa only [C₀,S₀,e,MSxyz.C,MSxyz.E,MSxyz.G,MSxyz.U,unifyFilter] using h
  · intro q b k σ _
    exact MSxyz.perm q b k σ
  · intro q b hq
    exact MSxyz.pl3 hq b
  · intro m n b i j k hm hn hc
    exact MSxyz.crt hm hn hc b i j k
  · intro q f i j k l m n hq
    have h := MSxyz.corr hq f i j k l m n
    simp only [MSxyz.S,MSxyz.W,MSxyz.V,Int.cast_natCast] at h
    simpa only [C₀,S₀,e,MSxyz.C,MSxyz.E,MSxyz.G,MSxyz.U,unifyFilter] using h
