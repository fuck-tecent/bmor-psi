import Conjectures.Goldbach.Anon16Fermat7p5.Part8Coleman
import Conjectures.Goldbach.Anon16Fermat7p5.Part4Mumford

/- The local argument of Part8Coleman at a place of residue characteristic
thirteen. For the D4 curve the known point reduces to (1,0) at this place.
Use the subring of K defined by this embedding to test principal divisors
without extending the coefficient field in the coordinate algebra. -/
noncomputable section
namespace Fermat75.Disc13
instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {ι : K →+* ℚ_[13]}

def R (ι : K →+* ℚ_[13]) : Subring K := (PadicInt.subring 13).comap ι

def incl : (R ι) →+* ℤ_[13] where
  toFun x := ⟨ι x,x.2⟩
  map_zero' := Subtype.ext (map_zero ι)
  map_one' := Subtype.ext (map_one ι)
  map_add' _ _ := Subtype.ext (map_add ι _ _)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)

def red (ι : K →+* ℚ_[13]) : (R ι) →+* ZMod 13 := PadicInt.toZMod.comp incl

def q : K := 13

theorem q_mem : q ∈ (R ι) := by simp [q]

theorem q_ne : q ≠ 0 := by norm_num [q]

def Q (ι : K →+* ℚ_[13]) : (R ι) := ⟨q,q_mem⟩

theorem Q_ne : (Q ι) ≠ 0 := fun h => q_ne (congrArg Subtype.val h)

theorem rQ : red ι (Q ι) = 0 := by
  rw [show (Q ι) = 13 from rfl,map_ofNat]; decide

theorem red_dvd (x : (R ι)) : (red ι) x = 0 ↔ (Q ι) ∣ x := by
  constructor
  · intro h
    change PadicInt.toZMod (incl x) = 0 at h
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h
    obtain ⟨a,ha⟩ := h
    have he : ι (x.val/q) = a := by
      rw [map_div₀,div_eq_iff (map_ne_zero ι |>.mpr q_ne),mul_comm]
      change ((incl x:ℤ_[13]):ℚ_[13]) = _
      rw [ha,PadicInt.coe_mul,PadicInt.coe_natCast,q,map_ofNat]
      norm_num
    have hm : x.val/q ∈ (R ι) := by
      change ‖ι (x.val/q)‖ ≤ 1
      rw [he]
      exact a.2
    exact ⟨⟨_,hm⟩,Subtype.ext (mul_div_cancel₀ x.val q_ne).symm⟩
  · rintro ⟨a,rfl⟩
    rw [map_mul,rQ,zero_mul]

def Disc (ι : K →+* ℚ_[13]) (x : K) : Prop := ∃ a ∈ (R ι), x = q*a

theorem disc_iff {x : K} : Disc ι x ↔ ∃ a ∈ (R ι), x = q*a := Iff.rfl

theorem disc_mem {x : K} (h : Disc ι x) : x ∈ (R ι) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact (R ι).mul_mem q_mem ha

theorem disc_neg {x : K} (h : Disc ι x) : Disc ι (-x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨-a,(R ι).neg_mem ha,(mul_neg ..).symm⟩

theorem red_zero (x : (R ι)) : (red ι) x = 0 ↔ Disc ι x.val := by
  rw [red_dvd]
  exact ⟨fun ⟨a,h⟩ => ⟨_,a.2,congrArg Subtype.val h⟩,
    fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,Subtype.ext e⟩⟩

theorem disc_of {x : K} {a : ℤ_[13]} (he : ι x = a)
    (ha : PadicInt.toZMod a = 0) : Disc ι x := by
  have hm : x ∈ (R ι) := by
    change ‖ι x‖ ≤ 1
    rw [he]
    exact a.2
  apply (red_zero ⟨x,hm⟩).mp
  change PadicInt.toZMod (incl ⟨x,hm⟩) = 0
  rw [show incl ⟨x,hm⟩ = a from Subtype.ext he,ha]

theorem clear (ι : K →+* ℚ_[13]) (x : K) : ∃ n : ℕ, q^n * x ∈ (R ι) := by
  by_cases h : ι x = 0
  · exact ⟨0,by change ‖ι (q^0*x)‖ ≤ 1; simp [h]⟩
  have hx := norm_pos_iff.mpr h
  have hq : ‖ι q‖ < 1 := by simpa [q,map_ofNat] using (Padic.norm_p_lt_one (p := 13))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hx) hq
  refine ⟨n,?_⟩
  change ‖ι (q^n*x)‖ ≤ 1
  rw [map_mul,map_pow,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right hn.le hx.le).trans (by rw [inv_mul_cancel₀ hx.ne'])

theorem bounded {x : (R ι)} (hx : x ≠ 0) : ∃ n : ℕ, ¬ (Q ι)^n ∣ x := by
  have hne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hq : ‖ι q‖ < 1 := by simpa [q,map_ofNat] using (Padic.norm_p_lt_one (p := 13))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ((map_ne_zero ι).mpr hne)) hq
  refine ⟨n,?_⟩
  rintro ⟨b,he⟩
  have he' : x.val = q^n*b.val := congrArg Subtype.val he
  rw [he',map_mul,map_pow,norm_mul,norm_pow] at hn
  exact (not_lt.mpr (mul_le_of_le_one_right (by positivity) (show ‖ι b.val‖ ≤ 1 from b.2))) hn

theorem strip {x : K} (n : ℕ) (hx : q^n*x ∈ (R ι)) (h : ∀ y : (R ι), y.val = q^n*x → (red ι) y = 0 ∨ n = 0) :
    n = 0 ∨ q^(n-1)*x ∈ (R ι) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    obtain ⟨a,ha,he⟩ := disc_iff.mp ((red_zero _).mp ((h ⟨_,hx⟩ rfl).resolve_right (by omega)))
    change q^(n+1)*x = q*a at he
    rw [pow_succ',mul_assoc,mul_right_inj' q_ne] at he
    exact Or.inr (he.symm ▸ ha)

theorem pair_order {x y : (R ι)} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ r : ℕ, ∃ a b : (R ι), x = (Q ι)^r*a ∧ y = (Q ι)^r*b ∧ ((red ι) a ≠ 0 ∨ (red ι) b ≠ 0) := by
  classical
  have he : ∃ n : ℕ, ¬ ((Q ι)^n ∣ x ∧ (Q ι)^n ∣ y) := by
    rcases h with h|h
    · obtain ⟨n,hn⟩ := bounded h
      exact ⟨n,hn ∘ And.left⟩
    · obtain ⟨n,hn⟩ := bounded h
      exact ⟨n,hn ∘ And.right⟩
  let n := Nat.find he
  have hn : ¬ ((Q ι)^n ∣ x ∧ (Q ι)^n ∣ y) := Nat.find_spec he
  have h0 : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by simp [e]))
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := not_not.mp (Nat.find_min he (show n-1 < n by omega))
  refine ⟨n-1,a,b,ha,hb,?_⟩
  by_contra! hp
  apply hn
  rw [ha,hb,show (Q ι)^n = (Q ι)^(n-1)*(Q ι) by rw [← pow_succ,Nat.sub_add_cancel h0]]
  exact ⟨mul_dvd_mul_left _ ((red_dvd a).mp hp.1),mul_dvd_mul_left _ ((red_dvd b).mp hp.2)⟩

theorem fifth_integral {x : K} (hx : x^5 ∈ (R ι)) : x ∈ (R ι) := by
  obtain ⟨n,hn⟩ := clear ι x
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    apply (strip (n+1) hn ?_).resolve_left (by omega)
    intro y hy
    left
    have h5 : y^5 = (Q ι)^((n+1)*5) * (⟨_,hx⟩ : (R ι)) := by
      apply Subtype.ext
      change y.val^5 = q^((n+1)*5) * x^5
      rw [hy,mul_pow,pow_mul]
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    simpa [rQ,pow_eq_zero_iff] using congrArg (red ι) h5

theorem invert {x : (R ι)} (hx : (red ι) x ≠ 0) : x.val⁻¹ ∈ (R ι) := by
  obtain ⟨n,hn⟩ := clear ι x.val⁻¹
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    apply (strip (n+1) hn ?_).resolve_left (by omega)
    intro y hy
    left
    have he : y*x = (Q ι)^(n+1) := by
      have h0 : x.val ≠ 0 := fun h => hx (by rw [show x = 0 from Subtype.ext h,map_zero])
      apply Subtype.ext
      change y.val*x.val = q^(n+1)
      rw [hy,inv_mul_cancel_right₀ h0]
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    simpa [rQ,hx,mul_eq_zero] using congrArg (red ι) he

open Polynomial

theorem pclear (P : K[X]) :
    ∃ n : ℕ, ∃ A : (R ι)[X], A.map (R ι).subtype = C (q^n)*P := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨i,A,hA⟩ := ha
    obtain ⟨j,B,hB⟩ := hb
    refine ⟨i+j,C ((Q ι)^j)*A+C ((Q ι)^i)*B,?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,map_pow,hA,hB,
      show (R ι).subtype (Q ι) = q from rfl,pow_add,map_mul]
    ring
  | monomial n a =>
    obtain ⟨i,hi⟩ := clear ι a
    refine ⟨i,monomial n ⟨_,hi⟩,?_⟩
    rw [map_monomial,C_mul_monomial]
    rfl

theorem poly_strip {P : (R ι)[X]} (h : P.map (red ι) = 0) : ∃ A : (R ι)[X], P = C (Q ι) * A := by
  rw [← dvd_def]
  rw [C_dvd_iff_dvd_coeff]
  intro n
  rw [← red_dvd,← coeff_map,h,coeff_zero]

theorem reduce_zero {F : Type} [Field F] {p a b : F[X]} (hp : p.natDegree = 5)
    (h : a^2 - p*b^2 = 0) : a = 0 ∧ b = 0 := by
  rw [sub_eq_zero] at h
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  have h0 : p ≠ 0 := by intro h; simp [h] at hp
  have hd := congrArg natDegree h
  rw [natDegree_mul h0 (pow_ne_zero _ hb),natDegree_pow,natDegree_pow,hp] at hd
  omega

/- A denominator of positive order would produce a nonzero solution of
a² = p b² over the residue field, impossible by parity of degrees. -/
set_option maxHeartbeats 600000 in
theorem integral_pair {p D : (R ι)[X]} {a b : K[X]} (hp : (p.map (red ι)).natDegree = 5)
    (he : a^2 - p.map (R ι).subtype * b^2 = D.map (R ι).subtype) :
    ∃ A B : (R ι)[X], A.map (R ι).subtype = a ∧ B.map (R ι).subtype = b ∧ A^2-p*B^2 = D := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨i,U,hU⟩ := pclear (ι := ι) a
  obtain ⟨j,V,hV⟩ := pclear (ι := ι) b
  have hex : ∃ n : ℕ, ∃ A B : (R ι)[X], A.map (R ι).subtype = C (q^n)*a ∧ B.map (R ι).subtype = C (q^n)*b :=
    ⟨i+j,C ((Q ι)^j)*U,C ((Q ι)^i)*V,by simp [hU,show (R ι).subtype (Q ι) = q from rfl,pow_add]; ring,
      by simp [hV,show (R ι).subtype (Q ι) = q from rfl,pow_add]; ring⟩
  obtain ⟨n,hn⟩ := hex
  have step (k : ℕ) (A B : (R ι)[X]) (hA : A.map (R ι).subtype = C (q^k)*a) (hB : B.map (R ι).subtype = C (q^k)*b) :
      A^2-p*B^2 = (C ((Q ι)^k) : (R ι)[X])^2 * D := by
      apply Polynomial.map_injective (R ι).subtype Subtype.val_injective
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,
        hA,hB,map_pow,show (R ι).subtype (Q ι) = q from rfl,← he]
      ring
  induction n with
  | zero =>
    obtain ⟨A,B,hA,hB⟩ := hn
    have hr := step _ A B hA hB
    exact ⟨A,B,by simpa using hA,by simpa using hB,by simpa using hr⟩
  | succ n ih =>
      obtain ⟨A,B,hA,hB⟩ := hn
      have hr := step _ A B hA hB
      apply ih
      have hm := congrArg (Polynomial.map (red ι)) hr
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,
        map_pow,rQ,zero_pow (Nat.succ_ne_zero _),map_zero,zero_mul] at hm
      obtain ⟨ha,hb⟩ := reduce_zero (a := A.map (red ι)) (b := B.map (red ι)) hp hm
      obtain ⟨A',rfl⟩ := poly_strip ha
      obtain ⟨B',rfl⟩ := poly_strip hb
      simp only [Polynomial.map_mul,Polynomial.map_C,show (R ι).subtype (Q ι) = q from rfl,
        pow_succ' q,map_mul,mul_assoc,mul_right_inj' (mt C_eq_zero.mp q_ne)] at hA hB
      exact ⟨A',B',hA,hB⟩

end Fermat75.Disc13
end

noncomputable section
namespace Fermat75.Disc13
variable {ι : K →+* ℚ_[13]}
open Polynomial

abbrev k₁₃ := ZMod 13

def T : k₁₃[X] := X-1
def E : k₁₃[X] := -(X^4+X^3+X^2+X+1)
def P : k₁₃[X] := 1-X^5

theorem P_eq : P = T*E := by unfold P T E; ring
theorem P_deg : P.natDegree = 5 := by
  unfold P
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]

theorem Tdeg : T.natDegree = 1 := by simpa [T] using natDegree_X_sub_C (1:k₁₃)
theorem Tne : T ≠ 0 := by simpa [T] using X_sub_C_ne_zero (1:k₁₃)

theorem cop : IsCoprime T E := by
  rw [show T = X-C 1 by simp [T]]
  apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  rw [dvd_iff_isRoot,IsRoot.def]
  simp [E]
  decide

theorem low {a b D p : (R ι)[X]} {M : ℕ} (hp : p.natDegree = 5) (hD : D.natDegree = M)
    (he : a^2-p*b^2 = D^2) :
    b = 0 ∨ b.natDegree+2 < M := by
  by_cases hb : b = 0
  · exact Or.inl hb
  right
  have h0 : p ≠ 0 := by intro h; simp [h] at hp
  have h := congrArg natDegree he
  rw [natDegree_pow D] at h
  have he' : (p*b^2).natDegree = 5 + 2*b.natDegree := by
    rw [natDegree_mul h0 (pow_ne_zero _ hb),hp,natDegree_pow]
  have := natDegree_pow a 2
  rcases lt_trichotomy (a^2).natDegree (p*b^2).natDegree with hlt|heq|hgt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt] at h
    omega
  · omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hgt] at h
    omega

theorem bzero {b : (R ι)[X]} {M : ℕ} (hl : b = 0 ∨ b.natDegree+2 < M)
    (h : T^M*T^(M-2) ∣ b.map (red ι) * P^M) : b.map (red ι) = 0 := by
  rw [P_eq,mul_pow,mul_left_comm, mul_dvd_mul_iff_left (pow_ne_zero _ Tne)] at h
  have hd := cop.pow.dvd_of_dvd_mul_right h
  rcases hl with rfl|hl
  · simp
  by_contra hn
  have hh := natDegree_le_of_dvd hd hn
  rw [natDegree_pow,Tdeg] at hh
  have hle := natDegree_map_le (f := (red ι)) (p := b)
  omega

theorem strip_div {a b D A B : (R ι)[X]} {s M : ℕ} (hd : D.Monic)
    (hr : D.map (red ι) = T^M) (hA : A.map (red ι) = P^M)
    (hl : b = 0 ∨ b.natDegree+2 < M)
    (h : D^2 ∣ a*(C ((Q ι)^(s+1))*B)-b*A) :
    b.map (red ι) = 0 ∧ ∃ b' : (R ι)[X], (b' = 0 ∨ b'.natDegree+2 < M) ∧
      D^2 ∣ a*(C ((Q ι)^s)*B)-b'*A := by
  have hm := Polynomial.map_dvd (red ι) h
  simp [hr,hA,rQ] at hm
  have hz : b.map (red ι) = 0 := by
    apply bzero hl
    apply dvd_trans _ hm
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
  refine ⟨hz,?_⟩
  obtain ⟨c,rfl⟩ := poly_strip hz
  have nq : (C (Q ι):(R ι)[X]) ≠ 0 := mt C_eq_zero.mp Q_ne
  refine ⟨c,?_,?_⟩
  · rw [mul_eq_zero,or_iff_right nq,natDegree_C_mul Q_ne] at hl
    exact hl
  have eq : a*(C ((Q ι)^(s+1))*B)-C (Q ι)*c*A = C (Q ι)*(a*(C ((Q ι)^s)*B)-c*A) := by
    rw [pow_succ,map_mul]
    ring
  rw [eq,← Polynomial.map_dvd_map (R ι).subtype Subtype.val_injective (hd.pow 2),
    Polynomial.map_mul,Polynomial.map_C] at h
  rw [← Polynomial.map_dvd_map (R ι).subtype Subtype.val_injective (hd.pow 2)]
  exact (((isUnit_iff_ne_zero.mpr q_ne).map C).dvd_mul_left).mp h

/-- Strip the common power of q one factor at a time. At the last step
the degree bound forces the entire reduction of the odd coordinate of
the generator to vanish. -/
theorem pole {a b D A B p : (R ι)[X]} {s M : ℕ} (hd : D.Monic)
    (hr : D.map (red ι) = T^M) (hA : A.map (red ι) = P^M) (hp : p.natDegree = 5)
    (hn : a^2-p*b^2 = D^2) (h : D^2 ∣ a*(C ((Q ι)^(s+1))*B)-b*A)
    (hB : T^(M-2) ∣ B.map (red ι)) : T^M ∣ B.map (red ι) := by
  have hdeg : D.natDegree = M := by rw [← hd.natDegree_map (red ι),hr,natDegree_pow,Tdeg,mul_one]
  obtain ⟨hz,c,hc,he⟩ := strip_div hd hr hA (low hp hdeg hn) h
  have ha := congrArg (Polynomial.map (red ι)) hn
  simp [hr,hz] at ha
  have ha' := sq_eq_sq_iff_eq_or_eq_neg.mp ha
  clear h hn hz
  induction s generalizing c with
  | succ s ih =>
    obtain ⟨_,d,hd',he'⟩ := strip_div hd hr hA hc he
    exact ih d hd' he'
  | zero =>
    have hm := Polynomial.map_dvd (red ι) he
    simp only [Polynomial.map_sub,Polynomial.map_mul,hr,hA,
      pow_zero,map_one,one_mul,sq] at hm
    have hz : c.map (red ι) = 0 := by
      apply bzero hc
      have hu : T^M*T^(M-2) ∣ a.map (red ι) * B.map (red ι) :=
        mul_dvd_mul (ha'.elim (fun e => dvd_of_eq e.symm) (fun e => by rw [e]; simp)) hB
      have hd' : T^M*T^(M-2) ∣ T^M*T^M :=
        mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
      simpa using dvd_sub hu (hd'.trans hm)
    rw [hz,zero_mul,sub_zero] at hm
    rcases ha' with heq|heq <;> rw [heq] at hm
    · exact (mul_dvd_mul_iff_left (pow_ne_zero _ Tne)).mp hm
    · rw [neg_mul,dvd_neg] at hm
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ Tne)).mp hm

theorem pole_contra {M : ℕ} (hM : 2 ≤ M) {u v : k₁₃} (h : u ≠ 0 ∨ v ≠ 0)
    (hd : T^M ∣ P^(M-2)*(C u*P+C v)) : False := by
  rw [P_eq,mul_pow,mul_assoc] at hd
  conv_lhs at hd => rw [show M = M-2+2 by omega,pow_add]
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ Tne)] at hd
  have he : T^2 ∣ C u*(T*E)+C v := cop.pow.dvd_of_dvd_mul_left hd
  have ht : T ∣ C v := by
    have ht' := dvd_trans (dvd_pow_self T (by decide : 2 ≠ 0)) he
    simpa using dvd_sub ht' (dvd_mul_of_dvd_right (dvd_mul_right T E) (C u))
  have zero (x : k₁₃) (hx : T ∣ C x) : x = 0 := by
    rw [show T = X-C 1 by simp [T],dvd_iff_isRoot,IsRoot.def,eval_C] at hx
    exact hx
  have hv := zero _ ht
  rw [hv,map_zero,add_zero,mul_left_comm,sq,mul_dvd_mul_iff_left Tne] at he
  exact h.elim (fun hn => hn (zero _ (cop.dvd_of_dvd_mul_right he))) (fun hn => hn hv)

end Fermat75.Disc13
end

noncomputable section
namespace Fermat75.Disc13
variable {ι : K →+* ℚ_[13]}
open Polynomial

def revProd (u v : (R ι)) (m n : ℕ) : (R ι)[X] :=
  (1+C u*X)^m * (1+C v*X)^n

private theorem logder (a : (R ι)[X]) (n : ℕ) :
    derivative (a^n) * a = C (n:(R ι)) * a^n * derivative a := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_pow_succ,pow_succ]; push_cast; ring

set_option maxHeartbeats 800000 in
theorem log_eq (u v : (R ι)) (m n : ℕ) (f : (R ι)[X]) (hf : f = revProd u v m n) :
    derivative f - C (u^2+v^2)*derivative f * X^2 +
      C (u^2*v^2)*derivative f * X^4 =
    C (m*u+n*v)*f - C (m*u^2+n*v^2)*f*X -
      C (m*u*v^2+n*v*u^2)*f*X^2 + C ((m+n:(R ι))*u^2*v^2)*f*X^3 := by
  subst f
  unfold revProd
  rw [derivative_mul]
  have h1 := logder (1+C u*X) m
  have h2 := logder (1+C v*X) n
  simp only [map_add,map_mul,map_pow,derivative_X,derivative_one,
    zero_add,mul_one,derivative_C_mul] at h1 h2 ⊢
  linear_combination
    (1+C v*X)^n * (1-C u*X)*(1-(C v)^2*X^2)*h1 +
    (1+C u*X)^m * (1-C v*X)*(1-(C u)^2*X^2)*h2

theorem first_terms {u v : (R ι)} {m n : ℕ} {f : (R ι)[X]} (hf : f = revProd u v m n) :
    f.coeff 1 = m*u+n*v ∧
    3*f.coeff 3 = (u^2+v^2-(m*u^2+n*v^2))*f.coeff 1 +
      (m*u+n*v)*f.coeff 2 - (m*u*v^2+n*v*u^2) := by
  have h := log_eq u v m n f hf
  have h0 := congrArg (fun p : (R ι)[X] => p.coeff 0) h
  have h2 := congrArg (fun p : (R ι)[X] => p.coeff 2) h
  have hc : f.coeff 0 = 1 := by simp [hf,revProd,coeff_zero_eq_eval_zero]
  norm_num only [coeff_add,coeff_sub,coeff_mul_X_pow',coeff_mul_X,coeff_mul_X_zero,
    coeff_C_mul,coeff_derivative,hc,Nat.cast_ofNat,Nat.cast_zero,ite_true,ite_false] at h0 h2
  constructor
  · linear_combination h0
  · linear_combination h2

theorem odd_step {u v : (R ι)} {m n : ℕ} {f : (R ι)[X]} (hf : f = revProd u v m n) (i : ℕ) :
    (i+5:(R ι)) * f.coeff (i+5) =
    ((u^2+v^2)*(i+3) - (m*u^2+n*v^2)) * f.coeff (i+3) +
      (((m+n:(R ι))-(i+1))*u^2*v^2) * f.coeff (i+1) +
      (m*u+n*v)*f.coeff (i+4) - (m*u*v^2+n*v*u^2)*f.coeff (i+2) := by
  have h := congrArg (fun p : (R ι)[X] => p.coeff (i+4)) (log_eq u v m n f hf)
  simp only [coeff_add,coeff_sub,coeff_mul_X_pow',coeff_mul_X,coeff_C_mul,
    coeff_derivative,ite_eq_left (show 2 ≤ i+4 by omega),ite_eq_left (show 4 ≤ i+4 by omega),
    ite_eq_left (show 3 ≤ i+4 by omega),show i+4-2 = i+2 by omega,show i+4-3 = i+1 by omega,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat] at h
  linear_combination h

theorem fact_scale {i : ℕ} (hi : 5 ≤ i) : (i.factorial:(R ι)) ∣ (Q ι)^(i-4) := by
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 13 (n := i) (by omega)
  have hd := Nat.factorial_ne_zero i
  obtain ⟨b,hb⟩ := pow_multiplicity_dvd 13 i.factorial
  have h13 : ¬ 13 ∣ b := by
    intro he
    apply pow_succ_multiplicity_not_dvd (p := 13) hd
    rw [pow_succ]
    exact (mul_dvd_mul_left _ he).trans (dvd_of_eq hb.symm)
  have hu : (red ι) (b:(R ι)) ≠ 0 := by
    rw [map_natCast]
    exact mt (ZMod.natCast_eq_zero_iff _ 13).mp h13
  have hi' := invert hu
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show multiplicity 13 i.factorial ≤ i-4 by omega)
  have hq : q^(i-4) / (i.factorial:K) ∈ (R ι) := by
    have eq : (i.factorial:K) = q^multiplicity 13 i.factorial * (b:K) := by
      unfold q
      exact_mod_cast hb
    rw [hr,pow_add,eq,mul_div_mul_left _ _ (pow_ne_zero _ q_ne),div_eq_mul_inv]
    exact (R ι).mul_mem ((R ι).pow_mem q_mem _) hi'
  refine ⟨⟨_,hq⟩,Subtype.ext ?_⟩
  change q^(i-4) = ((i.factorial:(R ι)):K) * (q^(i-4) / (i.factorial:K))
  push_cast
  rw [mul_div_cancel₀ _ (by exact_mod_cast hd)]

/-- Multiply each odd coefficient by its factorial to clear the integer
from differentiating. The loss of powers of q is bounded by fact_scale. -/
theorem odd_bound {u v : (R ι)} {m n : ℕ} {f : (R ι)[X]} (hf : f = revProd u v m n)
    {d : (R ι)} (hd : d ∣ f.coeff 1) (he : d ∣ (Q ι)^2*f.coeff 3) (j : ℕ) :
    d ∣ (Q ι)^2*((2*j+1).factorial:(R ι))*f.coeff (2*j+1) := by
  obtain ⟨h1,h3⟩ := first_terms hf
  have hl : d ∣ m*u+n*v := h1 ▸ hd
  have hj : d ∣ (Q ι)^2*(m*u*v^2+n*v*u^2) := by
    convert dvd_sub (dvd_add
      (dvd_mul_of_dvd_right hd ((Q ι)^2*(u^2+v^2-(m*u^2+n*v^2))))
      (dvd_mul_of_dvd_right hl ((Q ι)^2*f.coeff 2)))
      (dvd_mul_of_dvd_right he 3) using 1
    linear_combination (Q ι)^2*h3
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact dvd_mul_of_dvd_right hd _
    | 1 =>
      convert dvd_mul_of_dvd_right he ((3:ℕ).factorial:(R ι)) using 1
      norm_num
      ring
    | i+2 =>
      have hsmall (k : ℕ) (hk : k < i+2) :
          d ∣ (Q ι)^2*((2*i+4).factorial:(R ι))*f.coeff (2*k+1) := by
        rw [mul_right_comm]
        apply dvd_trans _ (mul_dvd_mul_left _ (show ((2*k+1).factorial:(R ι)) ∣ ((2*i+4).factorial:(R ι))
          from Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))))
        rw [mul_right_comm]
        exact ih _ hk
      rw [show 2*(i+2)+1 = 2*i+4+1 by omega,Nat.factorial_succ,Nat.cast_mul]
      rw [show (↑(2*i+4+1):(R ι)) = (↑(2*i):(R ι))+5 by push_cast; ring]
      rw [mul_left_comm _ ((↑(2*i):(R ι))+5),mul_assoc,mul_left_comm ((↑(2*i):(R ι))+5)]
      rw [odd_step hf (2*i),mul_sub,mul_add,mul_add]
      apply dvd_sub
      · apply dvd_add
        · apply dvd_add
          · rw [mul_left_comm]
            exact dvd_mul_of_dvd_right (hsmall (i+1) (by omega) |>.trans
              (dvd_of_eq (by rw [show 2*(i+1)+1 = 2*i+3 by omega]))) _
          · rw [mul_left_comm]
            exact dvd_mul_of_dvd_right (hsmall i (by omega)) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hl _) _
      · rw [mul_right_comm ((Q ι)^2),← mul_assoc, mul_right_comm]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hj _) _

theorem odd_tail {u v : (R ι)} {m n : ℕ} {f : (R ι)[X]} (hf : f = revProd u v m n)
    {d : (R ι)} (hd : d ∣ f.coeff 1) (he : d ∣ (Q ι)^2*f.coeff 3) (j : ℕ) (hj : 2 ≤ j) :
    d*(Q ι) ∣ (Q ι)^(2*j)*f.coeff (2*j+1) := by
  obtain ⟨c,hc⟩ := fact_scale (ι := ι) (i := 2*j+1) (by omega)
  have hq : (Q ι)^(2*j) = (Q ι)^2*((2*j+1).factorial:(R ι))*c*(Q ι) := by
    rw [mul_assoc ((Q ι)^2),← hc,← pow_add,← pow_succ,show 2+(2*j+1-4)+1 = 2*j by omega]
  rw [hq,mul_right_comm _ (Q ι), mul_right_comm _ c]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (odd_bound hf hd he j) _) (dvd_refl _)

theorem first_ne {u v : (R ι)} {m n : ℕ} {f : (R ι)[X]} (hf : f = revProd u v m n)
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : u^2 ≠ v^2 ∨ (m:(R ι))*u+n*v ≠ 0) (hm : 0 < m+n) :
    f.coeff 1 ≠ 0 ∨ (Q ι)^2*f.coeff 3 ≠ 0 := by
  by_contra! h
  have h3 := (mul_eq_zero.mp h.2).resolve_left (pow_ne_zero _ Q_ne)
  obtain ⟨h1,hc⟩ := first_terms hf
  rw [h.1] at h1
  have hne := hne.resolve_right (not_not.mpr h1.symm)
  rw [h.1,h3,← h1] at hc
  have hz : (m:(R ι))*u*(u^2-v^2) = 0 := by linear_combination -u^2*h1 - hc
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne))).resolve_right hu
  rw [h0,zero_mul,zero_add] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_right hv
  have hm0 : m = 0 := by exact_mod_cast h0
  have hn0 : n = 0 := by exact_mod_cast h2
  omega

open Finset

def oddSum (p f : (R ι)[X]) (M : ℕ) : (R ι)[X] :=
  ∑ i ∈ range M, C ((Q ι)^(2*i)*f.coeff (2*i+1)) * p^(M-1-i)

theorem leading_odd {u v : (R ι)} {m n M : ℕ} {f p : (R ι)[X]} (hf : f = revProd u v m n)
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : u^2 ≠ v^2 ∨ (m:(R ι))*u+n*v ≠ 0) (hm : 0 < m+n) (hM : 2 ≤ M)
    (hp : p.map (red ι) = P) :
    ∃ s : ℕ, ∃ B : (R ι)[X], oddSum p f M = C ((Q ι)^s)*B ∧
      ∃ a b : k₁₃, (a ≠ 0 ∨ b ≠ 0) ∧ B.map (red ι) = P^(M-2)*(C a*P+C b) := by
  obtain ⟨s,a,b,ha,hb,hne'⟩ := pair_order (first_ne hf hu hv hne hm)
  have htail (k : ℕ) (hk : 2 ≤ k) :
      C ((Q ι)^s*(Q ι)) ∣ ∑ i ∈ Finset.Ico 2 k, C ((Q ι)^(2*i)*f.coeff (2*i+1)) * p^(M-1-i) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (map_dvd (C : (R ι) →+* (R ι)[X]) (odd_tail hf ⟨a,ha⟩ ⟨b,hb⟩ i (mem_Ico.mp hi).1)) _
  obtain ⟨D,hD⟩ := htail M hM
  refine ⟨s,C a*p^(M-1)+C b*p^(M-2)+C (Q ι)*D,?_,(red ι) a,(red ι) b,hne',?_⟩
  · unfold oddSum
    rw [← sum_range_add_sum_Ico _ hM,hD, sum_range_succ,sum_range_succ,sum_range_zero]
    simp only [mul_zero,pow_zero,zero_add,one_mul,Nat.sub_zero,mul_one,ha,hb,map_mul,
      show M-1-1 = M-2 by omega]
    ring
  · simp [hp,rQ,show M-1 = M-2+1 by omega,pow_succ]
    ring

end Fermat75.Disc13
end

noncomputable section
namespace Fermat75.Disc13
variable {ι : K →+* ℚ_[13]}

open Polynomial Finset CClass

private theorem linear_deg (u : (R ι)) (m : ℕ) :
    ((1+C u*X)^m).natDegree ≤ m := by
  rw [natDegree_pow]
  have h : (1+C u*X).natDegree ≤ 1 := by compute_degree!
  simpa using Nat.mul_le_mul_left m h

private theorem homogenize_pow (u : (R ι)) (m : ℕ) :
    ((1+C u*X)^m).homogenize m =
      (MvPolynomial.X 1 + MvPolynomial.C u * MvPolynomial.X 0 : MvPolynomial (Fin 2) (R ι))^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,homogenize_mul _ _ (linear_deg _ _) (by compute_degree!),ih,pow_succ]
    simp

private theorem split_sum {S : Type} [CommRing S] (g : ℕ → S) (M : ℕ) :
    (∑ i ∈ range (2*M+1),g i) =
    (∑ i ∈ range (M+1),g (2*i)) + ∑ i ∈ range M,g (2*i+1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ _ (2*M+1),ih,
      sum_range_succ (fun i => g (2*i)) (M+1), sum_range_succ (fun i => g (2*i+1)) M,
      Nat.mul_succ]
    ring

def evenSum (p f : (R ι)[X]) (M : ℕ) : (R ι)[X] :=
  ∑ i ∈ range (M+1), C ((Q ι)^(2*i)*f.coeff (2*i)) * p^(M-i)

theorem even_red {p : (R ι)[X]} (hp : p.map (red ι) = P) (u v : (R ι)) (m n M : ℕ) :
    (evenSum p (revProd u v m n) M).map (red ι) = P^M := by
  unfold evenSum
  rw [sum_range_succ']
  have h : (revProd u v m n).coeff 0 = 1 := by simp [revProd,coeff_zero_eq_eval_zero]
  simp [Polynomial.map_sum,h,hp,rQ]

def W (p : K[X]) : Coord p := ⟨0,1⟩

def embed (p : K[X]) : (R ι) →+* Coord p :=
  (algebraMap K[X] (Coord p)).comp (C.comp (R ι).subtype)

def evalH (p : K[X]) : MvPolynomial (Fin 2) (R ι) →+* Coord p :=
  MvPolynomial.eval₂Hom (embed p) ![embed p (Q ι),W p]

theorem eval_linear (p : K[X]) (u : (R ι)) (m : ℕ) :
    evalH p (((1+C u*X)^m).homogenize m) = line p (-(q*u.val))^m := by
  rw [homogenize_pow,map_pow]
  congr 1
  simp only [evalH,map_add,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  apply QuadraticAlgebra.ext <;> simp [W,embed,line,Q,mul_comm]

theorem eval_prod (p : K[X]) (u v : (R ι)) (m n : ℕ) :
    evalH p ((revProd u v (2*m) (2*n)).homogenize (2*(m+n))) =
    line p (-(q*u.val))^(2*m) * line p (-(q*v.val))^(2*n) := by
  rw [revProd,mul_add,homogenize_mul _ _ (linear_deg ..) (linear_deg ..),map_mul,
    eval_linear,eval_linear]

theorem eval_sum (p : K[X]) {f : (R ι)[X]} {N : ℕ} (hf : f.natDegree ≤ N) :
    evalH p (f.homogenize N) =
      ∑ i ∈ range (N+1), embed p ((Q ι)^i*f.coeff i) * W p^(N-i) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (n := N+1) (by omega)]
  rw [homogenize_finsetSum,map_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [homogenize_C_mul,homogenize_X_pow hi']
  simp only [evalH,map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

def liftPoly (p : (R ι)[X]) : (R ι)[X] →+* Coord (p.map (R ι).subtype) :=
  (algebraMap K[X] _).comp (Polynomial.mapRingHom (R ι).subtype)

theorem lift_C (p : (R ι)[X]) (u : (R ι)) :
    liftPoly p (C u) = embed (p.map (R ι).subtype) u := by
  simp [liftPoly,embed]

theorem Wsq (p : (R ι)[X]) : W (p.map (R ι).subtype)^2 = liftPoly p p := by
  rw [sq]
  apply QuadraticAlgebra.ext <;> simp [W,liftPoly]

set_option maxHeartbeats 500000 in
theorem eval_parity (p f : (R ι)[X]) (M : ℕ) (hf : f.natDegree ≤ 2*M) :
    evalH (p.map (R ι).subtype) (f.homogenize (2*M)) =
    liftPoly p (evenSum p f M) + liftPoly p (C (Q ι)*oddSum p f M)*W (p.map (R ι).subtype) := by
  rw [eval_sum _ hf,split_sum,evenSum,oddSum,mul_sum,map_sum,map_sum,sum_mul]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 2*M-2*i = 2*(M-i) by omega,pow_mul (W _),Wsq,map_mul (liftPoly p),lift_C,map_pow (liftPoly p)]
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 2*M-(2*i+1) = 2*(M-1-i)+1 by omega,pow_succ (W _),pow_mul (W _),Wsq,
      pow_succ' (Q ι),mul_assoc (Q ι),← lift_C,← map_pow,← mul_assoc,← map_mul (liftPoly p),← mul_assoc (C (Q ι)),← map_mul C]

theorem expansion (p : (R ι)[X]) (u v : (R ι)) (m n : ℕ) :
    let f := revProd u v (2*m) (2*n)
    let g := line (p.map (R ι).subtype) (-(q*u.val))^(2*m) *
      line (p.map (R ι).subtype) (-(q*v.val))^(2*n)
    g.re = (evenSum p f (m+n)).map (R ι).subtype ∧
    g.im = (C (Q ι)*oddSum p f (m+n)).map (R ι).subtype := by
  intro f g
  have hf : f.natDegree ≤ 2*(m+n) := by
    unfold f revProd
    rw [mul_add]
    exact natDegree_mul_le.trans (Nat.add_le_add (linear_deg ..) (linear_deg ..))
  have hg : g = _ := (eval_prod (p.map (R ι).subtype) u v m n).symm.trans (eval_parity p f _ hf)
  rw [hg]
  simp [liftPoly,W]

end Fermat75.Disc13
end

noncomputable section
namespace Fermat75.Disc13
variable {ι : K →+* ℚ_[13]}
open Polynomial CClass

set_option maxHeartbeats 800000 in
theorem obstruction {p : (R ι)[X]} (hp : p.map (red ι) = P) (hp' : p.natDegree = 5)
    {x u v : (R ι)} (hx : (red ι) x = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {m n : ℕ} (hne : u^2 ≠ v^2 ∨ (m:(R ι))*u+n*v ≠ 0) (hm : 2 ≤ m+n) (a b : K[X])
    (he : a^2 - p.map (R ι).subtype*b^2 = ((X-C x.val)^m*(X-C (1:K))^n)^2)
    (hh : let g := line (p.map (R ι).subtype) (-(q*u.val))^(2*m) *
      line (p.map (R ι).subtype) (-(q*v.val))^(2*n)
      ((X-C x.val)^m*(X-C (1:K))^n)^2 ∣ a*g.im-b*g.re) : False := by
  let D := (X-C x)^m * (X-C (1:(R ι)))^n
  have hD : D.Monic := ((monic_X_sub_C x).pow _).mul ((monic_X_sub_C 1).pow _)
  have hdk : D.map (R ι).subtype = (X-C x.val)^m * (X-C (1:K))^n := by simp [D]
  have hd13 : D.map (red ι) = T^(m+n) := by simp [D,T,hx,pow_add]
  have hdeg : (p.map (red ι)).natDegree = 5 := hp ▸ P_deg
  rw [← hdk,← Polynomial.map_pow] at he
  obtain ⟨c,d,hc,hd,hcd⟩ := integral_pair hdeg he
  let f := revProd u v (2*m) (2*n)
  let A := evenSum p f (m+n)
  have hA : A.map (red ι) = P^(m+n) := even_red hp u v _ _ _
  obtain ⟨s,B,hB,α,β,hab,hB'⟩ := leading_odd (f := f) (M := m+n)
    (show f = revProd u v (2*m) (2*n) from rfl) hu hv
      (hne.imp_right fun hn h => by
        push_cast at h
        apply hn
        apply mul_left_cancel₀ (by norm_num : (2:(R ι)) ≠ 0)
        linear_combination h) (by omega) hm hp
  have hvd : D^2 ∣ c*(C ((Q ι)^(s+1))*B)-d*A := by
    obtain ⟨hg1,hg2⟩ := expansion p u v m n
    dsimp only at hh
    rw [hg1,hg2,← hdk,← hc,← hd,show oddSum p (revProd u v (2*m) (2*n)) (m+n) =
      C ((Q ι)^s)*B from hB,← mul_assoc (C (Q ι)),← map_mul C,← pow_succ' (Q ι) s] at hh
    rw [← Polynomial.map_dvd_map (R ι).subtype Subtype.val_injective (hD.pow 2)]
    unfold A f
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul] at hh ⊢
    exact hh
  have hsmall : T^(m+n-2) ∣ B.map (red ι) := by
    rw [hB',P_eq,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hbig := pole hD hd13 hA hp' hcd hvd hsmall
  rw [hB'] at hbig
  exact pole_contra hm hab hbig

set_option maxHeartbeats 1200000 in
theorem x_reduction {x y z : K} (hy : Disc ι y) (hz : Disc ι z)
    (he : y^2 = 1+(z^2-1)*x^5) : ∃ a : (R ι), a.val = x ∧ (red ι) a = 1 := by
  let b : (R ι) := ⟨z,disc_mem hz⟩
  let c : (R ι) := ⟨y,disc_mem hy⟩
  have hb : (red ι) b = 0 := (red_zero _).mpr hz
  have hc : (red ι) c = 0 := (red_zero _).mpr hy
  have hbu : (red ι) (b^2-1) ≠ 0 := by simp [hb]
  have hb0 : z^2-1 ≠ 0 := by
    intro h
    apply hbu
    rw [show b^2-1 = 0 from Subtype.ext h,map_zero]
  have hx : x^5 ∈ (R ι) := by
    have h : x^5 = (y^2-1)*(z^2-1)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hb0).mpr (by linear_combination -he)
    rw [h,show z^2-1 = (b^2-1 : R ι).val from rfl]
    apply (R ι).mul_mem
    · exact (R ι).sub_mem ((R ι).pow_mem (disc_mem hy) 2) (R ι).one_mem
    · exact invert (x := b^2-1) hbu
  let a : (R ι) := ⟨x,fifth_integral hx⟩
  have h' : c^2 = 1+(b^2-1)*a^5 := Subtype.ext he
  have hr := congrArg (red ι) h'
  simp only [map_add,map_mul,map_pow,map_sub,map_one,hb,hc] at hr
  exact ⟨a,rfl,(by decide : ∀ i : ZMod 13, 0^2 = 1+(0^2-1)*i^5 → i = 1) _ hr⟩

theorem disc_arg {y : K} (hy : Disc ι y) (h0 : y ≠ 0) :
    ∃ a : (R ι), a ≠ 0 ∧ y = -(q*a.val) := by
  obtain ⟨v,hv,he⟩ := disc_iff.mp (show Disc ι (-y) by exact disc_neg hy)
  refine ⟨⟨v,hv⟩,?_,neg_eq_iff_eq_neg.mp he⟩
  intro e
  have : v = 0 := congrArg Subtype.val e
  simp [this,h0] at he

set_option maxHeartbeats 600000 in
theorem impossible {x y z : K} (hy : Disc ι y) (hz : Disc ι z)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (h : y^2 = d4.eval x) (g : z^2 = d4.eval 1)
    {m n : ℕ} (hs : y^2 ≠ z^2 ∨ (m:K)*y+n*z ≠ 0) (hm : 2 ≤ m+n) {w : Coord d4}
    (hw : pt d4 x y ^ m * pt d4 1 z ^ n = Ideal.span {w}) : False := by
  have hg : z^2-1 = -(4*(20*t^2+11*t-45)) := by simp [d4] at g; linear_combination g
  obtain ⟨a,ha,ha13⟩ := x_reduction hy hz (x := x) (by rw [hg,neg_mul,← sub_eq_add_neg]; exact (eval_d4 _ _).mpr h)
  obtain ⟨u,hu,eu⟩ := disc_arg hy hy0
  obtain ⟨v,hv,ev⟩ := disc_arg hz hz0
  have hne : u^2 ≠ v^2 ∨ (m:(R ι))*u+n*v ≠ 0 := by
    rcases hs with hs|hs
    · left
      intro e
      have e' : u.val^2 = v.val^2 := congrArg Subtype.val e
      exact hs (by rw [eu,ev,neg_sq,neg_sq,mul_pow,mul_pow,e'])
    · right
      intro e
      have e' := congrArg (R ι).subtype e
      simp only [map_add,map_mul,map_natCast,map_zero,Subring.subtype_apply] at e'
      apply hs
      rw [eu,ev]
      linear_combination -q*e'
  let r : (R ι) := ⟨z,disc_mem hz⟩
  let p := 1+C (r^2-1)*X^5
  have hr : (red ι) r = 0 := (red_zero _).mpr hz
  have hp : p.map (red ι) = P := by simp [p,hr,P,sub_eq_add_neg]
  have hp' : p.natDegree = 5 := by
    have h0 : r^2-1 ≠ 0 := fun e => by
      have := congrArg (red ι) e
      simp [hr] at this
    unfold p
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,natDegree_C_mul h0,natDegree_X_pow]; decide),
      natDegree_C_mul h0,natDegree_X_pow]
  have he : p.map (R ι).subtype = d4 := by
    unfold p d4
    conv_rhs => rw [sub_eq_add_neg,← neg_mul,← map_neg]
    rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_sub,map_pow,map_one,show (R ι).subtype r = z from rfl,hg]
  obtain ⟨A,B,h1,h2⟩ := pair_of_principal hy0 hz0 h g hw
  apply obstruction hp hp' ha13 hu hv hne hm A B
  · rw [he,ha]
    exact h1
  · rw [he,ha,← eu,← ev]
    exact h2

theorem nonzero {y x : K} (h : y^2 = d4.eval x) : y ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at h
  have hd : Polynomial.X-Polynomial.C x ∣ d4 := Polynomial.dvd_iff_isRoot.mpr h.symm
  obtain ⟨u,hu⟩ := hd
  rcases Descent.d4_irreducible.isUnit_or_isUnit hu with hw|hw
  · exact Polynomial.not_isUnit_X_sub_C x hw
  · have he := Descent.quintic (p := d4) (Or.inr (Or.inr rfl))
    rw [hu,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hw.ne_zero,
      Polynomial.natDegree_X_sub_C,Polynomial.natDegree_eq_zero_of_isUnit hw] at he
    contradiction

end Fermat75.Disc13
end

namespace Fermat75
open Disc13

theorem disc13_exclude {x y : K} (h : OnD4 x y)
    (hred : ∃ (i : K →+* ℚ_[13]) (a b : ℤ_[13]),
      i t = a ∧ PadicInt.toZMod a = 8 ∧ i y = b ∧ PadicInt.toZMod b = 0)
    (hneq : y^2 ≠ (-(6*t^2+4*t-13))^2)
    (hd : Dependent (abel d4 x y) (abel d4 1 (-(6*t^2+4*t-13)))) : False := by
  obtain ⟨i,a,b,ha,har,hb,hbr⟩ := hred
  let z := -(6*t^2+4*t-13)
  have hy : Disc13.Disc i y := disc_of hb hbr
  have hz : Disc13.Disc i z := by
    apply disc_of (a := -(6*a^2+4*a-13))
    · change i (-(6*t^2+4*t-13)) = _
      simp only [map_neg,map_add,map_sub,map_pow,map_mul,map_ofNat,ha,PadicInt.coe_neg,PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_pow]
      rfl
    · simp only [map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,har]
      decide
  have : IsDedekindDomain (Coord d4) := Descent.dedekind (Or.inr (Or.inr rfl))
  have he := (eval_d4 _ _).mp h
  have hg : z^2 = d4.eval 1 := (eval_d4 _ _).mp knownD4
  have h0 := Disc13.nonzero he
  have g0 := Disc13.nonzero hg
  obtain ⟨u,v,hu,hv,m,n,hm,w,hw⟩ := CClass.principal h0 g0 he hg hd
  have ud : Disc13.Disc i u := hu.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ disc_neg hy)
  have vd : Disc13.Disc i v := hv.elim (fun e => e.symm ▸ hz) (fun e => e.symm ▸ disc_neg hz)
  have u0 : u ≠ 0 := hu.elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ neg_ne_zero.mpr h0)
  have v0 : v ≠ 0 := hv.elim (fun e => e.symm ▸ g0) (fun e => e.symm ▸ neg_ne_zero.mpr g0)
  have eu := sq_eq_sq_iff_eq_or_eq_neg.mpr hu
  have ev := sq_eq_sq_iff_eq_or_eq_neg.mpr hv
  exact Disc13.impossible (m := 2*m) (n := 2*n) ud vd u0 v0 (eu.trans he) (ev.trans hg)
    (Or.inl (by rw [eu,ev]; exact hneq)) (by omega) hw

end Fermat75
