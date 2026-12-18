import Conjectures.Oeis.A217785Goal4.Part008


/- Orders -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {R : Type} [Monoid R] {u d : ℕ}

set_option maxRecDepth 4000 in
lemma strong_lift (hu : u % 8 = 3 ∨ u % 8 = 5) (d : ℕ) :
    ∃ t : ℕ, u^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero =>
    let m := u / 8
    rcases hu with h|h
    · have hm : u = 8*m+3 := by unfold m;omega
      exact ⟨4*m^2+3*m,by rw [hm]; ring⟩
    have hm : u = 8*m+5 := by unfold m;omega
    exact ⟨4*m^2+5*m+1,by rw [hm]; ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

set_option maxRecDepth 4000 in
lemma half_period {x : R} (ho : orderOf x = 2^(d+3))
    (hu : u % 8 = 3 ∨ u % 8 = 5) : x^(u^(2^d)) ≠ x := by
  intro he
  have hd : 2^(d+3) ∣ u^(2^d)-1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    have hn : 1 ≤ 2^(d+3) := Nat.succ_le_of_lt (by positivity)
    have h0 : 0 < u := by omega
    have h1 : 1 ≤ u^(2^d) := by exact Nat.succ_le_of_lt (by positivity)
    rw [← Nat.add_sub_of_le h1,pow_add,pow_one] at he
    have hl := congrArg (fun z => x^(2^(d+3)-1)*z) he
    rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel hn,hp,one_mul] at hl
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one hl
  cases d with
  | zero => norm_num at hd; omega
  | succ d =>
    obtain ⟨k,hk⟩ := strong_lift hu d
    rw [hk,Nat.add_sub_cancel_left, pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
    omega
variable {A : Type} [Fintype A] [DecidableEq A] {π : Perm A} {K : ℕ}

set_option maxRecDepth 4000 in
lemma uneven (hK : K = 2^d) (ha : Fintype.card A = 4*K)
    (hs : sign π ≠ 1) (hno : ∀ l, K = 2^(l+1) → ∀ i, (π^(2^l)) i ≠ i)
    (h2 : π^(2*K) = 1) : ∃ i j, (π^K) i ≠ i ∧ (π^K) j = j := by
  cases d with
  | zero =>
    rw [hK,pow_zero] at ha h2 ⊢
    rw [pow_one]
    have hm : ∃ i, π i ≠ i := by
      by_contra! h
      exact hs (by rw [show π = 1 by ext i;exact h i,map_one])
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, π j = j := by
      by_contra! he
      have : IsEmpty (Function.fixedPoints π) := ⟨fun j => he j.val j.prop⟩
      apply hs
      rw [sign_of_pow_two_eq_one (show π^2 = 1 by simpa using h2),ha,
        Fintype.card_eq_zero]
      decide
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
  | succ d =>
    let D := 2^d
    have h : K = 2*D := hK.trans (pow_succ' _ _)
    obtain ⟨hne,hc⟩ := pattern (show D = 2^d by rfl) (by omega : Fintype.card A = 8*D)
      hs (hno d hK) (by rw [show 4*D = 2*K by omega];exact h2)
    rw [← h] at hne hc
    have hm : ∃ i, (π^K) i ≠ i := by
      by_contra! he
      exact hne (by ext i;exact he i)
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, (π^K) j = j := by
      by_contra! he
      have hfull : (π^K).support = univ := eq_univ_of_forall fun i => mem_support.mpr (he i)
      rw [hfull,card_univ] at hc
      have : 0 < D := by unfold D;positivity
      omega
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
end SunPairs
end

/- Eighth -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] in
set_option maxRecDepth 4000 in
lemma minus_one (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ^(2^d) = -1 := by
  have hs : (ζ^(2^d))^2 = 1^2 := by rw [← pow_mul,← pow_succ,hz.pow_eq_one,one_pow]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun h => ?_
  have hdiv := orderOf_dvd_of_pow_eq_one h
  rw [IsPrimitiveRoot.iff_orderOf.mp hz,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hdiv
  omega

set_option maxRecDepth 4000 in
lemma action (hz : IsPrimitiveRoot ζ (2^(d+1))) (ρ : Gal(L/ℚ)) :
    ∃ u : ℕ, Odd u ∧ ρ • ζ = ζ^u := by
  have h1 : (ρ • ζ)^(2^(d+1)) = 1 := by rw [← smul_pow',hz.pow_eq_one,smul_one]
  obtain ⟨u,_,hu⟩ := hz.eq_pow_of_pow_eq_one h1
  refine ⟨u,?_,hu.symm⟩
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,hk⟩ := h
    have he : (ρ • ζ)^(2^d) = 1 := by
      rw [← hu,hk,← pow_mul,show (k+k)*2^d = 2^(d+1)*k by ring,pow_mul,hz.pow_eq_one,one_pow]
    rw [← smul_pow',minus_one hz,smul_neg,smul_one] at he
    norm_num at he
  exact h

set_option maxRecDepth 4000 in
lemma beta_half (ht : t^4 = -1) (hpos : 0 < Q.ramificationIdx ℤ) :
    Half Q (t-t^3) := by
  let b := t-t^3
  have h2 : b^2 = 2 := by
    unfold b
    linear_combination (t^2-2)*ht
  constructor
  · intro ρ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    change (ρ.val • b)^2 = b^2
    rw [← smul_pow',h2,show (2:𝓞 L) = 1+1 by norm_num,smul_add,smul_one]
  have hb : b ≠ 0 := by intro h;rw [h] at h2;norm_num at h2
  have ho := exact_ord Q hb
  refine ⟨_,ho,?_⟩
  have hx := ho.pow (over_ne 2 Q) 2
  rw [h2] at hx
  have he := hx.unique (two rfl)
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < ord Q b) hd
  omega

set_option maxRecDepth 4000 in
lemma detect (ht : t^4 = -1) (ρ : Gal(L/ℚ)) {u : ℕ}
    (hu : Odd u) (hm : ρ • t = t^u) (hn : ρ • (t-t^3) ≠ t-t^3) :
    u % 8 = 3 ∨ u % 8 = 5 := by
  have he : t^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,ht];norm_num
  have he' : t^u = t^(u % 8) := by
    conv_lhs => rw [← Nat.mod_add_div u 8,pow_add,pow_mul,he,one_pow,mul_one]
  by_contra hh
  apply hn
  rw [smul_sub,smul_pow',hm,he']
  obtain ⟨k,hk⟩ := hu
  rcases (by omega : u % 8 = 1 ∨ u % 8 = 7) with h|h
  · rw [h,pow_one]
  rw [h,← pow_mul,show 7*3=8*2+5 by decide,pow_add t (8*2),pow_mul,he,one_pow,one_mul]
  rw [show 7=4+3 by decide,pow_add,show 5=4+1 by decide,pow_add,ht]
  ring
end SunPairs
end

/- Choose -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
set_option maxRecDepth 4000 in
lemma root_unit (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ ∉ Q := by
  intro h
  have hp := Q.pow_mem_of_mem h (2^(d+1)) (by positivity)
  rw [hz.pow_eq_one] at hp
  exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr hp)

omit [Q.LiesOver (Ideal.span {(2:ℤ)})] in
set_option maxRecDepth 4000 in
lemma fourth (hz : IsPrimitiveRoot ζ (2^3))
    (σ : Q.inertia Gal(L/ℚ)) (hk : Kernel Q σ) : σ.val • ζ^2 = ζ^2 := by
  have ht : (ζ^2)^2 = -1 := by rw [← pow_mul]; exact minus_one hz
  apply hk _ _ 0
  · rw [zero_mul]
    exact unit (fun hh => root_unit hz (Ideal.IsPrime.mem_of_pow_mem
      (I := Q) inferInstance 2 hh))
  intro ρ
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← smul_pow',ht,smul_neg,smul_one]

set_option maxRecDepth 4000 in
lemma iterate {ρ : Gal(L/ℚ)} {u : ℕ} (hu : ρ • t = t^u) (k : ℕ) :
    ρ^k • t = t^(u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,hu,smul_pow',ih,← pow_mul,pow_succ]
variable [IsGalois ℚ L]

set_option maxRecDepth 4000 in
lemma choose (hpos : 0 < Q.ramificationIdx ℤ) (hy : Half Q y)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧
      (σ^(2^d)).val • ζ^2 = ζ^2 ∧
      (∀ l : ℕ, d = l+1 → ∃ u : ℕ, σ.val • ζ^2 = (ζ^2)^u ∧
         (u % 8 = 3 ∨ u % 8 = 5)) := by
  cases d with
  | zero =>
    obtain ⟨σ,hk,hm⟩ := select hy
    refine ⟨σ,hk,hm,?_,fun l h => by omega⟩
    rw [pow_zero,pow_one]
    exact fourth hz σ hk
  | succ d =>
    let t := ζ^(2^(d+1))
    have ht : t^4 = -1 := by
      unfold t
      rw [← pow_mul,show 2^(d+1)*4 = 2^(d+1+2) by ring]
      exact minus_one hz
    obtain ⟨σ,hk,hm,ht'⟩ := select_two hy (beta_half ht hpos)
    obtain ⟨u,hu,hσ⟩ := action hz σ.val
    have hv (k : ℕ) : σ.val • ζ^k = (ζ^k)^u := by
      rw [smul_pow',hσ,← pow_mul,mul_comm,pow_mul]
    refine ⟨σ,hk,hm,?_,fun _ _ => ⟨u,hv _,detect ht σ.val hu (hv _) ht'⟩⟩
    rw [Subgroup.coe_pow,iterate (hv 2)]
    apply close_power hu
    rw [← pow_mul,← pow_succ']
    exact hz.pow_eq_one
end SunPairs
end

/- Confine -/
section
namespace SunPairs
open SunNewton SunTower NumberField Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] [Fintype A] {d : ℕ} {f : A → B} {x : A → 𝓞 L}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
theorem confine (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (v : Fin (2^(d+2)) → A) (hv : Function.Injective v)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^(d+2))))
    (hπ : ∀ σ i, v (π σ i) = σ • v i)
    (htr : ∀ i j, ∃ σ : Q.inertia Gal(L/ℚ), σ • v i = v j)
    (hout : ∀ i, i ∉ Set.range v → Outside Q x f (2^d) i)
    {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^(2^d) • i) = f i) (hs : sign (π σ) ≠ 1)
    (hno : ∀ l, d = l+1 → ∀ i, (π σ ^ (2^l)) i ≠ i) :
    ∃ ρ : Q.inertia Gal(L/ℚ), (∃ j : A, ρ • j ≠ j) ∧
      (univ.filter fun j : A => ρ • j ≠ j).card ≤ 2^(d+2) := by
  let K := 2^d
  have htwo : π σ ^ (2*K) = 1 := by
    ext i : 1
    apply hv
    rw [← map_pow,hπ,one_apply,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  have hcard : Fintype.card (Fin (2^(d+2))) = 4*K := by rw [Fintype.card_fin]; unfold K;ring
  obtain ⟨i,j,hi,hj⟩ := uneven (show K = 2^d from rfl) hcard hs
    (fun l h => hno l ((Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) h)) htwo
  obtain ⟨τ,hτ⟩ := htr i j
  let ρ := (τ*σ^K)⁻¹ * (σ^K*τ)
  have heq (a : A) : ρ • a = a ↔ τ • σ^K • a = σ^K • τ • a := by
    unfold ρ
    rw [mul_smul,inv_smul_eq_iff,mul_smul,mul_smul,eq_comm]
  refine ⟨ρ,⟨v i,?_⟩,?_⟩
  · intro hm
    have ht := (heq _).mp hm
    rw [hτ,← hπ (σ^K),← hπ (σ^K),map_pow,hj,← hτ] at ht
    exact hi (hv (MulAction.injective τ ht))
  have hsub : (univ.filter fun j : A => ρ • j ≠ j) ⊆ univ.image v := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    by_contra hh
    apply hm
    apply (heq _).mpr
    apply cancel he F rfl hk hc τ j
    apply hout
    rintro ⟨k,rfl⟩
    exact hh (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
end SunPairs
end

/- Coordinates -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {m n h w e : ℕ} {x y : 𝓞 L}

set_option maxRecDepth 4000 in
noncomputable def tag (Q : Ideal (𝓞 L)) (e m : ℕ) (x : A → 𝓞 L) (i : A) :=
  (Ideal.Quotient.mk Q (x i),Ideal.Quotient.mk (Q^(e+1)) ((x i ^ m)^2))

set_option maxRecDepth 4000 in
lemma odd_power (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q)
    (h : Exact Q (x-y) w) : Exact Q (x^m-y^m) w := by
  have hp := (unit (SunLayer.slope hm hx hy)).mul h (over_ne 2 Q)
  rwa [zero_add,geom_sum₂_mul] at hp

set_option maxRecDepth 4000 in
lemma apart (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : y ∉ Q)
    (h : x-y ∈ Q) (hxy : Exact Q (x-y) w) (hw : 2*w ≤ e)
    (hs : (x^m)^2 - (y^m)^2 ∈ Q^(e+1)) : False := by
  have hw' : 0 < w := hxy.pos.mpr h
  have ht := odd_power hm hx h hxy
  have hz := (two he).mul (unit (show y^m ∉ Q from
    fun hh => hy (Ideal.IsPrime.mem_of_pow_mem (I := Q) inferInstance m hh))) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x^m-y^m+2*y^m = x^m+y^m by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : w+w+1 ≤ e+1) hs)
variable [Fintype A]

set_option maxRecDepth 4000 in
lemma unique_mate (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (hxi : ∀ i, x i ∉ Q) (i : A) (hi : Exact Q (1-x i) w)
    (hl : w < e) :
    ∃ j, Exact Q (x i-x j) (e+w) ∧
      ∀ k, tag Q e m x k = tag Q e m x i → k ≠ i → k = j := by
  obtain ⟨B,hB,hc',ht,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (B.erase i).card = 1 by rw [card_erase_of_mem hB,hc']; decide)
  rw [hj,prod_singleton] at ht
  refine ⟨j,by simpa using ht,?_⟩
  intro k hk hki
  have hmem : k ∈ B := by
    by_contra hh
    have h1 := hout k hh
    norm_num at h1
    have hz := Prod.mk.inj (show _ = _ from (show tag Q e m x i = tag Q e m x k from hk.symm))
    exact apart he hm (hxi i) (hxi k) (Ideal.Quotient.eq.mp hz.1)
      (exact_ord Q (sub_ne_zero.mpr (hx.ne hki.symm))) h1 (Ideal.Quotient.eq.mp hz.2)
  have hmem' := mem_erase.mpr ⟨hki,hmem⟩
  rwa [hj,mem_singleton] at hmem'
end SunPairs
end

/- Weak -/
section
namespace SunPairs
open SunSpiral  SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

set_option maxRecDepth 4000 in
lemma split_weak (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (ht : x^2-y^2 ∈ Q^(e+w)) :
    x-y ∈ Q^(w) ∨ x+y ∈ Q^(w) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) < w := lt_of_not_ge fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) < w := lt_of_not_ge fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

set_option maxRecDepth 4000 in
lemma weak_digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^e := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split_weak he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split_weak he hk0 hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e) :=
        Ideal.pow_le_pow_right (Nat.mul_le_mul_right e (by omega)) hx'
      convert (Q^(j*e)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunPairs
end

/- Formula -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
set_option maxRecDepth 4000 in
lemma accuracy (hn : n+2 = 2^(d+3)*m) (he : Q.ramificationIdx ℤ = e)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) (i : A) :
    x i ∉ Q ∧ (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) ∧
      (1-x i ∈ Q → (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e+1)) := by
  have H : (x i^m)^(2^(d+3))-1 = (2:𝓞 L)^(d+3)*(m:𝓞 L)*(x i-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(d+3)*m := by exact_mod_cast hn
    rw [← pow_mul,mul_comm m,← hn,hr,← hcast]
    push_cast
    ring
  have hp := (two he).pow (over_ne 2 Q) (d+3)
  have ht := Ideal.mul_mem_right (m : 𝓞 L) _ hp.1
  have hq : (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) := by
    rw [H]
    exact Ideal.mul_mem_right _ _ ht
  refine ⟨?_,hq,?_⟩
  · intro hi
    have h0 : 0 < m := by by_contra! h;rw [show m = 0 by omega,mul_zero] at hn;omega
    have hpos : 0 < e := (two he).pos.mpr (by
      simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
    have h1 := Q.sub_mem (Q.pow_mem_of_mem (Q.pow_mem_of_mem hi _ h0) (2^(d+3)) (by positivity))
      (Ideal.pow_le_self (by positivity : (d+3)*e ≠ 0) hq)
    rw [sub_sub_cancel] at h1
    exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
  intro hi
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul ht (by simpa using Q.neg_mem hi)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
set_option maxRecDepth 4000 in
lemma eqv (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (ρ : Q.inertia Gal(L/ℚ)) {i j : A} (h : tag Q e m x i = tag Q e m x j) :
    tag Q e m x (ρ • i) = tag Q e m x (ρ • j) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have ht := SunLift.preserves ρ _ (Ideal.Quotient.eq.mp h2)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',smul_pow',← he,← he] at ht
  have hf (i : A) : Ideal.Quotient.mk Q (x (ρ • i)) = Ideal.Quotient.mk Q (x i) := by
    rw [show ρ • i = ρ.val • i from rfl,he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact Prod.ext ((hf i).trans (h1.trans (hf j).symm)) (Ideal.Quotient.eq.mpr ht)

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma formula (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    ∃ (c : 𝓞 L ⧸ Q^(e+1)) (k : ℕ), ∀ ρ : Q.inertia Gal(L/ℚ),
      tag Q e m x (ρ • i) = (Ideal.Quotient.mk Q (x i),
        c + Ideal.Quotient.mk (Q^(e+1)) ((ρ.val • ζ^2)^k)) := by
  have hp := (accuracy hn hq hr i).2.1
  obtain ⟨k,hk⟩ := weak_digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) hp
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  let F := Ideal.Quotient.mk (Q^(e+1))
  refine ⟨F ((x i^m)^2-(ζ^2)^k),k,?_⟩
  intro ρ
  have h := SunQuart.deeper hq hk ρ
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he] at h
  have h' := Ideal.Quotient.eq.mpr h
  rw [map_sub] at h'
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact sub_eq_iff_eq_add.mp h'
end SunPairs
end

/- Ranges -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {A : Type}

set_option maxRecDepth 4000 in
lemma bounded {B R I : Type} [Group I] [MulAction I A] [Monoid R] {i : A}
    {f : A → B} (g : R → B) {w : R} {K : ℕ} (hk : 0 < K) (hw : w^(2*K) = 1)
    (h : ∀ ρ : I, ∃ u : ℕ, Odd u ∧ f (ρ • i) = g (w^u)) : Bound I f i K := by
  refine ⟨(range K).image (fun k => g (w^(2*k+1))),card_image_le.trans (card_range K).le,?_⟩
  intro ρ
  obtain ⟨u,⟨k,rfl⟩,hu⟩ := h ρ
  refine mem_image.mpr ⟨k % K,mem_range.mpr (Nat.mod_lt k hk),?_⟩
  rw [hu]
  conv_rhs =>
    rw [← Nat.mod_add_div k K,mul_add,← mul_assoc,add_right_comm,pow_add,pow_mul w (2*K),
      hw,one_pow,mul_one]
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma rules (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    (∀ ρ τ : Q.inertia Gal(L/ℚ), tag Q e m x (ρ • τ • i) = tag Q e m x (τ • ρ • i)) ∧
    (∀ ρ : Q.inertia Gal(L/ℚ), ρ.val • ζ^2 = ζ^2 → tag Q e m x (ρ • i) = tag Q e m x i) ∧
    Bound (Q.inertia Gal(L/ℚ)) (tag Q e m x) i (2*2^d) := by
  obtain ⟨c,k,hk⟩ := formula hz hr he hn hq i
  constructor
  · intro ρ τ
    obtain ⟨u,_,hu⟩ := action hz ρ.val
    obtain ⟨v,_,hv⟩ := action hz τ.val
    rw [← mul_smul,← mul_smul,hk,hk,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul]
    simp only [smul_pow',hu,hv,← pow_mul]
    rw [mul_left_comm u v]
  constructor
  · intro ρ hρ
    have h := hk 1
    rw [one_smul,Subgroup.coe_one,one_smul] at h
    rw [hk,hρ,h]
  let F := Ideal.Quotient.mk (Q^(e+1))
  have hZ : F (ζ^2)^(2*(2*2^d)) = 1 := by
    rw [← map_pow,← pow_mul,show 2*(2*(2*2^d))=2^(d+3) by ring,hz.pow_eq_one,map_one]
  apply bounded (fun t => (Ideal.Quotient.mk Q (x i), c+t^k)) (by positivity) hZ
  intro ρ
  obtain ⟨u,hu,hρ⟩ := action hz ρ.val
  refine ⟨u,hu,?_⟩
  rw [hk,smul_pow',hρ,← pow_mul ζ u,mul_comm u,pow_mul ζ 2]
  simp only [F,map_pow]

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma central (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e)
    {i : A} (hi : 1-x i ∈ Q) {ρ : Q.inertia Gal(L/ℚ)} {u : ℕ} (hu : ρ.val • ζ^2 = (ζ^2)^u) :
    tag Q e m x (ρ • i) = ((tag Q e m x i).1,(tag Q e m x i).2^u) := by
  obtain ⟨k,hk⟩ := digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) ((accuracy hn hq hr i).2.2 hi)
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  have ht := SunLift.preserves ρ _ hk
  rw [smul_sub,smul_pow',smul_pow',smul_pow',hu,← he,← pow_mul (ζ^2),mul_comm u,pow_mul (ζ^2)] at ht
  unfold tag
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  change Ideal.Quotient.mk (Q^(e+1)) ((x (ρ.val • i)^m)^2) = Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2)^u
  rw [Ideal.Quotient.eq.mpr ht,map_pow _ _ u,← Ideal.Quotient.eq.mpr hk]
end SunPairs
end

/- Strata -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
set_option maxRecDepth 4000 in
lemma levels (hm : ¬2 ∣ m) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) (i : A) :
    ord Q (1-x i) < e ∧
    (2^(d+2)*ord Q (1-x i) = e → 1-x i ∈ Q ∧ orderOf (tag Q e m x i).2 = 2^(d+2)) ∧
    (2^(d+2)*ord Q (1-x i) ≠ e → 1-x i ∈ Q → (tag Q e m x i).2^(2*2^d) = 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  by_cases hx : 1-x i ∈ Q
  · have hw := hi.pos.mpr hx
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha hq (hr i) hi hw
    have hz : r ≠ 0 := by
      rintro rfl
      simp [width] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    have hb : e ≤ 2^(d+2)*ord Q (1-x i) :=
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : Exact Q (1-x i^m) (ord Q (1-x i)) := by
      have h := odd_power hm (accuracy hn hq hr i).1 (by simpa using Q.neg_mem hx) (SunTower.flip hi)
      rw [one_pow] at h
      rw [← neg_sub]
      simp only [Exact,neg_mem_iff]
      exact h
    refine ⟨hr'' ▸ lt_mul_of_one_lt_left hw (one_lt_pow₀ (by decide) hz),?_,?_⟩
    · intro h
      exact ⟨hx,(top hq (by omega : 0 < d+2) h hw hpow ((accuracy hn hq hr i).2.2 hx)).2⟩
    intro h _
    change Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2) ^ (2*2^d) = 1
    rw [← map_pow,← pow_mul,show 2*(2*2^d)=2^(d+2) by ring,
      ← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower hq (lt_of_le_of_ne hb (Ne.symm h)) hpow)
  have h0 := hi.unique (unit hx)
  rw [h0,mul_zero]
  exact ⟨hpos,fun h => (hpos.ne h).elim,fun _ h => (hx h).elim⟩
variable [Fintype A]

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma partition (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hm : ¬2 ∣ m) (hc : Fintype.card A = n)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) :
    Labels (Q.inertia Gal(L/ℚ)) (tag Q e m x) ∧
    ∀ i, 2^(d+2)*ord Q (1-x i) ≠ e → Outside Q x (tag Q e m x) (2^d) i := by
  have hxi (i) := (accuracy hn hq hr i).1
  have hm' (i) := unique_mate hq hm hc x hx hu hr ha hxi i
    (exact_ord Q (sub_ne_zero.mpr (hu i).symm)) (levels hm hu hr hn hq hpos ha i).1
  constructor
  · refine ⟨fun ρ _ _ h => eqv he ρ h,fun ρ τ i => (rules hz hr he hn hq i).1 ρ τ,?_⟩
    intro i j k hj hk hj' hk'
    obtain ⟨t,_,ht⟩ := hm' i
    exact (ht j hj hj').trans (ht k hk hk').symm
  intro i hi
  by_cases h : 1-x i ∈ Q
  · left
    apply bounded (fun y => ((tag Q e m x i).1,y)) (by positivity)
      ((levels hm hu hr hn hq hpos ha i).2.2 hi h)
    intro ρ
    obtain ⟨u,hu,hρ⟩ := action hz ρ.val
    refine ⟨u,hu,central hz hr he hn hq h ?_⟩
    rw [smul_pow',hρ,← pow_mul,mul_comm u,pow_mul]
  right
  refine ⟨(rules hz hr he hn hq i).2.2,?_⟩
  intro ρ j hj hj'
  have hne : 1-x (ρ • i) ∉ Q := by
    intro h'
    apply h
    have hh : x (ρ • i)-x i ∈ Q := by
      rw [show ρ • i = ρ.val • i from rfl,he]
      exact ρ.prop _
    simpa using Q.add_mem h' hh
  obtain ⟨k,hk,hunique⟩ := hm' (ρ • i)
  have h0 := (exact_ord Q (sub_ne_zero.mpr (hu (ρ • i)).symm)).unique (unit hne)
  rw [h0,add_zero] at hk
  rw [hunique j hj hj',hq]
  exact hk
end SunPairs
end

/- Local -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {n d m : ℕ} {ζ : 𝓞 L}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem small (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+2
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.factorization_mul (by positivity) (by intro h;exact hm (h ▸ dvd_zero 2)),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,add_zero,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hxi (i : A) := (accuracy hn (Q := Q) rfl hr i).1
  obtain ⟨y,hy,hs⟩ := layer_rep hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  obtain ⟨σ,hk,hsy,hclose,hmax⟩ := SunPairs.choose hpos hy hz
  obtain ⟨F,ho⟩ := partition hz hm hc hx hu hr he hn rfl hpos ha
  refine confine he F f hinj π hπ htr
    (fun i hi => ho i (mt (hf i).mpr hi)) hk
    (fun i => (rules hz hr he hn rfl i).2.1 _ hclose) (hs σ hsy) ?_
  intro l hl i hi
  obtain ⟨u,hσu,hu'⟩ := hmax l hl
  obtain ⟨hc',ht⟩ := (levels hm hu hr hn rfl hpos ha (f i)).2.1 ((hf _).mp ⟨i,rfl⟩)
  have hπi := congrArg f hi
  rw [← map_pow,hπ] at hπi
  have hm' : (σ^(2^l)).val • ζ^2 = (ζ^2)^(u^(2^l)) := by
    rw [Subgroup.coe_pow,SunPairs.iterate hσu]
  have ht' := central hz hr he hn rfl hc' hm'
  rw [hπi] at ht'
  have horder : orderOf (tag Q e m x (f i)).2 = 2^(l+3) := by rw [ht,hl]
  exact half_period horder hu' (congrArg Prod.snd ht'.symm)
end SunPairs
end

/- Descend -/
section
namespace SunPairs
open NumberField Polynomial MulAction Finset
open scoped Classical
variable {K L A : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
  [Fintype A] [MulAction Gal(K/ℚ) A] {m n d : ℕ}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma descend (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    {ζ : 𝓞 L} (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 K) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(K/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 K)+1)*x i - ((n+1 : ℕ) : 𝓞 K)) :
    ∃ σ : Gal(K/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let R : Gal(L/ℚ) →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  let : MulAction Gal(L/ℚ) A := MulAction.compHom A R
  let F := algebraMap (𝓞 K) (𝓞 L)
  let y := F ∘ x
  have hf : Function.Injective F := by
    intro i j h
    apply RingOfIntegers.coe_injective
    apply (algebraMap K L).injective
    exact congrArg (algebraMap (𝓞 L) L) h
  have hy (i : A) : y i ≠ 1 := by
    intro h
    exact hu i (hf (h.trans (map_one F).symm))
  have ye (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    change F (x (R σ • i)) = σ • F (x i)
    rw [he]
    apply RingOfIntegers.coe_injective
    exact σ.restrictNormal_commutes K (x i)
  have yr (i) : y i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y i - ((n+1 : ℕ) : 𝓞 L) := by
    simpa only [y,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one] using congrArg F (hr i)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨σ,hσ,hσ'⟩ := small hn hm hz hc y (hf.comp hx) hy ye yr Q
  exact ⟨R σ.val,hσ,hσ'⟩

omit [NumberField K] [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L] in
set_option maxRecDepth 4000 in
lemma primitive {q : ℕ} (hq : 0 < q) (hs : (cyclotomic q L).Splits) :
    ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ q := by
  have hd : 0 < (cyclotomic q L).natDegree := by rw [natDegree_cyclotomic];exact Nat.totient_pos.mpr hq
  obtain ⟨z,hz⟩ := hs.exists_eval_eq_zero ((natDegree_pos_iff_degree_pos.mp hd).ne')
  let : NeZero q := ⟨hq.ne'⟩
  have hp : IsPrimitiveRoot z q := isRoot_cyclotomic_iff.mp hz
  let ζ : 𝓞 L := ⟨z,hp.isIntegral hq⟩
  exact ⟨ζ,IsPrimitiveRoot.of_map_of_injective (ζ := ζ) hp RingOfIntegers.coe_injective⟩
end SunPairs
end

/- Mixed -/
section
namespace SunPairs
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem mixed : SunLinear.Mixed := by
  intro n a b ha hb _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let K := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ K :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 K) * ((n+2 : ℕ) : 𝓞 K) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm

  let q := 2^(d+3)
  let g := f * cyclotomic q ℚ
  let L := g.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : Normal ℚ L := Polynomial.SplittingField.instNormal g
  let : IsGalois ℚ L := IsGalois.mk
  have hsplit : (g.map (algebraMap ℚ L)).Splits := SplittingField.splits g
  have hg : g.map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (mul_ne_zero hi.ne_zero (cyclotomic_ne_zero q ℚ))
  unfold g at hsplit hg
  rw [Polynomial.map_mul,map_cyclotomic] at hsplit hg
  have hf := hsplit.of_dvd hg (dvd_mul_right _ _)
  have hcy := hsplit.of_dvd hg (dvd_mul_left _ _)
  obtain ⟨ζ,hζ⟩ := primitive (by unfold q;positivity : 0 < q) hcy
  let φ := SplittingField.lift f hf
  let : Algebra K L := φ.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hm : ¬2 ∣ 3^b := fun h => (show ¬2 ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow h)
  obtain ⟨σ,⟨j,hj⟩,hsup⟩ := descend hn hm hζ hc x hx hu he hr
  let g := toPermHom f.Gal A σ
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ,rfl⟩,hne,?_⟩
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl

  rw [hsupport,hn]
  have hsize : 3 ≤ 3^b := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
  calc
    4*(Finset.univ.filter (fun j : A => σ • j ≠ j)).card ≤ 4*2^(d+2) := by
      apply Nat.mul_le_mul_left
      convert hsup using 2
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    _ = 2^(d+3)*2 := by ring
    _ < 2^(d+3)*3^b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

set_option maxRecDepth 4000 in
theorem all_support : SunLinear.Support := ⟨SunSpiral.pure,mixed⟩

set_option maxRecDepth 4000 in
theorem cycles (n a b : ℕ) (ha : 3 ≤ a) (he : n+2 = 2^a*3^b)
    (hp : (n+1).Prime) (hc : (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) :
    Cycle n := SunLinear.last all_support n a b ha he hp hc
end SunPairs
end

/- SunSolved -/
section
namespace SunSolved
open OeisA217785 Polynomial

set_option maxRecDepth 4000 in
theorem conjecture_four (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunLinear.conjecture_four SunPairs.all_support n hn

set_option maxRecDepth 4000 in
theorem infinite_iff (n : ℕ) (hn : 1 ≤ n) :
    {p : ℕ | p.Prime ∧ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))}.Infinite ↔
      ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  refine ⟨?_,SunMirror.reduce_cycles SunPairs.cycles n hn⟩
  intro h he
  obtain ⟨p,hp,hi⟩ := h.nonempty
  exact (conjecture_four n hn).mpr he p hp hi
end SunSolved
end

