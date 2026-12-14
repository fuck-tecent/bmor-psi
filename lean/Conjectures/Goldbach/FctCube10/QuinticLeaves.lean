import Conjectures.Goldbach.FctCube10.Odd
import Conjectures.Goldbach.FctCube10.CleanDirectRaw
import Conjectures.Goldbach.FctCube10.CleanSquareCard
import Conjectures.Goldbach.FctCube10.CleanWeightedNorm
import Conjectures.Goldbach.FctCube10.CleanNormSquare

section
-- DirectAffine
open Polynomial
noncomputable section
namespace FctCube10.DirectHalf
variable {K : Type*} [Field K]

private def oneCondition (f T : K[X]) :
    (degreeLT K 3 × degreeLT K 3) →ₗ[K] AdjoinRoot f where
  toFun p := AdjoinRoot.mkₐ f ((p.1 : K[X]) - T * (p.2 : K[X]))
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, ← map_add]
    congr 1; ring
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, mul_smul_comm,
      ← smul_sub, map_smul, RingHom.id_apply]

private theorem short_pair {f : K[X]} (hf : f.natDegree = 5) (x : K)
    (hs : IsSquare (AdjoinRoot.mk f (C x - X))) :
    ∃ W Q : K[X], W.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧ Q ≠ 0 ∧
      f ∣ W^2 + (X - C x) * Q^2 := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨T,rfl⟩ := AdjoinRoot.mk_surjective z
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  let := Module.Finite.of_basis (degreeLT.basis K 3)
  let := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf0)
  have hdim : Module.finrank K (AdjoinRoot f) <
      Module.finrank K (degreeLT K 3 × degreeLT K 3) := by
    rw [Module.finrank_prod, Module.finrank_eq_card_basis (degreeLT.basis K 3),
      Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hf0)]
    simp [hf]
  obtain ⟨⟨W,Q⟩,h,h0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := oneCondition f T) hdim)
  change AdjoinRoot.mk f ((W : K[X]) - T * (Q : K[X])) = 0 at h
  rw [map_sub,map_mul,sub_eq_zero] at h
  have hdeg (p : degreeLT K 3) : (p : K[X]).natDegree ≤ 2 := by
    by_cases he : (p : K[X]) = 0
    · simp [he]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr (mem_degreeLT.mp p.2))
  refine ⟨W,Q,hdeg W,hdeg Q,?_,?_⟩
  · intro e
    rw [e,map_zero,mul_zero,AdjoinRoot.mk_eq_zero] at h
    have ew : (W : K[X]) = 0 := by
      by_contra hW
      have := natDegree_le_of_dvd h hW
      have := hdeg W
      omega
    exact h0 (Prod.ext (Subtype.ext ew) (Subtype.ext e))
  · rw [← AdjoinRoot.mk_eq_zero, map_add,map_mul,map_pow,map_pow,h,
      show X - C x = -(C x-X) by ring, map_neg,hz]
    ring

/-- A single square condition yields a monic quadratic preimage, without a group law. -/
theorem affine_raw {f : K[X]} (hf : f.natDegree = 5) (hm : f.Monic) (x : K)
    (hs : IsSquare (AdjoinRoot.mk f (C x - X))) :
    ∃ W Q : K[X], W.natDegree ≤ 2 ∧ Q.Monic ∧ Q.natDegree = 2 ∧
      W^2 - f = (C x - X) * Q^2 := by
  obtain ⟨W,Q,hw,hq,h0,hd⟩ := short_pair hf x hs
  have hx := (monic_X_sub_C x).ne_zero
  have he : ((X-C x)*Q^2).natDegree = 1 + 2 * Q.natDegree := by
    rw [natDegree_mul hx (pow_ne_zero _ h0), natDegree_X_sub_C, natDegree_pow]
  have hne : W^2 + (X - C x) * Q^2 ≠ 0 := by
    intro h
    have heq := congrArg natDegree (eq_neg_of_add_eq_zero_left h)
    rw [natDegree_neg,he,natDegree_pow] at heq
    omega
  have h5 := (natDegree_le_of_dvd hd hne).trans (natDegree_add_le _ _)
  rw [natDegree_pow,he] at h5
  have h2 : Q.natDegree = 2 := by omega
  let t := C Q.leadingCoeff⁻¹
  have ht : Q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr h0)
  have hm' : (Q*t).Monic := monic_mul_leadingCoeff_inv h0
  have hq' : (Q*t).natDegree = 2 := (natDegree_mul_C ht).trans h2
  have hw' : (W*t).natDegree ≤ 2 := (natDegree_mul_C ht).le.trans hw
  refine ⟨W*t,Q*t,hw',hm',hq',?_⟩
  have h5' : ((X-C x)*(Q*t)^2).natDegree = 5 := by
    rw [natDegree_mul hx (pow_ne_zero _ hm'.ne_zero),natDegree_X_sub_C,natDegree_pow,hq']
  have hlt : ((W*t)^2).natDegree < ((X-C x)*(Q*t)^2).natDegree := by
    rw [natDegree_pow,h5']; omega
  have hd' : f ∣ (W*t)^2 + (X-C x)*(Q*t)^2 := by
    rw [show (W*t)^2 + (X-C x)*(Q*t)^2 = (W^2+(X-C x)*Q^2)*t^2 by ring]
    exact dvd_mul_of_dvd_left hd _
  have hv := eq_of_monic_of_dvd_of_natDegree_le hm
    (((monic_X_sub_C x).mul (hm'.pow 2)).add_of_right (degree_lt_degree hlt)) hd'
    (by rw [natDegree_add_eq_right_of_natDegree_lt hlt,hf,h5'])
  rw [← hv]
  ring

end FctCube10.DirectHalf
end
end

section
-- Backward
open Polynomial
noncomputable section
namespace FctCube10.Backward
open Kum DirectHalf

def F (k : ℚ) : ℚ[X] := X^5 + C k
def U (S P : ℚ) : ℚ[X] := X^2 - C S*X + C P
def V (s r : ℚ) : ℚ[X] := C s + C r*X
def aff (x : ℚ) : Pt := (0,1,x,x^2)
def quart (S P r : ℚ) : Pt := (1,S,P,r^2-S^3+S*P)

theorem Ueq (S P : ℚ) : U S P = quad (-S) P := by simp [U,quad,sub_eq_add_neg]
theorem Um (S P : ℚ) : (U S P).Monic := by rw [Ueq]; exact quad_monic _ _
theorem Ud (S P : ℚ) : (U S P).natDegree = 2 := by rw [Ueq]; exact quad_degree _ _
theorem Fm (k : ℚ) : (F k).Monic := by unfold F; monicity!
theorem Fd (k : ℚ) : (F k).natDegree = 5 := by unfold F; compute_degree!

inductive Live (k : ℚ) : Pt → Prop
  | lin {x y : ℚ} (h : y^2=x^5+k) : Live k (aff x)
  | quad {S P s r : ℚ} (h : U S P ∣ V s r^2-F k) : Live k (quart S P r)

def Next (k : ℚ) (p : Pt) := ∃ q, Live k q ∧ Eqv p (dub k q)

theorem live_integral (k : ℤ) (hk : k=2187 ∨ k= -2187) {p : Pt}
    (hp : Live k p) : IntegralPoint p := by
  cases hp with
  | lin h => exact valid_affine k hk _ _ h
  | quad h => exact valid_quad k hk _ _ _ _ h

theorem backwards (k : ℤ) (hk : k=2187 ∨ k= -2187)
    (step : ∀ p, Live k p → OddStart p ∨ Next k p)
    (x y : ℚ) (he : y^2=x^5+(k:ℚ)) : False := by
  have ho : HMod.hMod k 2 = 1 := by omega
  have all (n : ℕ) (p : Pt) (hp : Live k p) : Depth n p ∨ ∃ m, Sharp m p := by
    induction n generalizing p with
    | zero => exact Or.inl (live_integral k hk hp)
    | succ n ih =>
      rcases step _ hp with h|⟨q,hq,eq⟩
      · exact Or.inr ⟨0,h.sharp⟩
      rcases ih _ hq with hd|⟨m,hs⟩
      · exact Or.inl ((hd.dub k).eqv eq)
      · exact Or.inr ⟨m+1,hs.dub k ho eq⟩
  have hd : ∀ n, Depth n (aff x) := by
    intro n
    rcases all n _ (.lin he) with h|⟨m,h⟩
    · exact h
    · exact (h.ne_zero rfl).elim
  obtain ⟨q,_,heq⟩ := infinite_depth hd
  have h := congrArg (fun a : Pt => a.2.1) heq
  simp [aff] at h

variable {k S P r s α β : ℚ}

theorem no_root (hi : Irreducible (F k)) (x : ℚ) : (F k).eval x ≠ 0 := by
  intro hx
  rcases hi.dvd_iff.mp (dvd_iff_isRoot.mpr (show (F k).IsRoot x from hx)) with h|h
  · simpa using natDegree_eq_zero_of_isUnit h
  · have := natDegree_le_of_dvd h.dvd (X_sub_C_ne_zero x)
    rw [Fd, natDegree_X_sub_C] at this; omega

theorem nonzero (hi : Irreducible (F k)) (h : U S P ∣ V s r^2-F k) :
    P*r^2+S*r*s+s^2 ≠ 0 := by
  intro hh
  by_cases hr : r=0
  · have hs : s=0 := by simpa [hr] using hh
    have hd : U S P ∣ F k := by simpa [V,hr,hs] using h
    rcases hi.dvd_iff.mp hd with hu|hf
    · have := natDegree_eq_zero_of_isUnit hu
      rw [Ud] at this; omega
    · have := natDegree_le_of_dvd hf.dvd (Um S P).ne_zero
      rw [Fd,Ud] at this; omega
  let x := -s/r
  have h₁ : (U S P).eval x=0 := by
    simp [U,x]
    field_simp
    linear_combination hh
  have h₂ : (V s r).eval x=0 := by simp [V,x];field_simp;ring
  obtain ⟨a,ha⟩ := h
  exact no_root hi x (by simpa [h₁,h₂] using congrArg (eval x) ha)

theorem zero_linear {a b : ℚ} (h : U S P ∣ V a b) : a = 0 ∧ b = 0 := by
  have hv : V a b = 0 := by
    by_contra e
    have := natDegree_le_of_dvd h e
    have hb : (V a b).natDegree ≤ 1 := by unfold V; compute_degree!
    rw [Ud] at this; omega
  have ha : a=0 := by simpa [V] using congrArg (eval 0) hv
  exact ⟨ha,by simpa [V,ha] using congrArg (eval 1) hv⟩

def R (S P r : ℚ) : ℚ[X] :=
  X^3+C S*X^2+C (S^2-P)*X+C (S^3-2*S*P-r^2)

theorem quad_rel (h : U S P ∣ V s r^2-F k) :
    V s r^2-F k = -(U S P)*R S P r ∧
    2*r*s= -2*S^2*P+P^2-S*(r^2-S^3+S*P) ∧
    s^2=k+S*P^2+P*(r^2-S^3+S*P) := by
  let T := r^2-S^3+S*P
  let a := s^2-(k+S*P^2+P*T)
  let b := 2*r*s-(-2*S^2*P+P^2-S*T)
  have e : V a b = V s r^2-F k + U S P*R S P r := by
    dsimp [R,U,V,F,a,b,T]
    simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have ha : U S P ∣ V a b := by rw [e]; exact dvd_add h (dvd_mul_right _ _)
  obtain ⟨h0,h1⟩ := zero_linear ha
  refine ⟨?_,sub_eq_zero.mp h1,sub_eq_zero.mp h0⟩
  rw [h0,h1] at e
  simp only [V,map_zero,zero_mul,add_zero] at e
  unfold V
  linear_combination -e

def cubic (S P r s α β : ℚ) : ℚ[X] := V s r + U S P * V β α
def cofac (S r α β : ℚ) : ℚ[X] := V β α^2 - X + C (2*r*α-2*S)

/-- Recover the tangent from polynomial divisibility, not from an abstract doubling map. -/
theorem recover {G : ℚ[X]} (hi : Irreducible (F k)) (h : U S P ∣ V s r^2-F k)
    (e : cubic S P r s α β ^ 2 - F k = U S P ^ 2 * G) :
    cofac S r α β = G ∧ ∃ D, Tangent k S P (r^2-S^3+S*P) r s D α β := by
  obtain ⟨hb, hn, hz⟩ := quad_rel h
  let T := r^2-S^3+S*P
  let a := 2*(s*β-P*r*α)-(-3*S*P-T)
  let b := 2*((r*S+s)*α+r*β)-(3*S^2-2*P)
  have hr : V a b = 2*V s r*V β α - R S P r - U S P*(-X+C (2*r*α-2*S)) := by
    dsimp [R,U,V,a,b,T]
    simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have aux : V a b = U S P*(G-cofac S r α β) := by
    apply mul_left_cancel₀ (Um S P).ne_zero
    unfold cubic at e
    unfold cofac
    linear_combination U S P*hr+e-hb
  obtain ⟨ha,hb'⟩ := zero_linear (show U S P ∣ V a b from ⟨_,aux⟩)
  constructor
  · apply Eq.symm
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show U S P*(G-cofac S r α β)=0 from
      by rw [← aux,ha,hb']; simp [V])).resolve_left (Um S P).ne_zero
  · have h0 : 2*(s*β-P*r*α)= -3*S*P-T := sub_eq_zero.mp ha
    have h1 : 2*((r*S+s)*α+r*β)=3*S^2-2*P := sub_eq_zero.mp hb'
    let D := 2*(P*r^2+S*r*s+s^2)
    refine ⟨D, by ring, hn, hz, ?_, mul_ne_zero (by norm_num) (nonzero hi h), ?_, ?_⟩
    · unfold D
      linear_combination S*hn+2*hz
    · unfold D
      dsimp only [T] at h0
      linear_combination s*h1-r*h0
    · unfold D
      dsimp only [T] at h0
      linear_combination P*r*h1+(r*S+s)*h0

theorem decompose {W : ℚ[X]} (hw : W.natDegree ≤ 3) (S P : ℚ) :
    ∃ r s α β, W = cubic S P r s α β := by
  have hm := Um S P
  have hd := Ud S P
  have hr : (W %ₘ U S P).natDegree ≤ 1 := by
    have h := natDegree_modByMonic_lt W hm (show U S P ≠ 1 by intro e; simp [e] at hd)
    omega
  have hq : (W /ₘ U S P).natDegree ≤ 1 := by rw [natDegree_divByMonic _ hm, hd]; omega
  obtain ⟨r,s,h1⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
  obtain ⟨α,β,h2⟩ := exists_eq_X_add_C_of_natDegree_le_one hq
  have hv := modByMonic_add_div W (U S P)
  rw [h1,h2] at hv
  refine ⟨r,s,α,β,?_⟩
  unfold cubic V
  linear_combination -hv

theorem present {W G : ℚ[X]} (hi : Irreducible (F k)) (hw : W.natDegree ≤ 3)
    (e : W ^ 2 - F k = U S P ^ 2 * G) :
    ∃ r s D α β, W = cubic S P r s α β ∧ cofac S r α β = G ∧
      Live k (quart S P r) ∧ Tangent k S P (r^2-S^3+S*P) r s D α β := by
  obtain ⟨r,s,α,β,rfl⟩ := decompose hw S P
  have hv : U S P ∣ V s r ^ 2 - F k := by
    refine ⟨U S P*G-V β α*(2*V s r+U S P*V β α),?_⟩
    unfold cubic at e
    linear_combination e
  obtain ⟨hc,D,ht⟩ := recover hi hv e
  exact ⟨r,s,D,α,β,rfl,hc,.quad hv,ht⟩

theorem affine_step (hi : Irreducible (F k)) {x : ℚ}
    (hs : IsSquare (AdjoinRoot.mk (F k) (C x-X))) : Next k (aff x) := by
  obtain ⟨W,Q,hw,hm,hd,he⟩ := affine_raw (Fd k) (Fm k) x hs
  obtain ⟨a,P,hq⟩ := unpack_quad hm hd
  let S := -a
  have hu : Q = U S P := by rw [Ueq, show -S=a from neg_neg a, hq]
  rw [hu,mul_comm] at he
  obtain ⟨r,s,D,α,β,_,hc,hv,ht⟩ := present hi (hw.trans (by decide)) he
  have h0 := congrArg (eval 0) hc
  have h1 := congrArg (eval 1) hc
  have h2 := congrArg (eval (-1)) hc
  simp [cofac,V] at h0 h1 h2
  have ha : α=0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination (h1+h2)/2-h0
  subst α
  have hx : x=β^2-2*S := by linear_combination -h0
  subst x
  refine ⟨_,hv,Eqv.symm ⟨4*D^2,mul_ne_zero (by norm_num) (pow_ne_zero _ ht.hd),?_⟩⟩
  have h3 := d3_poly _ _ _ _ _ _ _ _ _ ht.hm ht.hn ht.hz ht.hD ht.hd ht.ha ht.hb
  simp only [dub,quart,aff,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,ht.d0,ht.d1,ht.d2,h3]
  exact ⟨by ring,by ring,by ring,by linear_combination 4*D^2*ht.t1⟩

theorem repeated_step (hi : Irreducible (F k)) {x : ℚ}
    (h : U (2*x) (x^2) ∣ V s r ^ 2 - F k) : Next k (quart (2*x) (x^2) r) := by
  obtain ⟨_,hn,hz⟩ := quad_rel h
  let y := s+r*x
  have he : y^2=x^5+k := by unfold y;linear_combination x*hn+hz
  have ht : 2*y*r=5*x^4 := by unfold y;linear_combination hn
  have hny : y ≠ 0 := by
    intro e
    apply no_root hi x
    simp only [F,eval_add,eval_pow,eval_X,eval_C,← he,e]
    norm_num
  refine ⟨_,.lin he,Eqv.symm ⟨4*y^2,mul_ne_zero (by norm_num) (pow_ne_zero _ hny),?_⟩⟩
  simp only [dub,quart,aff,D0,D1,D2,D3,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -4*he
  · linear_combination -8*x*he
  · linear_combination -4*x^2*he
  · linear_combination 24*x^3*he-(2*y*r+5*x^4)*ht

theorem slope {B H c d : ℚ}
    (hd : U B H ∣ cubic S P r s α β + V c d) :
    d = -(r+α*(B^2-H-S*B+P)+β*(B-S)) := by
  let u := c+s+α*(S-B)*H+β*(P-H)
  let v := d+(r+α*(B^2-H-S*B+P)+β*(B-S))
  have h : V u v = (cubic S P r s α β + V c d) - U B H * V (α*(B-S)+β) α := by
    dsimp [cubic,V,U,u,v]
    simp only [map_sub,map_add,map_mul,map_pow]
    ring
  have hdv : U B H ∣ V u v := by rw [h]; exact dvd_sub hd (dvd_mul_right _ _)
  exact eq_neg_of_add_eq_zero_left (zero_linear hdv).2

theorem quadratic_step {B H c d : ℚ} (hi : Irreducible (F k))
    (h : U B H ∣ V c d ^ 2 - F k)
    (hs : IsSquare (AdjoinRoot.mk (F k) (U B H))) : Next k (quart B H d) := by
  by_cases hrep : (-B)^2-4*H=0
  · have hH : H=(B/2)^2 := by linear_combination -hrep/4
    have hB : 2*(B/2)=B := by ring
    rw [hH] at h ⊢
    have hx := repeated_step (x:=B/2) (s:=c) (r:=d) hi (by rw [hB];exact h)
    rwa [hB] at hx
  have hsf : Squarefree (U B H) := by rw [Ueq]; exact quad_squarefree_discr hrep
  obtain ⟨Z,Q,hz,he,hb⟩ := pre_raw (Fd k) hi (Ud B H) hsf h hs
  obtain ⟨a,P,_,_,W,_,h3,hw,hv,_⟩ := normalize (Fd k) (Ud B H) (Um B H) hz he hb
  let S := -a
  have hu : quad a P = U S P := by rw [Ueq,show -S=a from neg_neg a]
  rw [hu,show C (W.leadingCoeff^2) * (U S P^2 * U B H) =
    U S P ^ 2 * (C (W.leadingCoeff^2)*U B H) by ring] at hw
  obtain ⟨r,s,D,α,β,ec,hc,hl,ht⟩ := present hi h3.le hw
  rw [ec] at hv
  have hd := slope hv
  have h0 := congrArg (eval 0) hc
  have h1 := congrArg (eval 1) hc
  have h2 := congrArg (eval (-1)) hc
  simp [cofac,V,U] at h0 h1 h2
  have ha : α^2=W.leadingCoeff^2 := by linear_combination (h1+h2)/2-h0
  have ha0 : α≠0 := by
    intro e
    have hw0 : W ≠ 0 := by intro e';simp [e'] at h3
    exact pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hw0) (by rw [←ha,e];norm_num)
  have hB : B*α^2=1-2*α*β := by linear_combination (h1-h2)/2+B*ha
  have hH : H*α^2=β^2+2*α*r-2*S := by linear_combination H*ha-h0
  refine ⟨_,hl,Eqv.symm ⟨4*D^2*α^2,mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ ht.hd)) (pow_ne_zero _ ha0),?_⟩⟩
  have h₃ := d3_quad _ _ _ _ _ _ _ _ _ _ _ ht.hm ht.hn ht.hz ht.hD ht.hd ht.ha ht.hb ha0 hB hH
  simp only [dub,quart,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,ht.d0,ht.d1,ht.d2,h₃,hd,neg_sq,mul_one]
  exact ⟨trivial,by rw [←hB];ring,by rw [←hH];ring,trivial⟩

end FctCube10.Backward
end
end

section
-- FourClasses
open NumberField Module IsDedekindDomain
namespace FctCube10.PureQuintic
theorem unit_rank : finrank ℤ (Additive (𝓞 K)ˣ) = 2 := by
  have h := NumberField.Units.finrank_add_nrComplexPlaces_add_one K
  rw [degree,complex_places] at h
  omega
theorem unit_square_classes : Nat.card (Units.ModPow (𝓞 K) 2) = 8 := by
  rw [Units.card_modPow_two (by rw [ringChar.eq_zero]; decide), unit_rank]; decide
noncomputable def iU := Units.ModPow.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) 2
noncomputable def N := Units.ModPow.map (Algebra.norm ℚ : K →* ℚ) 2
noncomputable def E := selmerGroup (R:=𝓞 K) (K:=K) (S:=∅) (n:=2)
noncomputable def Epos := E ⊓ N.ker
noncomputable def uClass : Units.ModPow K 2 := iU U
noncomputable def negClass : Units.ModPow K 2 := iU (-1 : (𝓞 K)ˣ)
theorem E_range : E=iU.range := by
  have : Subsingleton (ClassGroup (𝓞 K)) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_eq_fintype_card]; exact class_number_one)).1
  exact selmerGroup_empty
theorem card_E : Nat.card E ≤ 8 := by
  rw [E_range,← unit_square_classes]
  have : Finite (Units.ModPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (unit_square_classes.trans_ne (by decide))
  exact Nat.card_le_card_of_surjective iU.rangeRestrict iU.rangeRestrict_surjective
instance finite_E : Finite E := by
  rw [E_range]
  have : Finite (Units.ModPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (unit_square_classes.trans_ne (by decide))
  exact Finite.of_surjective iU.rangeRestrict iU.rangeRestrict_surjective
theorem uClass_mem : uClass ∈ Epos := by
  constructor
  · rw [E_range]; exact ⟨_,rfl⟩
  · change N uClass = 1
    rw [N,uClass,iU,Units.ModPow.map_mk,Units.ModPow.map_mk]
    apply Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mpr
    refine ⟨1,?_⟩
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (U:𝓞 K))=_
    rw [U_value,norm_u,one_pow]
theorem negClass_not_mem : negClass ∉ Epos := by
  intro h
  have hneg : N negClass = 1 := h.2
  rw [N,negClass,iU,Units.ModPow.map_mk,Units.ModPow.map_mk] at hneg
  obtain ⟨x,hx⟩ := Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mp hneg
  change Algebra.norm ℚ (algebraMap (𝓞 K) K (-1)) = x^2 at hx
  rw [map_neg,map_one,show (-1:K)=algebraMap ℚ K (-1) by simp,Algebra.norm_algebraMap,degree] at hx
  nlinarith [sq_nonneg x]
theorem twice_card_of_lt {G : Type*} [CommGroup G] {H B : Subgroup G}
    [Finite B] (h : H<B) : 2*Nat.card H ≤ Nat.card B := by
  have hi := H.relIndex_mul_card B
  rw [inf_eq_left.mpr h.le] at hi
  have h0 : H.relIndex B ≠ 0 := by
    intro he
    rw [he,zero_mul] at hi
    exact Nat.card_pos.ne' hi.symm
  have h1 : H.relIndex B ≠ 1 := fun he => h.not_ge (Subgroup.relIndex_eq_one.mp he)
  rw [← hi]
  exact Nat.mul_le_mul_right _ (by omega)
theorem card_Epos : Nat.card Epos ≤ 4 := by
  have hlt : Epos < E := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    apply negClass_not_mem
    apply h
    rw [E_range]; exact ⟨_,rfl⟩
  have h : 2 * Nat.card Epos ≤ Nat.card E :=
    @twice_card_of_lt (Units.ModPow K 2) (inferInstance : CommGroup (Units.ModPow K 2)) Epos E finite_E hlt
  have hh := card_E
  omega
instance finite_Epos : Finite Epos :=
  Finite.of_injective _ (Subgroup.inclusion_injective (show Epos ≤ E from inf_le_left))

end FctCube10.PureQuintic
namespace FctCube10.PureQuintic.Plus
open NumberField
noncomputable def vClass : Units.ModPow K 2 := iU V
theorem vClass_mem : vClass ∈ Epos := by
  constructor
  · rw [E_range]; exact ⟨_,rfl⟩
  · change N vClass = 1
    rw [N,vClass,iU,Units.ModPow.map_mk,Units.ModPow.map_mk]
    apply Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mpr
    refine ⟨1,?_⟩
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (V:𝓞 K))=_
    rw [V_value,norm_v,one_pow]
noncomputable def tupU : OddSelmer.V ℚ := (1,2,-1,-1,0)
noncomputable def tupD : OddSelmer.V ℚ := (27,0,27,0,9)
theorem evQ_u : evQ tupU=u := by simp [evQ,tupU,u]; ring
theorem evQ_d : evQ tupD=27+27*a^2+9*a^4 := by simp [evQ,tupD]
theorem unit_d : v=evQ tupD*(v/(3*a^2))^2 := by
  have h : a≠0 := by intro h; have := a5; simp [h] at this
  have he : evQ tupD*v=(3*a^2)^2 := by
    rw [evQ_d,v]
    linear_combination (9*a^2+9*a+18)*a5
  field_simp
  linear_combination -v*he
def shape (e : OddSelmer.V ℚ) := e=tupU ∨ e=tupD ∨ e=OddSelmer.mul tupD tupU
theorem unit_shape {w : (𝓞 K)ˣ} (hw : w=U ∨ w=V ∨ w=U*V) :
    ∃ (e : OddSelmer.V ℚ) (z : K), shape e ∧
        algebraMap (𝓞 K) K (w:𝓞 K)=evQ e*z^2 := by
  rcases hw with rfl|rfl|rfl
  · exact ⟨tupU,1,Or.inl rfl,by rw [U_value,evQ_u];ring⟩
  · exact ⟨tupD,v/(3*a^2),Or.inr (Or.inl rfl),by rw [V_value];exact unit_d⟩
  · refine ⟨OddSelmer.mul tupD tupU,v/(3*a^2),Or.inr (Or.inr rfl),?_⟩
    rw [Units.val_mul,map_mul,U_value,V_value,ev_mul,evQ_u]
    linear_combination u*unit_d

theorem witness_shape {x : Kˣ} {w : (𝓞 K)ˣ}
    (hw : w=U ∨ w=V ∨ w=U*V) (h : (x : Units.ModPow K 2) = iU w)
    (t : OddSelmer.V ℚ) (ht : evQ t=(x:K)) :
    ∃ (e z : OddSelmer.V ℚ), shape e ∧ t = OddSelmer.mul e (OddSelmer.mul z z) := by
  rw [iU,Units.ModPow.map_mk] at h
  obtain ⟨y,hy⟩ := Units.ModPow.mk_eq_mk_iff_exists_eq_mul_pow.mp h
  change (x:K) = algebraMap (𝓞 K) K (w:𝓞 K)*y^2 at hy
  obtain ⟨e,l,hs,hw'⟩ := unit_shape hw
  obtain ⟨z,hz⟩ := exists_ev (l*y)
  refine ⟨e,z,hs,ev_injective ?_⟩
  rw [ht,hy,hw',mul_assoc,←mul_pow,hz,pow_two (evQ z),←ev_mul,←ev_mul]

theorem nontrivial {w : (𝓞 K)ˣ} (hw : w=U ∨ w=V ∨ w=U*V) : iU w ≠ 1 := by
  intro he
  obtain ⟨e,z,hs,hz⟩ := witness_shape (x:=1) hw (by rw [he];rfl)
    (1,0,0,0,0) (by simp [evQ])
  exact AuditSelmer4.plus_const e z hs hz

theorem four_classes (x : Units.ModPow K 2) (hx : x ∈ Epos) :
    x=1 ∨ ∃ w : (𝓞 K)ˣ, (w=U ∨ w=V ∨ w=U*V) ∧ x=iU w := by
  classical
  by_contra! h
  have hx1 := h.1
  have hu1 : uClass≠1 := nontrivial (.inl rfl)
  have hv1 : vClass≠1 := nontrivial (.inr (.inl rfl))
  have huv1 : uClass*vClass≠1 := by
    change iU U * iU V ≠ 1
    rw [←map_mul]
    exact nontrivial (.inr (.inr rfl))
  have hne : uClass≠vClass := by
    intro he; apply huv1;rw [he,←pow_two,Units.ModPow.pow_eq_one]
  have hu' : uClass ≠ x := (h.2 U (.inl rfl)).symm
  have hv' : vClass ≠ x := (h.2 V (.inr (.inl rfl))).symm
  have huv' : uClass*vClass ≠ x := by
    change iU U * iU V ≠ x
    rw [←map_mul]
    exact (h.2 (U*V) (.inr (.inr rfl))).symm
  let T : Finset (Units.ModPow K 2) := {uClass*vClass,uClass,vClass,x,1}
  have ht : T.card=5 := by
    simp [T,hx1,hu1,hv1,huv1,hne,hu',hv',huv']
  have hm : ↑T ⊆ (Epos : Set (Units.ModPow K 2)) := by
    intro a ha
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact Epos.mul_mem uClass_mem vClass_mem
    · exact uClass_mem
    · exact vClass_mem
    · exact hx
    · exact Epos.one_mem
  have hcard : Nat.card T ≤ Nat.card Epos :=
    Nat.card_le_card_of_injective (Set.inclusion hm) (Set.inclusion_injective hm)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,ht] at hcard
  exact absurd (hcard.trans card_Epos) (by decide)

theorem split_value (t : OddSelmer.V ℚ) (h : ∃ x : Kˣ, (x:K)=evQ t ∧ (x:Units.ModPow K 2) ∈ Epos) :
    IsSquare (evQ t) ∨ ∃ (e z : OddSelmer.V ℚ), shape e ∧ t = OddSelmer.mul e (OddSelmer.mul z z) := by
  obtain ⟨x,hx,hm⟩ := h
  rcases four_classes _ hm with h1|⟨w,hw,he⟩
  · rw [← hx]
    exact Or.inl (Units.ModPow.mk_eq_one_iff_isSquare.mp h1)
  · exact Or.inr (witness_shape hw he _ hx.symm)

end FctCube10.PureQuintic.Plus

namespace FctCube10.AuditSelmer4
open OddSelmer Polynomial
theorem negDU_linear (x : ℚ) (z : V ℚ)
    (h : (x,0,-3,0,0) = mul (base ℚ .du) (mul z z)) : False := by
  have hv : vec 0 (-1) x = mul (base ℚ .du) (mul z z) := by simpa [vec] using h
  obtain ⟨q,_,a,b,c,w,ha,hb,_,hp,h4⟩ := normalize_witness (.inr (.inr (.inl rfl))) hv
  have az : a=0 := by simpa using ha
  have be : b= -(q:ℤ)^2 := by rw [mul_neg_one] at hb;exact_mod_cast hb
  subst a b
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_pow, Int.cast_natCast] at h4 hp
  have ht : -((q : ZMod 4)^2)=0 ∨ -((q : ZMod 4)^2)=1 ∨ -((q : ZMod 4)^2)=3 :=
    (show ∀ y:ZMod 4, -(y^2)=0 ∨ -(y^2)=1 ∨ -(y^2)=3 by decide +kernel) _
  exact mod4_linear ht (hp.resolve_left (not_not.mpr rfl)) w (.inr h4)

theorem negDU_quad {B P : ℚ} (v : ℚ[X])
    (hd : X^2+C B*X+C P ∣ v^2-(X^5-2187)) (z : V ℚ)
    (h : (P,0,3*B,0,9) = mul (base ℚ .du) (mul z z)) : False := by
  have hv : vec 1 B P = mul (base ℚ .du) (mul z z) := by simpa [vec] using h
  obtain ⟨q,hq,a,b,c,w,ha,hb,hc,hp,h4⟩ := normalize_witness (.inl rfl) hv
  rw [mul_one] at ha
  have ee : a=(q:ℤ)^2 := by exact_mod_cast ha
  have ha0 : a≠0 := by rw [ee];positivity
  have ha4 : HMod.hMod a 4 = 0 ∨ HMod.hMod a 4 = 1 := by
    rw [ee, pow_two, Int.mul_emod]
    have hh : HMod.hMod (q:ℤ) 4 < 4 := by omega
    have hl : 0 ≤ HMod.hMod (q:ℤ) 4 := by omega
    interval_cases HMod.hMod (q:ℤ) 4 <;> decide
  have hV : HasPoint a b c (-2187) := by
    apply hasPoint_of_mumford v
    rw [ha,hb,hc,map_mul,map_mul]
    simp only [Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat,←sub_eq_add_neg]
    obtain ⟨t,ht⟩ := hd
    refine ⟨C ((q:ℚ)^2)⁻¹*t,?_⟩
    rw [ht]
    calc
      _ = (X^2+C B*X+C P)*t* (C ((q:ℚ)^2)*C ((q:ℚ)^2)⁻¹) := by
        rw [←map_mul,mul_inv_cancel₀ (by positivity : (q:ℚ)^2 ≠ 0),map_one,mul_one]
      _ = _ := by ring
  exact direct_exclusion ha4 ha0 hp (by decide) hV w (.inr h4)

end FctCube10.AuditSelmer4
end

section
-- QuinticReduction
open Polynomial
namespace FctCube10.Backward
open PureQuintic PureQuintic.Plus AuditSelmer4

def Accept (a : K) : Prop := ∃ x : Kˣ, (x:K)=a ∧ (x:Units.ModPow K 2) ∈ Epos
def Conditions (k : ℚ) (t : K) : Prop :=
  (∀ x y : ℚ, y^2=x^5+k → Accept (algebraMap ℚ K x-t)) ∧
  (∀ S P s r : ℚ, U S P ∣ V s r^2-F k →
    Accept (t^2-algebraMap ℚ K S*t+algebraMap ℚ K P))

theorem minus_fo : F (-2187) = f := by simp [F,f,sub_eq_add_neg]
theorem plus_fo : F 2187 = fp := rfl

private theorem unmap (g : ℚ[X]) (e : AdjoinRoot g ≃ₐ[ℚ] K) (t : K)
    (he : e (AdjoinRoot.root g)=t) (p : ℚ[X]) (h : IsSquare (aeval t p)) :
    IsSquare (AdjoinRoot.mk g p) := by
  have hh : e (AdjoinRoot.mk g p)=aeval t p := by
    rw [←AdjoinRoot.aeval_eq, ← he, ← AlgEquiv.coe_toAlgHom, aeval_algHom, AlgHom.comp_apply]
  rw [←hh] at h
  simpa only [AlgEquiv.symm_apply_apply] using h.map e.symm

private theorem reduce_aff {k : ℚ} (hi : Irreducible (F k)) (g : ℚ[X]) (h : F k=g)
    (e : AdjoinRoot g ≃ₐ[ℚ] K) (t : K) (he : e (AdjoinRoot.root g)=t)
    (x : ℚ) (hs : IsSquare (algebraMap ℚ K x-t)) : Next k (aff x) := by
  apply affine_step hi
  rw [h]
  exact unmap g e t he _ (by simpa using hs)

private theorem reduce_quad {k : ℚ} (hi : Irreducible (F k)) (g : ℚ[X]) (h : F k=g)
    (e : AdjoinRoot g ≃ₐ[ℚ] K) (t : K) (he : e (AdjoinRoot.root g)=t)
    {S P s r : ℚ} (hd : U S P ∣ V s r^2-F k)
    (hs : IsSquare (t^2-algebraMap ℚ K S*t+algebraMap ℚ K P)) : Next k (quart S P r) := by
  apply quadratic_step hi hd
  rw [h]
  exact unmap g e t he _ (by simpa [U] using hs)

theorem no_minus (hc : Conditions (-2187) θ) (x y : ℚ) (hy : y^2=x^5+(-2187)) : False := by
  have hi : Irreducible (F (-2187)) := by rw [minus_fo]; exact irreducible_f
  suffices step : ∀ p, Live (-2187) p → Kum.OddStart p ∨ Next (-2187) p from
    backwards (-2187) (.inr rfl) (by simpa only [Int.cast_neg,Int.cast_ofNat] using step) x y (by norm_num at *;exact hy)
  intro p hp
  cases hp with
  | @lin x y hy =>
    have he : evQ (x,0,-3,0,0) = algebraMap ℚ K x - θ := by simp [evQ,θ];ring
    rcases split_value (x,0,-3,0,0) (by rw [he];exact hc.1 x y hy) with hs|⟨e,z,hz,hw⟩
    · rw [he] at hs
      exact Or.inr (reduce_aff hi _ minus_fo PureQuintic.thetaEquiv θ PureQuintic.thetaEquiv_root x hs)
    · rcases hz with rfl|rfl|rfl
      · exact (neg_linear _ z hw).elim
      · exact (Kum.negDlinear _ z hw).elim
      · exact (negDU_linear _ z hw).elim
  | @quad S P s r hd =>
    have he : evQ (P,0,-3*S,0,9) = θ^2-algebraMap ℚ K S*θ+algebraMap ℚ K P := by
      simp [evQ,θ];ring
    rcases split_value (P,0,-3*S,0,9) (by rw [he];exact hc.2 S P s r hd) with hs|⟨e,z,hz,hw⟩
    · rw [he] at hs
      exact Or.inr (reduce_quad hi _ minus_fo PureQuintic.thetaEquiv θ PureQuintic.thetaEquiv_root hd hs)
    · have hd' : X^2+C (-S)*X+C P ∣ V s r^2-(X^5-2187) := by
        simpa [U,F,sub_eq_add_neg,map_ofNat] using hd
      rcases hz with rfl|rfl|rfl
      · exact (neg_quad _ hd' z (by rw [show 3*(-S)= -3*S by ring];exact hw)).elim
      · exact Or.inl (Kum.oddStart _ _ s r (by simpa [U,V,F,sub_eq_add_neg,map_ofNat] using hd) z hw)
      · exact (negDU_quad _ hd' z (by rw [show 3*(-S)= -3*S by ring];exact hw)).elim

theorem no_plus (hc : Conditions 2187 θp) (x y : ℚ) (hy : y^2=x^5+2187) : False := by
  have hi : Irreducible (F 2187) := irreducible_fp
  suffices step : ∀ p, Live 2187 p → Kum.OddStart p ∨ Next 2187 p from
    backwards 2187 (.inl rfl) (by simpa only [Int.cast_neg,Int.cast_ofNat] using step) x y (by norm_num;exact hy)
  intro p hp
  cases hp with
  | @lin x y hy =>
    have he : evQ (x,0,3,0,0) = algebraMap ℚ K x - θp := by simp [evQ,θp,θ]
    rcases split_value (x,0,3,0,0) (by rw [he];exact hc.1 x y hy) with hs|⟨e,z,hz,hw⟩
    · rw [he] at hs
      exact Or.inr (reduce_aff hi _ plus_fo Plus.thetaEquiv θp Plus.thetaEquiv_root x hs)
    · exact (plus_linear x e z hz hw).elim
  | @quad S P s r hd =>
    have he : evQ (P,0,3*S,0,9) = θp^2-algebraMap ℚ K S*θp+algebraMap ℚ K P := by
      simp [evQ,θp,θ];ring
    rcases split_value (P,0,3*S,0,9) (by rw [he];exact hc.2 S P s r hd) with hs|⟨e,z,hz,hw⟩
    · rw [he] at hs
      exact Or.inr (reduce_quad hi _ plus_fo Plus.thetaEquiv θp Plus.thetaEquiv_root hd hs)
    · have hd' : X^2+C (-S)*X+C P ∣ V s r^2-(X^5+2187) := by
        simpa [U,F,sub_eq_add_neg,map_ofNat] using hd
      exact (plus_quad _ hd' e z hz (by simpa using hw)).elim

end FctCube10.Backward
end

section
-- QuinticLeaves
open NumberField Module IsDedekindDomain Polynomial
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureQuintic
noncomputable def bad : Set (HeightOneSpectrum ℤ) :=
  {v | (3:ℤ) ∈ v.asIdeal ∨ (5:ℤ) ∈ v.asIdeal}
theorem inertia_one (w : HeightOneSpectrum (𝓞 K)) (k : ℕ) (ha : A-k ∈ w.asIdeal) :
    w.asIdeal.inertiaDeg ℤ=1 := by
  let v := w.under ℤ
  let φ : (ℤ ⧸ v.asIdeal) →+* ((𝓞 K) ⧸ w.asIdeal) :=
    Ideal.quotientMap w.asIdeal (algebraMap ℤ (𝓞 K)) le_rfl
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,hz⟩ := reduce_inside w.asIdeal k ha x
    refine ⟨Ideal.Quotient.mk v.asIdeal z,?_⟩
    rw [show φ _ = _ from Ideal.quotientMap_mk,eq_comm,Ideal.Quotient.eq]
    exact hz
  have h0 : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  have : Finite (ℤ ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp h0
  have hcard : w.asIdeal.absNorm ≤ v.asIdeal.absNorm := by
    rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
    exact Nat.card_le_card_of_surjective φ hs
  have hn := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  have hp := w.asIdeal.inertiaDeg_pos ℤ
  refine le_antisymm ?_ hp
  apply (Nat.pow_le_pow_iff_right (show 1<v.asIdeal.absNorm by omega)).mp
  rw [pow_one,hn]
  exact hcard
theorem at_three (w : HeightOneSpectrum (𝓞 K)) (h : (3:ℤ) ∈ (w.under ℤ).asIdeal) :
    A-(0:ℕ) ∈ w.asIdeal := by
  rw [Nat.cast_zero,sub_zero]
  apply w.isPrime.mem_of_pow_mem (n:=5)
  rw [A5]
  change algebraMap ℤ (𝓞 K) (3:ℤ) ∈ w.asIdeal at h
  simpa using h
theorem at_five (w : HeightOneSpectrum (𝓞 K)) (h : (5:ℤ) ∈ (w.under ℤ).asIdeal) :
    A-(3:ℕ) ∈ w.asIdeal := by
  change algebraMap ℤ (𝓞 K) (5:ℤ) ∈ w.asIdeal at h
  rw [Nat.cast_ofNat]
  apply w.isPrime.mem_of_pow_mem (n:=5)
  rw [show (A-3)^5=5*(-3*A^4+18*A^3-54*A^2+81*A-48) by linear_combination A5]
  exact w.asIdeal.mul_mem_right _ (by simpa using h)
theorem bad_fibre (w : HeightOneSpectrum (𝓞 K)) (hw : w.under ℤ ∈ bad) :
    primesAbove ℤ (𝓞 K) {w.under ℤ} = {w} ∧ w.asIdeal.inertiaDeg ℤ = 1 := by
  have aux (p k : ℕ) (hp : Nat.Prime p) (h : (p:ℤ) ∈ (w.under ℤ).asIdeal)
      (H : ∀ z : HeightOneSpectrum (𝓞 K), (p:ℤ) ∈ (z.under ℤ).asIdeal → A-k ∈ z.asIdeal) :
      primesAbove ℤ (𝓞 K) {w.under ℤ} = {w} ∧ w.asIdeal.inertiaDeg ℤ = 1 := by
    refine ⟨?_,inertia_one w k (H w h)⟩
    have e (z : HeightOneSpectrum (𝓞 K)) (hz : (p:ℤ) ∈ (z.under ℤ).asIdeal) :
        z.asIdeal=Ideal.span {(p:𝓞 K),A-k} := by
      refine linear_eq z.isPrime hp ?_ k (H z hz)
      change algebraMap ℤ (𝓞 K) (p:ℤ) ∈ z.asIdeal at hz
      simpa using hz
    ext z
    rw [mem_primesAbove_singleton_iff,Set.mem_singleton_iff]
    exact ⟨fun hz => HeightOneSpectrum.ext ((e z (by rwa [hz])).trans (e w h).symm),
      fun he => by rw [he]⟩
  rcases hw with h|h
  · exact aux 3 0 (by decide) h at_three
  · exact aux 5 3 (by decide) h at_five
theorem norm_even_bad {z : Units.ModPow K 2} (hz : z ∈ N.ker)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.under ℤ ∈ bad) :
    w.valuationOfNeZeroMod 2 z = 1 := by
  obtain ⟨he,hi⟩ := bad_fibre w hw
  induction z using QuotientGroup.induction_on with
  | H u =>
    have h : (w.under ℤ).valuationOfNeZeroMod 2 (N u) = 1 := by
      rw [show N u = 1 from hz,map_one]
    rw [N,Units.ModPow.map_mk,valuationOfNeZeroMod_mk_eq_one_iff,
      toAdd_valuationOfNeZero_norm (𝓞 K),he,finsum_mem_singleton,hi,Nat.cast_one,one_mul] at h
    exact (valuationOfNeZeroMod_mk_eq_one_iff w 2 u).mpr h

end FctCube10.PureQuintic

namespace FctCube10.Backward
open PureQuintic

private theorem good_units {k : ℚ} (hk : k=2187 ∨ k= -2187) {t : K}
    (ht : t^5 = algebraMap ℚ K (-k))
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.under ℤ ∉ bad) :
    w.valuation K 5 = 1 ∧ w.valuation K t = 1 := by
  have h5 : (5 : 𝓞 K) ∉ w.asIdeal := by
    intro e;apply hw;right;change algebraMap ℤ (𝓞 K) 5 ∈ w.asIdeal;simpa using e
  have h3 : (3 : 𝓞 K) ∉ w.asIdeal := by
    intro e;apply hw;left;change algebraMap ℤ (𝓞 K) 3 ∈ w.asIdeal;simpa using e
  have hv : w.valuation K (3:K) = 1 := by
    simpa only [map_ofNat] using (w.valuation_eq_one_iff_notMem (K:=K)).mpr h3
  refine ⟨by simpa only [map_ofNat] using (w.valuation_eq_one_iff_notMem (K:=K)).mpr h5,?_⟩
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 5 ≠ (0:ℕ))).mp
  rw [← map_pow,ht,map_neg,Valuation.map_neg]
  rcases hk with hk|hk <;>
    simp only [hk,map_neg,map_ofNat,Valuation.map_neg,show (2187:K)=3^7 by norm_num,
      map_pow,hv,one_pow]

private theorem accept_signed {g : ℚ[X]} (hi : Irreducible g) (hm : g.Monic)
    (hf : g.natDegree=5) {t : K} (e : AdjoinRoot g ≃ₐ[ℚ] K)
    (he : e (AdjoinRoot.root g)=t)
    {A B : ℚ[X]} (ha : A.Monic) (hd : A.natDegree ≤ 2) (h : A ∣ B^2-g)
    {z : K} (hz : z = (-1:K)^A.natDegree * aeval t A)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), w.under ℤ ∉ bad →
      Cube10Local.squareValue (w.valuation K) z) : Accept z := by
  let : Fact (Irreducible g) := ⟨hi⟩
  have heA : e (AdjoinRoot.mk g A)=aeval t A := by
    rw [←AdjoinRoot.aeval_eq, ← he, ← AlgEquiv.coe_toAlgHom, aeval_algHom, AlgHom.comp_apply]
  have h0 : z ≠ 0 := by
    rw [hz,←heA]
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    intro hA
    have hx := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp
      ((map_eq_zero_iff e e.injective).mp hA)) ha.ne_zero
    omega
  let u := Units.mk0 z h0
  have hn : (u:Units.ModPow K 2) ∈ N.ker := by
    change N u = 1
    rw [N,Units.ModPow.map_mk,Units.ModPow.mk_eq_one_iff_isSquare]
    change IsSquare (Algebra.norm ℚ z)
    have hs := Clean.norm_signed_mk_isSquare hm hf ha hd h
    rw [←Algebra.norm_eq_of_algEquiv e, map_mul e,map_pow,map_neg,map_one,heA,←hz] at hs
    exact hs
  refine ⟨u,rfl,?_,hn⟩
  intro w _
  by_cases hw : w.under ℤ ∈ bad
  · exact norm_even_bad hn w hw
  · exact valuationOfNeZeroMod_square w u (hv w hw)

theorem all_charts {k : ℚ} (hk : k=2187 ∨ k= -2187) {t : K}
    (ht : t^5 = algebraMap ℚ K (-k))
    {g : ℚ[X]} (hg : F k = g) (hi : Irreducible g)
    (e : AdjoinRoot g ≃ₐ[ℚ] K) (he : e (AdjoinRoot.root g)=t) : Conditions k t := by
  have hm : g.Monic := hg ▸ Fm k
  have hf : g.natDegree=5 := hg ▸ Fd k
  constructor
  · intro x y hy
    have hd : X - C x ∣ (C y)^2-g := by
      rw [←hg,dvd_iff_isRoot,IsRoot,F,eval_sub,eval_pow,eval_add,eval_C,eval_pow,eval_X,eval_C,hy,sub_self]
    apply accept_signed hi hm hf e he (monic_X_sub_C x) (by simp) hd
    · simp
    · intro w hw
      obtain ⟨h5,hθ⟩ := good_units hk ht w hw
      exact Cube10Local.linear_pure (w.valuation K) (algebraMap ℚ K) t (y:=y) h5 hθ ht
        (by simpa only [sub_neg_eq_add] using hy)
  · intro S P s r hd
    rw [hg] at hd
    apply accept_signed hi hm hf e he (Um S P) (Ud S P).le hd
    · rw [Ud];simp [U]
    · intro w hw
      obtain ⟨h5,hθ⟩ := good_units hk ht w hw
      have hd' : Cube10Local.Quad (-S) P ∣ V s r^2-(X^5-C (-k)) := by
        simpa [Cube10Local.Quad,U,F,sub_eq_add_neg,←hg] using hd
      simpa [sub_eq_add_neg] using Cube10Local.quadratic_pure (w.valuation K)
        (algebraMap ℚ K) t h5 hθ ht hd'

theorem minus_leaf (x y : ℚ) (hy : y^2=x^5+(-(3^7))) : False := by
  have hc : Conditions (-2187) θ := all_charts (.inr rfl)
    (by simp only [neg_neg,map_ofNat,theta_five]) minus_fo irreducible_f thetaEquiv thetaEquiv_root
  apply no_minus hc x y
  norm_num at hy ⊢
  exact hy

theorem plus_leaf (x y : ℚ) (hy : y^2=x^5+3^7) : False := by
  have hc : Conditions 2187 Plus.θp := all_charts (.inl rfl)
    (by simp only [map_neg,map_ofNat,Plus.theta_five]) plus_fo Plus.irreducible_fp
      Plus.thetaEquiv Plus.thetaEquiv_root
  apply no_plus hc x y
  norm_num at hy ⊢
  exact hy

end FctCube10.Backward
end
