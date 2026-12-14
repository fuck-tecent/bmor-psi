import Mathlib
open Polynomial
noncomputable section
namespace FiMob
variable {K L : Type} [Field K] [Field L]
lemma unitOf {f : K[X]} (h : f ≠ 0) (d : f.natDegree = 0) : IsUnit f := by
  have e := eq_C_of_natDegree_eq_zero d
  rw [e] at h ⊢
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hz => h (by rw [hz,map_zero])))

lemma pull (φ : K[X] → L[X]) (hm : ∀ a b, φ (a*b) = φ a * φ b)
    (hz : φ 0 = 0) (hd : ∀ a, (φ a).natDegree = a.natDegree)
    (f : K[X]) (hs : Squarefree (φ f)) : Squarefree f := by
  intro g hg
  obtain ⟨a,rfl⟩ := hg
  rw [hm,hm] at hs
  have u := hs (φ g) (dvd_mul_right _ _)
  apply unitOf
  · intro e
    exact u.ne_zero (by rw [e,hz])
  · rw [← hd]
    exact natDegree_eq_zero_of_isUnit u

lemma back (f : K[X]) (d : f.natDegree ≤ 8) (hs : Squarefree (reflect 8 f))
    (he : 8 ≤ (reflect 8 f).natDegree) : Squarefree f ∧ 7 ≤ f.natDegree := by
  have hn : f ≠ 0 := fun h => by simp [h] at he
  constructor
  · intro g hg
    obtain ⟨a,ha⟩ := hg
    have gn : g ≠ 0 := by intro e; simp [ha,e] at hn
    have an : a ≠ 0 := by intro e; simp [ha,e] at hn
    have dg := d
    rw [ha,natDegree_mul (mul_ne_zero gn gn) an,natDegree_mul gn gn] at dg
    have eq : reflect 8 f =
        reflect g.natDegree g * reflect g.natDegree g * reflect (8-(g.natDegree+g.natDegree)) a := by
      rw [ha, ← reflect_mul g g le_rfl le_rfl, ← reflect_mul _ _ (by rw [natDegree_mul gn gn]) (by omega),
        Nat.add_sub_of_le (by omega : g.natDegree+g.natDegree ≤ 8)]
    rw [eq] at hs he
    have u := hs _ (dvd_mul_right _ _)
    have h := natDegree_mul_le (p := reflect g.natDegree g * reflect g.natDegree g)
      (q := reflect (8-(g.natDegree+g.natDegree)) a)
    rw [natDegree_eq_zero_of_isUnit (u.mul u)] at h
    have he' := natDegree_reflect_le (N := 8-(g.natDegree+g.natDegree)) (p := a)
    exact unitOf gn (by omega)
  · by_contra! h
    have e : reflect 8 f = X * X * reflect 6 f := by
      have h1 := reflect_mul (1 : K[X]) f (F := 2) (G := 6) (by simp) (by omega)
      rw [one_mul,reflect_one,pow_two] at h1
      exact h1
    rw [e] at hs
    have u := hs X (dvd_mul_right _ _)
    simpa using natDegree_eq_zero_of_isUnit u
def t (i : K) : K[X] := C i * (X-1)
def z (w : K) : K[X] := C w * (2*X-1)
def g (i c m x y r s : K) : K[X] :=
  C c * (1+t i^2)^2 -
    (C m*(1+t i^2) - C (2*x)*(C r*(1-t i^2)-C (2*s)*t i)
      - C (2*y)*(C s*(1-t i^2)+C (2*r)*t i))^2
def q (c m v u : K) : K[X] := C c * X^2 - (C v*X^2-C m*X+C u)^2
lemma gd (i c m x y r s : K) : (g i c m x y r s).natDegree ≤ 4 := by
  unfold g t
  compute_degree!
lemma qd (c m v u : K) (hv : v ≠ 0) : (q c m v u).natDegree = 4 := by
  unfold q
  compute_degree!
lemma td (i : K) (hi : i ≠ 0) : (t i).natDegree = 1 := by
  unfold t
  compute_degree!
lemma zd (w : K) (hw : w ≠ 0) (h2 : (2:K) ≠ 0) : (z w).natDegree = 1 := by
  unfold z
  compute_degree!
lemma reflSq (f : K[X]) (d : f.natDegree ≤ 2) :
    reflect 4 (f^2) = (reflect 2 f)^2 := by
  rw [pow_two,pow_two]; exact reflect_mul f f d d
lemma rt (i : K) (hi : i^2 = -1) : reflect 2 (t i ^ 2) = -(1-X)^2 := by
  have h : reflect 1 (t i) = C i * (1-X) := by
    rw [t,reflect_C_mul,reflect_sub,reflect_one_X,reflect_one,pow_one]
  have hd : (t i).natDegree ≤ 1 := by unfold t; compute_degree!
  rw [pow_two,show (2:ℕ) = 1+1 by decide,reflect_mul _ _ hd hd,h,← pow_two,mul_pow]
  simp [← map_pow,hi]
lemma rt' (i : K) : reflect 2 (t i) = C i * (X-X^2) := by
  have h : reflect 2 (X:K[X]) = X := by
    simpa using (reflect_mul (X:K[X]) 1 (F := 1) (G := 1) (by simp) (by simp))
  rw [t,reflect_C_mul,reflect_sub,h,reflect_one]
set_option maxHeartbeats 1600000 in
lemma ident (i c m x y r s : K) (hi : i^2 = -1) :
    (q c m (x-i*y) ((x+i*y)*(r^2+s^2))).comp (z (r+i*s)) =
    C (r+i*s)^2 * reflect 4 (g i c m x y r s) := by
  have hh : (1 + t i ^ 2).natDegree ≤ 2 := by unfold t; compute_degree!
  have hd : (C m*(1+t i^2) - C (2*x)*(C r*(1-t i^2)-C (2*s)*t i)
      - C (2*y)*(C s*(1-t i^2)+C (2*r)*t i)).natDegree ≤ 2 := by unfold t; compute_degree!
  have hI : (C i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  unfold q z g
  rw [reflect_sub, reflect_C_mul, reflSq _ hh, reflSq _ hd]
  simp only [add_comp,sub_comp,mul_comp,pow_comp,C_comp,X_comp,
    reflect_add,reflect_sub,reflect_C_mul,reflect_one,rt i hi,rt']
  simp only [
    map_add,map_mul,map_sub,map_pow,map_ofNat]
  have he : X^2 + (-(1-X)^2 : K[X]) = 2*X-1 := by ring
  rw [he]
  have hD : (C x-C i*C y)*((C r+C i*C s)*(2*X-1))^2 -
      C m*((C r+C i*C s)*(2*X-1)) + (C x+C i*C y)*(C r^2+C s^2) =
      -(C r+C i*C s)*(C m*(2*X-1) -
      2*C x*(C r*(X^2 - -(1-X)^2)-2*C s*(C i*(X-X^2))) -
      2*C y*(C s*(X^2 - -(1-X)^2)+2*C r*(C i*(X-X^2)))) := by
    have h3 : (C i)^3 = - C i := by rw [pow_succ,hI]; ring
    ring_nf
    simp only [hI,h3]
    ring
  rw [hD]
  ring
lemma pushZ (w : K) (hw : w ≠ 0) (h2 : (2:K) ≠ 0) (f : K[X]) (hs : Squarefree f) :
    Squarefree (f.comp (z w)) := by
  let a := C (2:K)⁻¹ * (C w⁻¹ * X + 1)
  have ha : a.natDegree = 1 := by
    unfold a
    compute_degree!
  have e : (z w).comp a = X := by
    unfold z a
    simp only [mul_comp,sub_comp,C_comp,X_comp,one_comp,ofNat_comp]
    have h : (↑(2:ℕ):K[X])*C (2:K)⁻¹ = 1 := by norm_num; rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ h2,map_one]
    have j : C w * C w⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hw,map_one]
    rw [← mul_assoc,h,one_mul,add_sub_cancel_right,← mul_assoc,j,one_mul]
  apply pull (fun p => p.comp a) (fun p q => mul_comp p q a) (zero_comp) (by
    intro p; rw [natDegree_comp,ha,mul_one])
  rwa [comp_assoc,e,comp_X]
lemma bridge (ι : L →+* K) (i w : K) (hi : i ≠ 0) (hw : w ≠ 0)
    (h2 : (2:K) ≠ 0) (f : L[X]) (P : K[X]) (hs : Squarefree P) (dp : P.natDegree = 8)
    (d : ((f.map ι).comp (t i)).natDegree ≤ 8)
    (he : P.comp (z w) = C w^4 * reflect 8 ((f.map ι).comp (t i))) :
    Squarefree f ∧ 7 ≤ f.natDegree ∧ f.natDegree ≤ 8 := by
  have sh := pushZ w hw h2 P hs
  have dd : (P.comp (z w)).natDegree = 8 := by rw [natDegree_comp,dp,zd w hw h2,mul_one]
  rw [he] at sh dd
  have hh := natDegree_mul_le (p := C w^4) (q := reflect 8 ((f.map ι).comp (t i)))
  rw [dd,natDegree_pow,natDegree_C,mul_zero,zero_add] at hh
  obtain ⟨sf,lo⟩ := back _ d (sh.squarefree_of_dvd (dvd_mul_left _ _)) hh
  have da (p : L[X]) : ((p.map ι).comp (t i)).natDegree = p.natDegree := by
    rw [natDegree_comp,natDegree_map,td i hi,mul_one]
  rw [da] at lo d
  refine ⟨?_,lo,d⟩
  exact pull (fun p => (p.map ι).comp (t i)) (by intros; rw [Polynomial.map_mul,mul_comp])
    (by simp) da f sf
end FiMob
end
open FiMob
set_option maxHeartbeats 1600000 in

theorem Conjectures.QuadraticPrimes.FiE1MobiusTransfer : (∀ (p : ℕ) [Fact p.Prime], 2 < p →
let V := ZMod p × ZMod p
let N := fun x : V => x.1^2 + x.2^2
∀ a : ZMod p, a ≠ 0 →
let b := fun x : V => a / N x
let T : Polynomial (ZMod p) := Polynomial.X
let H := 1 + T^2
let R := fun (w : V) => Polynomial.C w.1 * (1-T^2) - Polynomial.C (2*w.2)*T
let S := fun (w : V) => Polynomial.C w.2 * (1-T^2) + Polynomial.C (2*w.1)*T
let G := fun (s : ZMod p) (w x : V) =>
  Polynomial.C (4*b x*a/s) * H^2 -
    (Polynomial.C (N x+s-b x-a/s)*H - Polynomial.C (2*x.1)*R w - Polynomial.C (2*x.2)*S w)^2
∀ (K : Type) [Field K] [Algebra (ZMod p) K] (i : K), i^2 = -1 →
let ι := algebraMap (ZMod p) K
let u := fun x : V => ι x.1 + i * ι x.2
let v := fun x : V => ι x.1 - i * ι x.2
let Q := fun (u v a s : K) =>
  let b := a / (u*v)
  Polynomial.C (4*b*a/s) * Polynomial.X^2 -
    (Polynomial.C v * Polynomial.X^2 - Polynomial.C (s+u*v-b-a/s) * Polynomial.X + Polynomial.C (u*s))^2
∀ (x y w : V) (s : ZMod p), N x ≠ 0 → N y ≠ 0 → s ≠ 0 → N w = s →
  Squarefree (Q (u x) (v x) (ι a) (ι s) * Q (u y) (v y) (ι a) (ι s)) →
  let F := G s w x * G s w y
  Squarefree F ∧ 7 ≤ F.natDegree ∧ F.natDegree ≤ 8) := by
  intro p hp hp2 V N a ha b T H R S G K inst alg i hi ι u v Q x y w s hx hy hs hw hsq F
  have h2p : (2:ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hp2
    norm_num at h
    intro he
    simp [he] at h
  have nz {r : ZMod p} (h : r ≠ 0) : ι r ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne h
  have h2 : (2:K) ≠ 0 := by simpa only [map_ofNat] using (nz h2p)
  have hi0 : i ≠ 0 := by intro e; simp [e] at hi
  have norm (j : V) : u j * v j = ι (N j) := by
    dsimp only [u,v,N]
    rw [← sq_sub_sq,mul_pow,hi,map_add,map_pow,map_pow]
    ring
  have hw0 : u w ≠ 0 := left_ne_zero_of_mul (show u w * v w ≠ 0 by
    rw [norm,hw]; exact nz hs)
  let c := fun j => ι (4*b j*a/s)
  let m := fun j => ι (N j+s-b j-a/s)
  let P := fun j => Q (u j) (v j) (ι a) (ι s)
  let f := fun j => ((G s w j).map ι).comp (t i)
  have fp (j : V) : f j = g i (c j) (m j) (ι j.1) (ι j.2) (ι w.1) (ι w.2) := by
    dsimp only [f,G,H,R,S,T,g,c,m]
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_one,map_X,map_C,sub_comp,add_comp,mul_comp,pow_comp,X_comp,C_comp,one_comp]
    simp only [map_mul,map_ofNat]
  have qp (j : V) : P j = q (c j) (m j) (v j) (u j * ι s) := by
    dsimp only [P,Q,q,c,m,b]
    rw [norm,add_comm (ι s)]
    simp only [map_mul,map_div₀,map_sub,map_add,map_ofNat]
  have fd (j : V) : (f j).natDegree ≤ 4 := by rw [fp]; apply gd
  have pd (j : V) (hj : N j ≠ 0) : (P j).natDegree = 4 := by
    rw [qp]
    apply qd
    apply right_ne_zero_of_mul (a := u j)
    rw [norm]
    exact nz hj
  have link (j : V) : (P j).comp (z (u w)) = C (u w)^2 * reflect 4 (f j) := by
    rw [qp,fp,← hw,show ι (N w) = ι w.1 ^ 2 + ι w.2 ^ 2 by simp only [N,map_add,map_pow]]
    exact ident i _ _ _ _ _ _ hi
  apply bridge ι i (u w) hi0 hw0 h2 F (P x * P y) hsq
  · have dx := pd x hx
    have dy := pd y hy
    rw [natDegree_mul (by intro e; simp [e] at dx) (by intro e; simp [e] at dy),dx,dy]
    <;> norm_num
  · dsimp only [F]
    rw [Polynomial.map_mul,mul_comp]
    exact natDegree_mul_le.trans (Nat.add_le_add (fd x) (fd y))
  · dsimp only [F]
    rw [Polynomial.map_mul,mul_comp,mul_comp,link,link]
    change _ = _ * reflect (4+4) (f x * f y)
    rw [reflect_mul _ _ (fd x) (fd y)]
    ring
