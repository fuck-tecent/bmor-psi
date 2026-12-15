import Conjectures.Goldbach.Anon16Fermat7p11.Part14Cut

noncomputable section
namespace F711.HeightData.Geo
open Polynomial

open scoped Classical
namespace Newton
open AdjoinRoot

variable {n : ℕ} {q : L[X]} {W : Place}

def mat (q : L[X]) (f : Fin n → L[X]) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => (f i %ₘ q).coeff j

/-- The closure properties of the integral row span modulo q. Quantifying over
these predicates lets us apply row multilinearity without choosing coordinates
for integral linear combinations. -/
structure Closed (W : Place) (q : L[X]) (P : L[X] → Prop) : Prop where
  zero : P 0
  add : ∀ {f g}, P f → P g → P (f + g)
  scale : ∀ (c : W.val) {f}, P f → P (C (c : L) * f)
  eq : ∀ {f g}, mk q f = mk q g → P f → P g

/-- A bound on all minors persists when each row is replaced by an integral
linear combination. The induction set records the rows already replaced. -/
theorem transfer {ι : Type} (hm : q.Monic) (s : ι → L[X]) (r : W.val.ValueGroup)
    (b : ∀ i : Fin n → ι, W.val.valuation (mat q (s ∘ i)).det ≤ r)
    (g : Fin n → L[X])
    (h : ∀ P, Closed W q P → (∀ i, P (s i)) → ∀ i, P (g i)) :
    W.val.valuation (mat q g).det ≤ r := by
  suffices H : ∀ t : Finset (Fin n), ∀ f : Fin n → L[X],
      (∀ i ∈ t, f i = g i) → (∀ i ∉ t, ∃ j, f i = s j) →
      W.val.valuation (mat q f).det ≤ r from
    H Finset.univ g (by simp) (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro f _ hf
    choose i hi using fun j => hf j (Finset.notMem_empty _)
    rw [show f = s ∘ i from funext hi]
    exact b i
  | @insert i t hi ih =>
    intro f hg hf
    let M := mat q f
    let row := fun u : L[X] => fun j : Fin n => (u %ₘ q).coeff j
    let P := fun u => W.val.valuation (M.updateRow i (row u)).det ≤ r
    have hc : Closed W q P := by
      constructor
      · unfold P
        rw [Matrix.det_eq_zero_of_row_eq_zero i (by simp [row]),map_zero]
        exact zero_le
      · intro u v hu hv
        unfold P
        rw [show row (u+v) = row u + row v by ext; simp [row,add_modByMonic],
          Matrix.det_updateRow_add]
        exact (W.val.valuation.map_add _ _).trans (max_le hu hv)
      · intro c u hu
        unfold P
        rw [show row (C (c:L)*u) = (c:L) • row u by
              rw [← smul_eq_C_mul]; ext; simp [row,smul_modByMonic],
          Matrix.det_updateRow_smul,map_mul]
        exact (mul_le_of_le_one_left zero_le ((W.val.valuation_le_one_iff _).mpr c.prop)).trans hu
      · intro u v he hu
        unfold P
        rw [show row v = row u by unfold row; rw [modByMonic_eq_of_dvd_sub hm (mk_eq_mk.mp he.symm)]]
        exact hu
    have hs (j : ι) : P (s j) := by
      unfold P
      rw [show M.updateRow i (row (s j)) = mat q (Function.update f i (s j)) by
        ext k l; by_cases e : k = i <;> simp [M,mat,row,e]]
      apply ih
      · exact fun k hk => (Function.update_of_ne (ne_of_mem_of_not_mem hk hi) ..).trans
          (hg k (Finset.mem_insert_of_mem hk))
      intro k hk
      by_cases e : k = i
      · exact ⟨j,by simp [e]⟩
      rw [Function.update_of_ne e]
      exact hf k (by simp [e,hk])
    have hh := h P hc hs i
    unfold P at hh
    rw [← hg i (Finset.mem_insert_self ..),show row (f i) = M i from rfl,
      Matrix.updateRow_eq_self] at hh
    exact hh

theorem perm_bound (W : Place) (f : Fin n → L[X]) (i : Fin n → Fin n) :
    W.val.valuation (mat q (f ∘ i)).det ≤ W.val.valuation (mat q f).det := by
  by_cases hi : Function.Injective i
  · let e := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change W.val.valuation ((mat q f).submatrix e id).det ≤ _
    rw [Matrix.det_permute,map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he|he <;> simp [he]
  obtain ⟨j,k,he,hne⟩ := Function.not_injective_iff.mp hi
  rw [Matrix.det_zero_of_row_eq hne (by ext; simp [mat,he]),map_zero]
  exact zero_le

def fac (s : Divisor) := (s.map fun P => X - C P.1).prod

theorem fac_spec (s : Divisor) : (fac s).Monic ∧ (fac s).degree = ↑s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [fac]
  | cons P s ih =>
    rw [show fac (P ::ₘ s) = (X-C P.1)*fac s by simp [fac]]
    exact ⟨(monic_X_sub_C _).mul ih.1, by rw [degree_mul,degree_X_sub_C,ih.2,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm]⟩

/-- Remove one occurrence of x. In the basis 1, (X-x), (X-x)X, ... the
first column consists of h(x) followed by zeroes. The triangular change
back to coefficients has determinant one. -/
theorem step (x : L) (hm : q.Monic) (hd : q.degree = ↑n) (h : L[X])
    (g : Fin n → L[X]) :
    (mat ((X-C x)*q) (Fin.cons h (fun i => (X-C x)*g i) : Fin (n+1) → L[X])).det =
      h.eval x * (mat q g).det := by
  let z := X - C x
  let a := (h /ₘ z) %ₘ q
  let b : Fin (n+1) → L[X] := Fin.cons a fun i => g i %ₘ q
  let c : Fin (n+1) → L := Fin.cons (h.eval x) fun _ => 0
  let A : Matrix (Fin (n+1)) (Fin (n+1)) L :=
    Matrix.of fun i => Fin.cons (c i) (fun j : Fin n => (b i).coeff j)
  let B := mat (z*q) (Fin.cons h (fun i => z*g i) : Fin (n+1) → L[X])
  have hb (i) : (b i).degree < ↑n := by
    rw [← hd]
    cases i using Fin.cases <;> simp only [b,Fin.cons_zero,Fin.cons_succ,a] <;>
      exact degree_modByMonic_lt _ hm
  have he (i j) : B i j = (C (c i) + z*b i).coeff j := by
    have hz := (monic_X_sub_C x).mul hm
    have hl : (C (c i) + z*b i).degree < (z*q).degree := by
      rw [degree_mul,hd]
      apply (degree_add_le ..).trans_lt
      apply max_lt
      · apply degree_C_le.trans_lt
        simp only [z,degree_X_sub_C,← Nat.cast_one (R := WithBot ℕ),← Nat.cast_add]
        exact_mod_cast (show 0 < 1+n by omega)
      rw [degree_mul,show z.degree = 1 from degree_X_sub_C _]
      exact WithBot.add_lt_add_left (by simp) (hb i)
    unfold B mat
    rw [Matrix.of_apply,← (modByMonic_eq_self_iff hz).mpr hl]
    apply congrArg (fun p : L[X] => p.coeff j)
    apply modByMonic_eq_of_dvd_sub hz
    cases i using Fin.cases
    · simp only [Fin.cons_zero,c,b,a]
      refine ⟨h /ₘ z /ₘ q,?_⟩
      have e := h.modByMonic_add_div z
      rw [show h %ₘ z = C (h.eval x) from modByMonic_X_sub_C_eq_C_eval ..] at e
      rw [modByMonic_eq_sub_mul_div]
      linear_combination -e
    simp only [Fin.cons_succ,c,b,map_zero,zero_add,modByMonic_eq_sub_mul_div]
    rename_i i
    exact ⟨g i /ₘ q,by ring⟩
  have e : A.det = B.det := by
    let U : Matrix (Fin (n+1)) (Fin (n+1)) L :=
      Matrix.of fun i j => if i = j then 1 else if i.val = j.val+1 then -x else 0
    have hu : U.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      simp [U,ne_of_lt hij,show i.val ≠ j.val+1 by omega]
    have hm' : A * U = B := by
      ext i j
      rw [Matrix.mul_apply,Fin.sum_univ_succ,he]
      have hc : (b i).coeff n = 0 := coeff_eq_zero_of_degree_lt (hb i)
      have hs : (∑ k : Fin n, A i k.succ * U k.succ j) =
          (if j.val = 0 then 0 else (b i).coeff (j.val-1)) - x*(b i).coeff j := by
        simp only [U,A,Matrix.of_apply,Fin.cons_succ,mul_ite,mul_one,mul_zero,
          Fin.ext_iff,Fin.val_succ,Nat.succ.injEq]
        simp_rw [show ∀ k : Fin n,
            (if k.val+1 = j.val then (b i).coeff k else
              if k.val = j.val then (b i).coeff k * -x else 0) =
            (if k.val+1 = j.val then (b i).coeff k else 0) +
            (if k.val = j.val then (b i).coeff k * -x else 0) by
              intro k; split_ifs <;> first | omega | ring]
        rw [Finset.sum_add_distrib]
        have h₁ : (∑ k : Fin n, if k.val+1 = j.val then (b i).coeff k else 0) =
            if j.val = 0 then 0 else (b i).coeff (j.val-1) := by
          split
          · next hj => simp [hj]
          · next hj =>
              rw [Finset.sum_eq_single (⟨j.val-1,by omega⟩ : Fin n)]
              · simp [Nat.sub_add_cancel (show 1 ≤ j.val by omega)]
              · intro k _ hk; rw [ite_eq_right (by intro e; apply hk; ext; simp; omega)]
              simp
        rw [h₁]
        by_cases hj : j.val < n
        · rw [Finset.sum_eq_single (⟨j.val,hj⟩ : Fin n)]
          · simp; ring
          · intro k _ hk; rw [ite_eq_right (by intro e; apply hk; ext; simp; omega)]
          simp
        simp [show j.val = n by omega,hc,fun k : Fin n => ne_of_lt k.isLt]
      rw [hs]
      cases j using Fin.cases <;> simp [U,A,z,sub_mul,coeff_X_mul,coeff_C,Ne.symm (Fin.succ_ne_zero _)]
    rw [← hm', Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hu]
    simp [U]
  change B.det = _
  rw [← e,Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · simp only [A,Matrix.of_apply,Fin.cons_zero,c,Fin.val_zero,pow_zero,one_mul,
      Fin.succAbove_zero]
    rfl
  · intro i _ hi
    cases i using Fin.cases <;> simp [A,c] at *
  simp

abbrev G (W : Place) := Additive W.val.ValueGroupˣ
def loc (W : Place) : Logs →+ G W where
  toFun l := Additive.ofMul (l.toMul W)
  map_add' _ _ := rfl
  map_zero' := rfl

def lg (W : Place) (x : L) := loc W (value x)
def ht (W : Place) (P : Pt) := loc W (xlog P.1)

theorem lg_val {x : L} (hx : x ≠ 0) :
    ((lg W x).toMul).val = W.val.valuation x := level_val W hx

theorem lg_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg W (x*y) = lg W x + lg W y := by
  apply Additive.toMul.injective
  apply Units.ext
  change ((lg W (x*y)).toMul).val = ((lg W x).toMul).val * ((lg W y).toMul).val
  rw [lg_val (mul_ne_zero hx hy),lg_val hx,lg_val hy,map_mul]

theorem lg_one (W : Place) : lg W 1 = 0 := by
  have h := lg_mul (W := W) (one_ne_zero : (1:L) ≠ 0) one_ne_zero
  rw [mul_one] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem lg_pow {x : L} (hx : x ≠ 0) (m : ℕ) : lg W (x^m) = m • lg W x := by
  induction m with
  | zero => simp [lg_one]
  | succ m ih => rw [pow_succ,lg_mul (pow_ne_zero m hx) hx,ih,succ_nsmul]

def κ (P Q : Pt) := if P.1 = Q.1 then 2 * P.2 else P.1 - Q.1
def pair (W : Place) (P Q : Pt) := loc W (localPair P Q) - lg W (κ P Q)
def slope (T : L[X]) (P : Pt) := T /ₘ (X-C P.1)

theorem slope_spec (T : L[X]) (P : Pt) :
    (X-C P.1)*slope T P = T-C (T.eval P.1) := by
  rw [slope,X_sub_C_mul_divByMonic_eq_sub_modByMonic,modByMonic_X_sub_C_eq_C_eval]

def ev (W : Place) (T : L[X]) := eval₂RingHom (C.comp W.val.subtype) T

theorem ev_split (T : L[X]) (P : Pt) {t : W.val} (ht : (t:L) = T.eval P.1)
    (f : W.val[X]) :
    ∃ c : W.val, ∃ g : W.val[X],
    ev W T f = C (c:L) + (X-C P.1)*slope T P*ev W T g := by
  refine ⟨f.eval t, f /ₘ (X-C t),?_⟩
  have h := congrArg (ev W T) (f.modByMonic_add_div (X-C t))
  rw [modByMonic_X_sub_C_eq_C_eval,map_add,map_mul,map_sub] at h
  rw [← h,slope_spec,← ht]
  simp [ev,eval₂RingHom]

def cross (W : Place) (s : Divisor) :=
  (s.map fun P => (s.map (pair W P)).sum - pair W P P).sum

theorem cross_cons (W : Place) (P : Pt) (s : Divisor)
    (h : ∀ Q ∈ s, pair W Q P = pair W P Q) :
    cross W (P ::ₘ s) = cross W s + 2 • (s.map (pair W P)).sum := by
  simp only [cross,Multiset.map_cons,Multiset.sum_cons,add_sub_cancel_left]
  rw [show (s.map fun Q => pair W Q P + (s.map (pair W Q)).sum - pair W Q Q) =
      s.map (fun Q => pair W P Q + ((s.map (pair W Q)).sum - pair W Q Q)) by
        apply Multiset.map_congr rfl; intro Q hQ; rw [h Q hQ,add_sub_assoc],
      Multiset.sum_map_add]
  abel

/-- Build the Newton rows by peeling off one occurrence at a time. The new
common multiplier is h times the divided difference of T. At a repeated
root the divided difference specializes to the derivative. The last
identity doubles the determinant log so it can sum over ordered pairs. -/
theorem basis (W : Place) (s : Divisor) (T h : L[X])
    (hi : ∀ P ∈ s, T.eval P.1 ∈ W.val)
    (hh : ∀ P ∈ s, h.eval P.1 ≠ 0)
    (hs : ∀ P ∈ s, ∀ Q ∈ s, (X-C P.1)*(X-C Q.1) ∣ fac s →
      pair W Q P = pair W P Q ∧ (slope T P).eval Q.1 ≠ 0 ∧
      2 • pair W P Q = 2 • lg W ((slope T P).eval Q.1) + (ht W P + ht W Q)) :
    ∃ b : Fin s.card → L[X],
      (∀ i, ∃ f : W.val[X], b i = h * ev W T f) ∧
      (∀ R, Closed W (fac s) R → (∀ i, R (b i)) → ∀ f : W.val[X], R (h*ev W T f)) ∧
      (mat (fac s) b).det ≠ 0 ∧
      2 • lg W (mat (fac s) b).det + s.card • (s.map (ht W)).sum =
        2 • (s.map fun P => lg W (h.eval P.1)).sum + cross W s + (s.map (ht W)).sum := by
  induction s using Multiset.induction_on generalizing h with
  | empty =>
    refine ⟨fun _ => 0,fun i => Fin.elim0 (Multiset.card_zero ▸ i),?_,?_,?_⟩
    · intro R hR _ f
      apply hR.eq _ hR.zero
      rw [mk_eq_mk]; simp [fac]
    · simp [mat]
    simp [mat,cross,lg_one]
  | cons P s ih =>
    have hp := Multiset.mem_cons_self P s
    have mem (Q) (hq : Q ∈ s) : Q ∈ P ::ₘ s := Multiset.mem_cons_of_mem hq
    have hP (Q) (hq : Q ∈ s) := hs P hp Q (mem Q hq) (by
      rw [show fac (P ::ₘ s) = (X-C P.1) * fac s by simp [fac]]
      exact mul_dvd_mul_left _ (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hq)))
    let t : W.val := ⟨_,hi P hp⟩
    let z := X-C P.1
    let k := h*slope T P
    obtain ⟨b,hb,hR,hn,he⟩ := ih k (fun Q hq => hi Q (mem Q hq))
      (fun Q hq => by rw [show k = h*slope T P from rfl,eval_mul]; exact mul_ne_zero (hh Q (mem Q hq)) (hP Q hq).2.1)
      (fun Q hq U hu => hs Q (mem Q hq) U (mem U hu) ∘ fun hd => hd.trans (by simp [fac]))
    rw [Multiset.card_cons,show fac (P ::ₘ s) = z * fac s by simp [fac,z]]
    let d : Fin (s.card+1) → L[X] := Fin.cons h fun i => z * b i
    have de : (mat (z*fac s) d).det = h.eval P.1 * (mat (fac s) b).det :=
      step P.1 (fac_spec s).1 (fac_spec s).2 h b
    refine ⟨d,?_,?_,by rw [de]; exact mul_ne_zero (hh P hp) hn,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨1,by simp [d]⟩
      | succ i =>
        obtain ⟨f,hf⟩ := hb i
        refine ⟨(X-C t)*f,?_⟩
        have e : ev W T (X-C t) = z*slope T P := by
          rw [show z = X-C P.1 from rfl,slope_spec]
          simp [ev,eval₂RingHom,t]
        simp only [d,Fin.cons_succ,hf,k,map_mul,e]
        ring
    · intro R c hr f
      have cr : Closed W (fac s) (fun u => R (z*u)) := by
        refine ⟨by simpa using c.zero,?_,?_,?_⟩
        · intro u v hu hv; rw [mul_add]; exact c.add hu hv
        · intro a u hu; rw [mul_left_comm]; exact c.scale a hu
        · intro u v huv hu
          apply c.eq _ hu
          rw [mk_eq_mk,← mul_sub]
          exact mul_dvd_mul_left _ (mk_eq_mk.mp huv)
      obtain ⟨a,g,hg⟩ := ev_split T P (t := t) rfl f
      have e := hR _ cr (fun i => by simpa [d] using hr i.succ) g
      rw [hg,show h*(C (a:L)+(X-C P.1)*slope T P*ev W T g) =
        C (a:L)*h + z*(k*ev W T g) by unfold z k; ring]
      exact c.add (c.scale a (by simpa [d] using hr 0)) e
    rw [de,lg_mul (hh P hp) hn,cross_cons W P s (fun Q hq => (hP Q hq).1)]
    simp only [Multiset.map_cons,Multiset.sum_cons]
    have hs' : 2 • (s.map (pair W P)).sum =
        2 • (s.map fun Q => lg W (k.eval Q.1)).sum -
        2 • (s.map fun Q => lg W (h.eval Q.1)).sum +
        (s.card • ht W P + (s.map (ht W)).sum) := by
      rw [← Multiset.sum_map_nsmul,← Multiset.sum_map_nsmul,← Multiset.sum_map_nsmul,
        ← Multiset.sum_map_sub,← Multiset.sum_replicate,← Multiset.map_const',
        ← Multiset.sum_map_add,← Multiset.sum_map_add]
      congr 1
      apply Multiset.map_congr rfl
      intro Q hq
      rw [(hP Q hq).2.2,show k = h*slope T P from rfl,eval_mul,
        lg_mul (hh Q (mem Q hq)) (hP Q hq).2.1]
      abel
    rw [hs',succ_nsmul (n := s.card),smul_add s.card]
    rw [show 2 • (s.map fun Q => lg W (k.eval Q.1)).sum =
      2 • lg W (mat (fac s) b).det + s.card • (s.map (ht W)).sum -
      cross W s - (s.map (ht W)).sum by rw [he]; abel]
    abel

section Chart
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
def sec (f : R[X]) (x : R) := f /ₘ (X-C x)
theorem sec_id (f : R[X]) (x : R) :
    (X-C x)*sec f x = f-C (f.eval x) := by
  rw [sec,X_sub_C_mul_divByMonic_eq_sub_modByMonic,modByMonic_X_sub_C_eq_C_eval]

theorem sec_diag (f : R[X]) (x : R) : (sec f x).eval x = (derivative f).eval x := by
  have h := congrArg (fun g => (derivative g).eval x) (sec_id f x)
  simpa [derivative_mul] using h

theorem quadratic (i : R →+* A) (u v : A) (f : R[X]) (hv : v^2 = f.eval₂ i u)
    (b : R) (g : R[X]) : ∃ a d : R[X],
    g.eval₂ i (u + i b * v) = a.eval₂ i u + d.eval₂ i u * v := by
  induction g using Polynomial.induction_on with
  | C c => exact ⟨C c,0,by simp⟩
  | add g h hg hh =>
    obtain ⟨a,d,ha⟩ := hg
    obtain ⟨e,k,he⟩ := hh
    exact ⟨a+e,d+k,by rw [eval₂_add,ha,he,eval₂_add,eval₂_add]; ring⟩
  | monomial n c ih =>
    obtain ⟨a,d,ha⟩ := ih
    refine ⟨a*X+d*C b*f,d*X+a*C b,?_⟩
    rw [pow_succ,← mul_assoc,eval₂_mul,ha,eval₂_X]
    simp only [eval₂_mul,eval₂_add,eval₂_C,eval₂_X]
    rw [← hv]
    ring

theorem ideal_prod (φ : A →+* B) (s : Divisor) (I : Pt → Ideal A) (z : Pt → B)
    (h : ∀ P ∈ s, Ideal.map φ (I P) ≤ Ideal.span {z P}) :
    Ideal.map φ (s.map I).prod ≤ Ideal.span {(s.map z).prod} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,Ideal.map_mul,
      ← Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mul_mono (h P (Multiset.mem_cons_self ..))
      (ih fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ))

def etale (f : R[X]) (b u v x y : R) :=
  IsUnit ((x+b*y)-(u+b*v)) ∨ IsUnit (y+v+b*(sec f u).eval x)

theorem interpolate_aux [Algebra R A] (u v : A) (f : R[X]) (hv : v^2 = aeval u f)
    (gen : ∀ a : A, ∀ I : Ideal A, ∀ x y : R,
      u - algebraMap R A x ∈ I → v - algebraMap R A y ∈ I →
      ∃ c : R, a - algebraMap R A c ∈ I)
    (s : Divisor) (x y : Pt → R) (b : R) (hb : IsUnit b)
    (hy : ∀ P ∈ s, y P ^ 2 = f.eval (x P))
    (he : ∀ P ∈ s, ∀ Q ∈ s, etale f b (x P) (y P) (x Q) (y Q))
    (a : A) :
    ∃ g : R[X], a - aeval (u+algebraMap R A b*v) g ∈
      (s.map fun P => Ideal.span {u-algebraMap R A (x P), v-algebraMap R A (y P)}).prod := by
  let i := algebraMap R A
  let I (P : Pt) := Ideal.span {u-i (x P),v-i (y P)}
  have hu (P) : u-i (x P) ∈ I P := Ideal.subset_span (by simp)
  have hw (P) : v-i (y P) ∈ I P := Ideal.subset_span (by simp)
  have eq (P) : u+i b*v-i (x P+b*y P) = (u-i (x P))+i b*(v-i (y P)) := by
    rw [map_add,map_mul]; ring
  refine Interpolation.interpolate (R := R) (u+i b*v) I (fun P => x P+b*y P) s
    (fun P _ => ?_) (fun P _ a => gen a _ _ _ (hu P) (hw P)) ?_ a
  · rw [eq]; exact (I P).add_mem (hu P) ((I P).mul_mem_left _ (hw P))
  intro P hp Q hq
  rw [eq]
  let d := v+i (y P)+i b*aeval u (sec f (x P))
  apply Interpolation.secant _ _ _ d (v+i (y P)) _ (hb.map i)
  · have h := congrArg (aeval u) (sec_id f (x P))
    simp only [map_mul,map_sub,aeval_X,aeval_C,← hv,← hy P hp,map_pow] at h
    unfold d i
    linear_combination algebraMap R A b * h
  let π := Ideal.Quotient.mk (I Q)
  have h₁ : π u = π (i (x Q)) := Ideal.Quotient.eq.mpr (hu Q)
  have h₂ : π v = π (i (y Q)) := Ideal.Quotient.eq.mpr (hw Q)
  have hunit (w : A) (c : R) (hc : IsUnit c) (e : π w = π (i c)) :
      ∃ r, π (r*w) = 1 := by
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp hc
    exact ⟨i r,by rw [map_mul,e,← map_mul,← map_mul,hr,map_one,map_one]⟩
  rcases he P hp Q hq with hc|hc
  · obtain ⟨r,hr⟩ := hunit (u-i (x P)+i b*(v-i (y P))) _ hc (by
      rw [← eq,map_sub,map_add,map_mul,h₁,h₂,map_sub i,map_sub,map_add i,map_mul i,
        map_add π,map_mul π]; simp only [map_add,map_mul])
    exact ⟨0,r,Ideal.Quotient.eq.mp (by rw [zero_mul,zero_add]; exact (map_one π).trans hr.symm)⟩
  obtain ⟨r,hr⟩ := hunit d _ hc (by
    unfold d
    rw [map_add,map_add,map_mul,h₂,aeval_def,hom_eval₂,h₁]
    change _ + _ * eval₂ (π.comp i) ((π.comp i) (x Q)) _ = _
    rw [eval₂_at_apply]
    simp only [RingHom.comp_apply,map_add,map_mul])
  exact ⟨r,0,Ideal.Quotient.eq.mp (by rw [zero_mul,add_zero]; exact (map_one π).trans hr.symm)⟩

/-- Interpolate in the quadratic coordinate ring and push the result to B.
Each point ideal maps into the corresponding principal ideal (z P), so
the full product vanishes even when some of the factors coincide. -/
theorem interpolation (i : R →+* B) (U V : B) (f : R[X]) (hV : V^2 = f.eval₂ i U)
    (s : Divisor) (x y : Pt → R) (b : R) (hb : IsUnit b)
    (hy : ∀ P ∈ s, y P ^ 2 = f.eval (x P))
    (he : ∀ P ∈ s, ∀ Q ∈ s, etale f b (x P) (y P) (x Q) (y Q))
    (z : Pt → B) (hz : (s.map z).prod = 0)
    (hu : ∀ P ∈ s, z P ∣ U-i (x P))
    (hw : ∀ P ∈ s, z P ∣ V-i (y P))
    (c d : R[X]) :
    ∃ g : R[X], c.eval₂ i U + d.eval₂ i U * V = g.eval₂ i (U+i b*V) := by
  let m : R[X][X] := X^2-C f
  let A := AdjoinRoot m
  let j := (mk m).comp (C : R[X] →+* R[X][X])
  let : Algebra R A := (j.comp C).toAlgebra
  let u := j X
  let v := mk m X
  have hu' (g : R[X]) : aeval u g = j g := by
    rw [aeval_def]
    change eval₂ (j.comp C) (j X) g = _
    rw [← hom_eval₂,eval₂_C_X]
  have hv : v^2 = aeval u f := by
    rw [hu']
    exact sub_eq_zero.mp (by
      change (mk m X)^2 - mk m (C f) = 0
      rw [← map_pow,← map_sub]; exact mk_self)
  let φ := AdjoinRoot.lift (f := m) (eval₂RingHom i U) V
    (by rw [show m = X^2-C f from rfl,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hV]; exact sub_self _)
  have φj (g : R[X]) : φ (j g) = g.eval₂ i U := by
    unfold φ j; rw [RingHom.comp_apply,lift_mk,eval₂_C]; rfl
  have φi : φ.comp (algebraMap R A) = i := by
    ext r
    change φ (j (C r)) = i r
    rw [φj,eval₂_C]
  have φv : φ v = V := by unfold φ v; rw [lift_mk,eval₂_X]
  have φu : φ u = U := by rw [show u = j X from rfl,φj,eval₂_X]
  have gen (a : A) (I : Ideal A) (x y : R) (hx : u-algebraMap R A x ∈ I)
      (hy : v-algebraMap R A y ∈ I) : ∃ r : R, a-algebraMap R A r ∈ I := by
    let π := Ideal.Quotient.mk I
    let l := π.comp (algebraMap R A)
    have hx' : π u = l x := Ideal.Quotient.eq.mpr hx
    have hy' : π v = l y := Ideal.Quotient.eq.mpr hy
    obtain ⟨g,rfl⟩ := mk_surjective (g := m) a
    refine ⟨g.eval₂ (evalRingHom x) y,Ideal.Quotient.eq.mp ?_⟩
    change π (mk m g) = l _
    have ej : π.comp j = l.comp (evalRingHom x) := by
      ext r
      · simp only [RingHom.comp_apply,coe_evalRingHom,eval_C]; rfl
      · simp only [RingHom.comp_apply,coe_evalRingHom,eval_X]; exact hx'
    have eg : mk m g = g.eval₂ j v := by unfold j v; rw [← hom_eval₂,eval₂_C_X]
    rw [eg,hom_eval₂,ej,hy',hom_eval₂]
  obtain ⟨g,hg⟩ := interpolate_aux u v f hv gen s x y b hb hy he (j c+j d*v)
  refine ⟨g,sub_eq_zero.mp ?_⟩
  have t := ideal_prod φ s (fun P => Ideal.span
    {u-algebraMap R A (x P),v-algebraMap R A (y P)}) z (by
      intro P hp
      rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_le]
      have h (r) : φ (algebraMap R A r) = i r := DFunLike.congr_fun φi r
      simp only [map_sub,φu,φv,h,Set.insert_subset_iff,Set.singleton_subset_iff,
        SetLike.mem_coe,Ideal.mem_span_singleton]
      exact ⟨hu P hp,hw P hp⟩)
  have e := t (Ideal.mem_map_of_mem φ hg)
  rw [hz,Ideal.mem_span_singleton,zero_dvd_iff,map_sub,map_add,map_mul,
    φj,φj,φv,aeval_def,hom_eval₂,φi,map_add,map_mul,φu,φv,
    show φ (algebraMap R A b) = i b from DFunLike.congr_fun φi b] at e
  exact e

end Chart

def baseK := liftF.comp (Valuative.ground K)
def into (W : Place) : K →+* W.val := baseK.codRestrict W.val.toSubring W.prop

theorem trivial_val (W : Place) {a : K} (ha : a ≠ 0) :
    W.val.valuation (baseK a) = 1 :=
  (W.val.valuation_eq_one_iff (into W a)).mp ((isUnit_iff_ne_zero.mpr ha).map (into W))

/-- For any two coordinates cancellation excludes at most one ground scalar. -/
theorem generic (W : Place) (s : Multiset (L × L)) :
    ∃ b : K, b ≠ 0 ∧ ∀ z ∈ s,
      W.val.valuation (z.1 + baseK b*z.2) =
        max (W.val.valuation z.1) (W.val.valuation z.2) := by
  let v := W.val.valuation
  let bad (z : L × L) := {b : K | v (z.1 + baseK b*z.2) < max (v z.1) (v z.2)}
  have hf (z : L × L) : (bad z).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra h
    have ht := v.map_sub_lt ha hb
    rw [show z.1+baseK a*z.2-(z.1+baseK b*z.2) = baseK (a-b)*z.2 by rw [map_sub]; ring,
      map_mul,show v (baseK (a-b)) = 1 from trivial_val W (sub_ne_zero.mpr h),one_mul] at ht
    have hl : v z.2 < v z.1 := by simpa using ht
    have he : v (baseK a*z.2) < v z.1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
        ((W.val.valuation_le_one_iff _).mpr (W.prop a))) hl
    change v _ < _ at ha
    rw [v.map_add_eq_of_lt_left he,max_eq_left hl.le] at ha
    exact (lt_irrefl _ ha)
  obtain ⟨b,hb⟩ := ((s.toFinset.finite_toSet.biUnion (fun z _ => hf z)).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_iUnion,Finset.mem_coe,Multiset.mem_toFinset,
    not_or,not_exists] at hb
  refine ⟨b,hb.1,fun z hz => le_antisymm ?_ (not_lt.mp (hb.2 z hz))⟩
  exact (v.map_add _ _).trans (by rw [map_mul,trivial_val W hb.1,one_mul])

theorem rev2 {p : K[X]} (h : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  rw [reverse,reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr h),Nat.sub_zero,
    reverse,reflect_reflect]

theorem rev_irred {p : K[X]} (hp : Irreducible p) (h : p.coeff 0 ≠ 0) :
    Irreducible p.reverse := by
  have unit (q : K[X]) (hu : IsUnit q.reverse) (hq : q.coeff 0 ≠ 0) : IsUnit q := by
    obtain ⟨c,hc,e⟩ := Polynomial.isUnit_iff.mp hu
    rw [← rev2 hq,← e,reverse_C]
    exact hc.map _
  constructor
  · exact fun hu => hp.not_isUnit (unit p hu h)
  intro a b he
  have hz : (a*b).coeff 0 ≠ 0 := by rw [← he,coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp.ne_zero
  rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hz
  have e : p = a.reverse*b.reverse := by rw [← reverse_mul_of_domain,← he,rev2 h]
  exact (hp.isUnit_or_isUnit e).imp (fun ha => unit a ha (mul_ne_zero_iff.mp hz).1)
    (fun hb => unit b hb (mul_ne_zero_iff.mp hz).2)

def rev (p : K[X]) (r : K) := (taylor r p).reverse

theorem rev_spec {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 11) (r : K) :
    (X*rev p r).Separable ∧ (rev p r).coeff 0 ≠ 0 := by
  have h : Irreducible (taylor r p) := hp.map (taylorEquiv r)
  have hz : (taylor r p).coeff 0 ≠ 0 := by
    intro he
    have ha := (irreducible_X.dvd_irreducible_iff_associated h).mp (X_dvd_iff.mpr he)
    have e := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
    rw [natDegree_X,natDegree_taylor,hd] at e
    contradiction
  have h0 : (rev p r).coeff 0 ≠ 0 := by
    rw [rev,coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr h.ne_zero
  refine ⟨separable_X.mul (rev_irred h hz).separable ?_,h0⟩
  let f := rev p r
  rw [coeff_zero_eq_eval_zero] at h0
  have e := sec_id f 0
  rw [map_zero,sub_zero] at e
  refine ⟨-C (f.eval 0)⁻¹ * sec f 0,C (f.eval 0)⁻¹,?_⟩
  change _ + _ * f = _
  have h1 : C (f.eval 0)⁻¹ * C (f.eval 0) = 1 := by rw [← map_mul,inv_mul_cancel₀ h0,map_one]
  linear_combination h1 - C (f.eval 0)⁻¹ * e

theorem rev_eq {B : Type} [CommRing B] (i : K →+* B) {p : K[X]}
    (hd : p.natDegree = 11) (r : K) (x u : B) (h : (x-i r)*u = 1) :
    (X * rev p r).eval₂ i u = p.eval₂ i x * (u^6)^2 := by
  let : Invertible (x-i r) := ⟨u,(mul_comm ..).trans h,h⟩
  have e := eval₂_reverse_mul_pow i (x-i r) (taylor r p)
  rw [natDegree_taylor,hd,taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,sub_add_cancel] at e
  rw [eval₂_mul,eval₂_X,← e]
  change u * (rev p r).eval₂ i u = (rev p r).eval₂ i u * (x-i r)^11 * (u^6)^2
  rw [show (u^6)^2 = u^11*u by ring,← mul_assoc,mul_assoc _ ((x-i r)^11),← mul_pow,h,one_pow]
  ring

theorem smooth {R : Type} [CommRing R] [IsLocalRing R] {f : R[X]}
    (hf : f.Separable) (h₂ : IsUnit (2:R)) {u v x y : R}
    (hv : v^2 = f.eval u) (hx : ¬ IsUnit (x-u)) (hy : ¬ IsUnit (y-v))
    (he : ¬ IsUnit (y+v)) : IsUnit ((sec f u).eval x) := by
  let π := IsLocalRing.residue R
  have zero (a : R) (ha : ¬ IsUnit a) : π a = 0 :=
    not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha)
  have ex := zero _ hx
  rw [map_sub,sub_eq_zero] at ex
  have ev' : π v = 0 := by
    have h : π (2*v) = 0 := by
      rw [show 2*v = y+v-(y-v) by ring,map_sub,zero _ he,zero _ hy,sub_zero]
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (h₂.map π).ne_zero
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change π _ ≠ 0
  rw [← eval₂_hom,ex,eval₂_hom,sec_diag]
  intro h
  obtain ⟨a,b,e⟩ := hf
  have t := congrArg (fun g => π (eval u g)) e
  simp only [eval_add,eval_mul,eval_one,← hv,map_add,map_mul,map_one,map_pow,h,ev',
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at t
  exact zero_ne_one t

def Good (W : Place) (b u v : L) : Prop :=
  W.val.valuation (u+b*v) = max (W.val.valuation u) (W.val.valuation v)

theorem good_unit {b u v : W.val} (h : Good W b u v) (e : IsUnit u ∨ IsUnit v) :
    IsUnit (u+b*v) := by
  apply (W.val.valuation_eq_one_iff _).mpr
  change W.val.valuation ((u:L)+(b:L)*(v:L)) = 1
  rw [h]
  have le (x : W.val) := (W.val.valuation_le_one_iff _).mpr x.prop
  rcases e with e|e
  · rw [(W.val.valuation_eq_one_iff _).mp e,max_eq_left (le v)]
  rw [(W.val.valuation_eq_one_iff _).mp e,max_eq_right (le u)]

theorem choose_b (W : Place) (s : Divisor) (x y : Pt → W.val) (f : W.val[X])
    (hf : f.Separable) (hy : ∀ P ∈ s, (y P)^2 = f.eval (x P))
    (U V : L[X]) :
    ∃ b : W.val, IsUnit b ∧ ∀ P ∈ s, ∀ Q ∈ s,
      etale f b (x P) (y P) (x Q) (y Q) ∧
      Good W b ((x Q:L)-x P) ((y Q:L)-y P) ∧
      Good W b ((slope U P).eval Q.1) ((slope V P).eval Q.1) := by
  let a (p : Pt × Pt) : L × L := ((x p.2:L)-x p.1,(y p.2:L)-y p.1)
  let c (p : Pt × Pt) : L × L := ((y p.2:L)+y p.1,↑((sec f (x p.1)).eval (x p.2)))
  let d (p : Pt × Pt) := ((slope U p.1).eval p.2.1,(slope V p.1).eval p.2.1)
  let t := s.product s
  obtain ⟨k,hk,h⟩ := generic W (t.map a + t.map c + t.map d)
  let b := into W k
  refine ⟨b,(isUnit_iff_ne_zero.mpr hk).map (into W),?_⟩
  intro P hp Q hq
  have ht : (P,Q) ∈ t := Multiset.mem_product.mpr ⟨hp,hq⟩
  have ha := h (a (P,Q)) (by simp only [Multiset.mem_add]; exact Or.inl (Or.inl (Multiset.mem_map_of_mem _ ht)))
  have hc := h (c (P,Q)) (by simp only [Multiset.mem_add]; exact Or.inl (Or.inr (Multiset.mem_map_of_mem _ ht)))
  refine ⟨?_,ha,h (d (P,Q)) (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ ht)))⟩
  by_cases e : IsUnit (x Q-x P) ∨ IsUnit (y Q-y P)
  · left
    rw [show x Q+b*y Q-(x P+b*y P) = (x Q-x P)+b*(y Q-y P) by ring]
    exact good_unit ha e
  right
  apply good_unit (W := W) (b := b) (u := y Q+y P) (v := (sec f (x P)).eval (x Q)) hc
  by_cases hu : IsUnit (y Q+y P)
  · exact Or.inl hu
  have h2 : IsUnit (2:W.val) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:K) ≠ 0 by norm_num)).map (into W)
  exact Or.inr (smooth hf h2 (hy P hp) (not_or.mp e).1 (not_or.mp e).2 hu)

section Dist
variable (W : Place)

def rad (u v x y : L) : W.val.ValueGroup := max (W.val.valuation (u-x)) (W.val.valuation (v-y))
def norm2 (u v x y : L) : W.val.ValueGroup := W.val.valuation u * W.val.valuation x * (rad W u v x y)^2
def minors (u v x y : L) : W.val.ValueGroup := max (W.val.valuation (u*y-x*v)) (W.val.valuation (u*x*(u-x)))

lemma rad_symm (u v x y : L) : rad W u v x y = rad W x y u v := by
  rw [rad,rad,W.val.valuation.map_sub_swap,W.val.valuation.map_sub_swap v]

lemma norm_symm (u v x y : L) : norm2 W u v x y = norm2 W x y u v := by
  rw [norm2,norm2,rad_symm,mul_comm (W.val.valuation u)]

lemma minors_symm (u v x y : L) : minors W u v x y = minors W x y u v := by
  rw [minors,minors,W.val.valuation.map_sub_swap,map_mul,map_mul W.val.valuation (x*u),W.val.valuation.map_sub_swap u,mul_comm x,mul_comm x u]

lemma max_sq (a b : W.val.ValueGroup) : (max a b)^2 = max (a^2) (b^2) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ zero_le h _)]
  rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ zero_le h _)]

lemma sub_sq {a b : L} {c : W.val.ValueGroup} (ha : W.val.valuation a ^ 2 ≤ c) (hb : W.val.valuation b ^ 2 ≤ c) :
    W.val.valuation (a-b)^2 ≤ c := by
  apply (pow_le_pow_left₀ zero_le (W.val.valuation.map_sub a b) 2).trans
  rw [max_sq]
  exact max_le ha hb

lemma power2 {a : L} (ha : W.val.valuation a ≤ 1) : W.val.valuation a^2 ≤ W.val.valuation a := by
  rw [pow_two]; exact mul_le_of_le_one_left zero_le ha

lemma square_le {a b : W.val.ValueGroup} (h : a^2 ≤ b) (hb : b ≤ 1) : a ≤ 1 :=
  (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    (by rw [one_pow]; exact h.trans hb)

/-- When both points reduce to infinity, the Y difference dominates.
The minor of U and V detects its norm after projective rescaling. -/
lemma near {u v x y g h : L} (hu : W.val.valuation u < 1) (hx : W.val.valuation x < 1)
    (y0 : y ≠ 0) (hg : W.val.valuation g = 1) (hh : W.val.valuation h = 1)
    (hl : W.val.valuation (h-g) ≤ W.val.valuation (u-x))
    (hv : v^2 = u*g) (hy : y^2 = x*h) :
    W.val.valuation (u*y-x*v)^2 = norm2 W u v x y := by
  have h₁ : W.val.valuation v ^ 2 = W.val.valuation u := by rw [← map_pow,hv,map_mul,hg,mul_one]
  have h₂ : W.val.valuation y ^ 2 = W.val.valuation x := by rw [← map_pow,hy,map_mul,hh,mul_one]
  have hd : W.val.valuation (u-x) ≤ W.val.valuation (v-y) := by
    by_contra! e
    have t := W.val.valuation.map_add ((v-y)*(v+y)) (x*(h-g))
    have a : (v-y)*(v+y)+x*(h-g) = (u-x)*g := by linear_combination hv - hy
    rw [a,map_mul,hg,mul_one,map_mul,map_mul] at t
    apply (lt_irrefl _ (t.trans_lt (max_lt _ _)))
    · exact (mul_le_of_le_one_right zero_le ((W.val.valuation.map_add _ _).trans
        (max_le (square_le W h₁.le hu.le) (square_le W h₂.le hx.le)))).trans_lt e
    exact (mul_le_mul' le_rfl hl).trans_lt (by
      simpa using mul_lt_mul_of_pos_right hx (zero_le.trans_lt e))
  rw [norm2,rad,max_eq_right hd,← h₁,← h₂,← mul_pow,← mul_pow,← map_mul,← map_mul]
  by_cases e : v-y = 0
  · have eq := hd
    rw [e,map_zero] at eq
    have ex := sub_eq_zero.mp (W.val.valuation.zero_iff.mp (le_antisymm eq zero_le))
    rw [ex,sub_eq_zero.mp e]; simp
  have lt : W.val.valuation (v*x*(h-g)) < W.val.valuation (v*y*(v-y)) ∨ v = 0 := by
    by_cases ev : v = 0
    · exact .inr ev
    left
    rw [map_mul,map_mul,map_mul,map_mul,mul_assoc,mul_assoc]
    apply mul_lt_mul_of_pos_left _ (W.val.valuation.pos_iff.mpr ev)
    have ly : W.val.valuation y < 1 := (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
      (by rw [h₂,one_pow]; exact hx)
    apply lt_of_le_of_lt (mul_le_mul' le_rfl (hl.trans hd))
    apply mul_lt_mul_of_pos_right _ (W.val.valuation.pos_iff.mpr e)
    rw [← h₂,pow_two]
    simpa using mul_lt_mul_of_pos_right ly (W.val.valuation.pos_iff.mpr y0)
  have a : (u*y-x*v)*g = v*y*(v-y)+v*x*(h-g) := by linear_combination -y*hv + v*hy
  rcases lt with lt|ev
  · rw [← mul_one (W.val.valuation (u*y-x*v)),← hg,← map_mul,a,W.val.valuation.map_add_eq_of_lt_left lt]
  have eu := W.val.valuation.zero_iff.mp (show W.val.valuation u = 0 by rw [← h₁,ev]; simp)
  simp [ev,eu]

lemma minor_eq_aux {u v x y g h : L}
    (hu : W.val.valuation u ≤ 1) (hx : W.val.valuation x ≤ 1) (vu : u ≠ 0) (vx : x ≠ 0)
    (hg : W.val.valuation g ≤ 1) (hh : W.val.valuation h ≤ 1)
    (gu : W.val.valuation u < 1 → W.val.valuation g = 1) (gh : W.val.valuation x < 1 → W.val.valuation h = 1)
    (hl : W.val.valuation (h-g) ≤ W.val.valuation (u-x))
    (hv : v^2 = u*g) (hy : y^2 = x*h) (ho : W.val.valuation u ≤ W.val.valuation x) :
    minors W u v x y ^ 2 = norm2 W u v x y := by
  have h₁ : W.val.valuation v^2 ≤ W.val.valuation u := by rw [← map_pow,hv,map_mul]; exact mul_le_of_le_one_right zero_le hg
  have h₂ : W.val.valuation y^2 ≤ W.val.valuation x := by rw [← map_pow,hy,map_mul]; exact mul_le_of_le_one_right zero_le hh
  have hy1 := square_le W h₂ hx
  have hv1 := square_le W h₁ hu
  have hl' : W.val.valuation (u*x*(u-x))^2 ≤ norm2 W u v x y := by
    rw [map_mul,mul_pow,map_mul,mul_pow,norm2]
    exact mul_le_mul' (mul_le_mul' (power2 W hu) (power2 W hx))
      (pow_le_pow_left₀ zero_le (le_max_left ..) _)
  rw [minors,max_sq]
  rcases hu.eq_or_lt with e|e
  · have ex := le_antisymm hx (e ▸ ho)
    rw [map_mul W.val.valuation (u*x),map_mul W.val.valuation u x,norm2,e,ex,one_mul,one_mul,one_mul,rad,max_sq]
    have h₁' := W.val.valuation.map_sub ((u-x)*y) (x*(v-y))
    rw [show (u-x)*y-x*(v-y) = u*y-x*v by ring,map_mul,map_mul,ex,one_mul] at h₁'
    have h₂' := W.val.valuation.map_sub ((u-x)*y) (u*y-x*v)
    rw [show (u-x)*y-(u*y-x*v) = x*(v-y) by ring,map_mul,map_mul,ex,one_mul] at h₂'
    have a := mul_le_of_le_one_right (zero_le (a := W.val.valuation (u-x))) hy1
    rw [← max_sq,← max_sq]
    congr 1
    exact le_antisymm (max_le (h₁'.trans (max_le_max a le_rfl)) (le_max_left ..))
      (max_le (le_max_right ..) (h₂'.trans (max_le (a.trans (le_max_right ..)) (le_max_left ..))))
  rcases hx.eq_or_lt with ex|ex
  · have h₃ : W.val.valuation v ^ 2 = W.val.valuation u := by rw [← map_pow,hv,map_mul,gu e,mul_one]
    have hr : rad W u v x y = 1 := by
      rw [rad,W.val.valuation.map_sub_eq_of_lt_right (ex.symm ▸ e : W.val.valuation u < W.val.valuation x),ex,
        max_eq_left ((W.val.valuation.map_sub _ _).trans (max_le hv1 hy1))]
    have lt : W.val.valuation (u*y) < W.val.valuation (x*v) := by
      rw [map_mul,map_mul,ex,one_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy1)
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
      rw [h₃,pow_two]
      have hp : 0 < W.val.valuation u := W.val.valuation.pos_iff.mpr vu
      simpa using mul_lt_mul_of_pos_right e hp
    rw [max_eq_left (hl'.trans (le_of_eq (by
      rw [W.val.valuation.map_sub_eq_of_lt_right lt,map_mul,ex,one_mul,h₃,norm2,hr,ex]; simp)))]
    rw [W.val.valuation.map_sub_eq_of_lt_right lt,map_mul,ex,one_mul,h₃,norm2,hr,ex]; simp
  have y0 : y ≠ 0 := fun ey =>
    (mul_ne_zero vx (W.val.valuation.ne_zero_iff.mp ((gh ex).trans_ne one_ne_zero))) (by rw [← hy,ey]; simp)
  rw [near W e ex y0 (gu e) (gh ex) hl hv hy,max_eq_left hl']

def vec (u v x : L) : Axis → L
  | .inl i => u^6*x^i.val
  | .inr _ => v

def small (f g : Axis → L) (r : W.val.ValueGroup) := ∀ i j, W.val.valuation (f i*g j-g i*f j)^2 ≤ r

lemma shift_half (a b x y c d z : L) (hz : W.val.valuation z ≤ 1) (r : W.val.ValueGroup)
    (h : ∀ i : Fin 6, W.val.valuation (a*x^i.val*c-b*y^i.val*d)^2 ≤ r) (i : Fin 6) :
    W.val.valuation (a*(x+z)^i.val*c-b*(y+z)^i.val*d)^2 ≤ r := by
  suffices H : ∀ n m : ℕ, n+m < 6 →
      W.val.valuation (a*x^m*(x+z)^n*c-b*y^m*(y+z)^n*d)^2 ≤ r by
    simpa using H i.val 0 (by omega)
  intro n
  induction n with
  | zero => intro m hm; simpa using h ⟨m,by omega⟩
  | succ n ih =>
    intro m hm
    let f := fun k => a*x^k*(x+z)^n*c-b*y^k*(y+z)^n*d
    rw [show a*x^m*(x+z)^(n+1)*c-b*y^m*(y+z)^(n+1)*d = f (m+1)- -z*f m by
      unfold f; ring]
    apply sub_sq W (ih _ (by omega))
    rw [map_mul,W.val.valuation.map_neg]
    exact (pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le hz) 2).trans (ih m (by omega))

lemma shift (u v x y a b z : L) (hz : W.val.valuation z ≤ 1) (r : W.val.ValueGroup)
    (h : small W (vec u v a) (vec x y b) r) :
    small W (vec u v (a+z)) (vec x y (b+z)) r := by
  have hh (i j : Axis) :
      W.val.valuation (vec u v (a+z) i * vec x y b j - vec x y (b+z) i * vec u v a j)^2 ≤ r := by
    cases i with
    | inr i => exact h (.inr i) j
    | inl i => exact shift_half W _ _ a b _ _ z hz r (fun k => h (.inl k) j) i
  intro i j
  cases j with
  | inr j => exact hh i (.inr j)
  | inl j =>
    rw [mul_comm,mul_comm (vec x y (b+z) i)]
    apply shift_half W _ _ b a _ _ z hz r _ j
    intro k
    simpa only [vec,mul_comm] using hh i (.inl k)

lemma vpow {u x : L} (hu : W.val.valuation u ≤ 1) (hx : W.val.valuation x ≤ 1) (n : ℕ) :
    W.val.valuation (u^n-x^n) ≤ W.val.valuation (u-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1)-x^(n+1) = u^n*(u-x)+x*(u^n-x^n) by ring]
    apply (W.val.valuation.map_add _ _).trans
    rw [map_mul,map_mul,map_pow]
    exact max_le (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu))
      ((mul_le_of_le_one_left zero_le hx).trans ih)

lemma simple (u v x y : L) (hu : W.val.valuation u ≤ 1) (hx : W.val.valuation x ≤ 1) (hv : W.val.valuation v^2 ≤ W.val.valuation u)
    (hy : W.val.valuation y^2 ≤ W.val.valuation x) (he : minors W u v x y ^ 2 = norm2 W u v x y) :
    small W (vec u v u⁻¹) (vec x y x⁻¹) (norm2 W u v x y) := by
  have hp (z : L) (i : Fin 6) : z^6*(z⁻¹)^i.val = z*z^(5-i.val) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [← pow_succ',inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hz),← pow_add]
    congr 1; omega
  have vert (u v x y : L) (hu : W.val.valuation u ≤ 1) (hx : W.val.valuation x ≤ 1) (hv : W.val.valuation v^2 ≤ W.val.valuation u)
      (he : minors W u v x y ^ 2 = norm2 W u v x y) (k : ℕ) :
      W.val.valuation (u*u^k*y-x*x^k*v)^2 ≤ norm2 W u v x y := by
    rw [show u*u^k*y-x*x^k*v = u^k*(u*y-x*v)-x*v*(x^k-u^k) by ring]
    apply sub_sq W
    · rw [map_mul,map_pow]
      apply (pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le hu)) _).trans
      exact (pow_le_pow_left₀ zero_le (le_max_left ..) _).trans he.le
    rw [map_mul,map_mul,mul_pow,mul_pow,norm2,mul_comm (W.val.valuation u)]
    exact mul_le_mul' (mul_le_mul' (power2 W hx) hv) (pow_le_pow_left₀ zero_le
      ((vpow W hx hu _).trans (by rw [W.val.valuation.map_sub_swap]; exact le_max_left ..)) _)
  rintro (i|i) (j|j) <;> simp only [vec,hp]
  · let k := 5-i.val
    let l := 5-j.val
    rw [show u*u^k*(x*x^l)-x*x^k*(u*u^l) =
        u*x*((u^k-x^k)*x^l-x^k*(u^l-x^l)) by ring,map_mul,mul_pow,map_mul,mul_pow,norm2]
    apply mul_le_mul' (mul_le_mul' (power2 W hu) (power2 W hx))
    apply pow_le_pow_left₀ zero_le _ 2
    apply (W.val.valuation.map_sub _ _).trans
    rw [map_mul,map_mul,map_pow,map_pow]
    exact (max_le ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans (vpow W hu hx _))
      ((mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans (vpow W hu hx _))).trans
        (le_max_left ..)
  · exact vert u v x y hu hx hv he _
  · rw [mul_comm,mul_comm y,norm_symm]
    exact vert x y u v hx hu hy (by rw [minors_symm,norm_symm]; exact he) _
  · simp [mul_comm]

/-- Convert the original projective wedge to chart distance. Translation by
r and its inverse preserve the integral bounds. In translated coordinates
the minors of U with V and with U² attain the required maximum. -/
theorem wedge_formula {P Q : Pt} (hne : P ≠ Q) (r u v x y : L)
    (hr : W.val.valuation r ≤ 1)
    (up : u⁻¹ = P.1-r) (xq : x⁻¹ = Q.1-r)
    (up0 : u ≠ 0) (xq0 : x ≠ 0)
    (vp : v = u^6*P.2) (yq : y = x^6*Q.2)
    (hu : W.val.valuation u ≤ 1) (hx : W.val.valuation x ≤ 1) (hv : W.val.valuation v^2 ≤ W.val.valuation u) (hy : W.val.valuation y^2 ≤ W.val.valuation x)
    (he : minors W u v x y ^ 2 = norm2 W u v x y) :
    (W.val.valuation u^6*W.val.valuation x^6*((peak (wedge P Q)).toMul W).val)^2 = norm2 W u v x y := by
  rw [peak_val W (wedge_ne hne)]
  have equiv (c : W.val.ValueGroup) :
      (W.val.valuation u^6*W.val.valuation x^6*W.val.valuation (wedge P Q (pick W (wedge P Q))))^2 ≤ c ↔
        small W (vec u v P.1) (vec x y Q.1) c := by
    have a (i : Axis) : vec u v P.1 i = u^6*embedPt P i := by cases i <;> simp [vec,embedPt,vp]
    have b (i : Axis) : vec x y Q.1 i = x^6*embedPt Q i := by cases i <;> simp [vec,embedPt,yq]
    unfold small
    simp_rw [a,b,show ∀ i j, u^6*embedPt P i*(x^6*embedPt Q j)-
      x^6*embedPt Q i*(u^6*embedPt P j) = u^6*x^6*wedge P Q (i,j) by
        intro i j; unfold wedge; ring,map_mul W.val.valuation (u^6*x^6),map_mul W.val.valuation (u^6),map_pow]
    exact ⟨fun h i j => (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl
      (pick_le W (wedge P Q) (i,j))) _).trans h,fun h => h (pick W (wedge P Q)).1 (pick W (wedge P Q)).2⟩
  apply le_antisymm
  · rw [equiv]
    simpa only [up,xq,sub_add_cancel] using
      shift W u v x y _ _ r hr _ (simple W u v x y hu hx hv hy he)
  have a := shift W u v x y _ _ (-r) (by rwa [W.val.valuation.map_neg]) _ ((equiv _).mp le_rfl)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,← up,← xq] at a
  have i := a (.inl 5) (.inr ())
  have j := a (.inl 5) (.inl 4)
  have t (z : L) (hz : z ≠ 0) : z^6*(z⁻¹)^5 = z ∧ z^6*(z⁻¹)^4 = z^2 := by
    constructor <;> field_simp
  simp only [vec,show (5:Fin 6).val = 5 by rfl,show (4:Fin 6).val = 4 by rfl,
    (t u up0).1,(t u up0).2,(t x xq0).1,(t x xq0).2] at i j
  rw [show u*x^2-x*u^2 = -(u*x*(u-x)) by ring,W.val.valuation.map_neg] at j
  rw [← he,minors,max_sq]
  exact max_le i j

end Dist

variable {s : Divisor} {p : K[X]}

def idx (W : Place) (s : Divisor) := (mk (fac s)).comp (C.comp W.val.subtype)
theorem ev_mk (u : L[X]) (g : W.val[X]) :
    mk (fac s) (ev W u g) = g.eval₂ (idx W s) (mk (fac s) u) :=
  hom_eval₂ g (C.comp W.val.subtype) (mk (fac s)) u

/-- An integral chart on the support. U represents 1/(X-r) modulo the
support polynomial, V represents U⁶w, and T = U + bV separates the jets. -/
structure Data (W : Place) (s : Divisor) (w : L[X]) where
  r : L
  hr : r ∈ W.val
  U : L[X]
  V : L[X]
  x : Pt → W.val
  y : Pt → W.val
  f : W.val[X]
  g : W.val[X]
  fg : f = X*g
  g0 : IsUnit (g.eval 0)
  b : W.val
  hb : IsUnit b
  hx : ∀ P ∈ s, (x P : L) = U.eval P.1
  hy : ∀ P ∈ s, (y P : L) = V.eval P.1
  hp : ∀ P ∈ s, (y P : L) = (x P : L)^6*P.2
  size : ∀ P ∈ s, W.val.valuation (P.1-r) = max 1 (W.val.valuation P.1)
  inv : mk (fac s) ((X-C r)*U) = 1
  eqV : V = U^6*w
  curveEq : mk (fac s) (V^2) = mk (fac s) (ev W U f)
  onF : ∀ P ∈ s, y P ^ 2 = f.eval (x P)
  good : ∀ P ∈ s, ∀ Q ∈ s,
      etale f b (x P) (y P) (x Q) (y Q) ∧
      Good W b ((x Q:L)-x P) ((y Q:L)-y P) ∧
      Good W b ((slope U P).eval Q.1) ((slope V P).eval Q.1)

theorem evalCongr {P : Pt} (hP : P ∈ s) {a b : L[X]}
    (h : mk (fac s) a = mk (fac s) b) : a.eval P.1 = b.eval P.1 := by
  have d : X-C P.1 ∣ fac s := Multiset.dvd_prod (Multiset.mem_map_of_mem _ hP)
  have e := (dvd_iff_isRoot.mp (d.trans (mk_eq_mk.mp h))).eq_zero
  rwa [eval_sub,sub_eq_zero] at e

theorem invEval {P : Pt} (hP : P ∈ s) {r : L} {U : L[X]}
    (h : mk (fac s) ((X-C r)*U) = 1) :
    (P.1-r)*U.eval P.1 = 1 := by
  have e := evalCongr hP (h.trans (map_one _).symm)
  simpa using e

theorem inverse_poly (s : Divisor) (r : L) (hr : ∀ P ∈ s, P.1-r ≠ 0) :
    ∃ U, mk (fac s) ((X-C r)*U) = 1 := by
  have hn : (fac s).eval r ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp [fac]
    | cons P s ih =>
      rw [show fac (P ::ₘ s) = (X-C P.1)*fac s by simp [fac],eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp (hr P (Multiset.mem_cons_self ..))).symm)
        (ih fun Q hq => hr Q (Multiset.mem_cons_of_mem hq))
  refine ⟨sec (fac s) r * -C ((fac s).eval r)⁻¹,?_⟩
  rw [← mul_assoc,sec_id,map_mul,map_sub,mk_self,zero_sub,map_neg,neg_mul_neg,← map_mul,
    ← map_mul,mul_inv_cancel₀ hn,map_one,map_one]

lemma ev_val (u : L[X]) (g : W.val[X]) (z : W.val) (a : L)
    (he : (z:L) = u.eval a) : (ev W u g).eval a = (g.eval z : W.val) := by
  change (evalRingHom a) (eval₂ (C.comp W.val.subtype) u g) = W.val.subtype (g.eval z)
  rw [hom_eval₂,show (evalRingHom a).comp (C.comp W.val.subtype) = W.val.subtype by
    ext; simp,coe_evalRingHom,← he]
  exact eval₂_at_apply _ _

theorem data_exists (W : Place) (hp : Irreducible p) (hd : p.natDegree = 11)
    (a : ℕ → Pair p) : Nonempty (Data W (divisor a) (second a)) := by
  let s := divisor a
  let q := fac s
  obtain ⟨r,_,hr⟩ := generic W (s.map fun P => (P.1,-1))
  have size (P : Pt) (hP : P ∈ s) :
      W.val.valuation (P.1-baseK r) = max 1 (W.val.valuation P.1) := by
    simpa [sub_eq_add_neg,max_comm] using hr (P.1,-1) (Multiset.mem_map_of_mem _ hP)
  have ne (P) (hP : P ∈ s) : P.1-baseK r ≠ 0 :=
    W.val.valuation.pos_iff.mp (by rw [size P hP]; exact zero_lt_one.trans_le (le_max_left ..))
  obtain ⟨U,hu⟩ := inverse_poly s _ ne
  let V := U^6 * second a
  let g := (rev p r).map (into W)
  let f := X*g
  have e : mk q (V^2) = mk q (ev W U f) := by
    rw [ev_mk,show f = (X*rev p r).map (into W) by simp [f,g],eval₂_map]
    let i := (idx W s).comp (into W)
    have eq : i = (mk q).comp (C.comp baseK) := rfl
    have hi : (mk q X-i r)*mk q U = 1 := by
      change (mk q X-mk q (C (baseK r)))*mk q U = _
      rw [← map_sub,← map_mul]; exact hu
    rw [rev_eq i hd r _ _ hi,eq,← hom_eval₂,← eval₂_map,eval₂_C_X]
    have ec : mk q (curve p) = mk q (second a ^ 2) :=
      mk_eq_mk.mpr (by change fac (divisor a) ∣ _; rw [show fac (divisor a) = _ from divisor_prod a]; exact first_div a)
    change mk q ((U^6 * second a)^2) = mk q (curve p) * _
    rw [ec,mul_pow,map_mul,map_pow (mk q) (U^6),map_pow (mk q) U,mul_comm]
  have hx' (P) (hP : P ∈ s) : U.eval P.1 ∈ W.val := by
    apply (W.val.valuation_le_one_iff _).mp
    have h := congrArg W.val.valuation (invEval hP hu)
    rw [map_mul,size P hP,map_one] at h
    exact le_trans (le_mul_of_one_le_left zero_le (le_max_left ..)) h.le
  have pointsW (P : Pt) : ∃ x y : W.val, P ∈ s →
      (x:L) = U.eval P.1 ∧ (y:L) = V.eval P.1 ∧ y^2 = f.eval x := by
    by_cases hP : P ∈ s
    · let x : W.val := ⟨_,hx' P hP⟩
      have h := evalCongr hP e
      rw [eval_pow,ev_val _ _ x _ rfl] at h
      have hy' : V.eval P.1 ∈ W.val := by
        apply (W.val.valuation_le_one_iff _).mp
        apply square_le W le_rfl
        rw [← map_pow,h]; exact (W.val.valuation_le_one_iff _).mpr (f.eval x).prop
      exact ⟨x,⟨_,hy'⟩,fun _ => ⟨rfl,rfl,Subtype.ext h⟩⟩
    exact ⟨0,0,fun h => (hP h).elim⟩
  choose x y hxy using pointsW
  have hy := fun P hP => (hxy P hP).2.2
  have hf : f.Separable := by
    rw [show f = (X*rev p r).map (into W) by simp [f,g]]
    exact (rev_spec hp hd r).1.map
  obtain ⟨b,hb,hg⟩ := choose_b W s x y f hf hy U V
  refine ⟨baseK r,W.prop r,U,V,x,y,f,g,rfl,?_,b,hb,fun P hP => (hxy P hP).1,
    fun P hP => (hxy P hP).2.1,?_,size,hu,rfl,e,hy,hg⟩
  · rw [← coeff_zero_eq_eval_zero,show g = (rev p r).map (into W) from rfl,coeff_map]
    exact (isUnit_iff_ne_zero.mpr (rev_spec hp hd r).2).map _
  intro P hP
  rw [(hxy P hP).1,(hxy P hP).2.1,show V = U^6 * second a from rfl,eval_mul,eval_pow]
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hP
  rfl

variable {w : L[X]} {P Q : Pt}
namespace Data
variable (d : Data W s w)

def T := d.U + C (d.b:L)*d.V
def H := (X-C d.r)^10

theorem inv_x (hP : P ∈ s) : (P.1-d.r)*(d.x P:L) = 1 := by
  rw [d.hx P hP]; exact invEval hP d.inv

theorem nz (hP : P ∈ s) : (d.x P:L) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (d.inv_x hP)

theorem nz' (hP : P ∈ s) : P.1-d.r ≠ 0 :=
  left_ne_zero_of_mul_eq_one (d.inv_x hP)

theorem hv (hP : P ∈ s) : (d.y P:L)^2 = (d.x P:L) * (d.g.eval (d.x P) : W.val) := by
  have e := d.onF P hP
  rw [d.fg,eval_mul,eval_X] at e
  have t := congrArg W.val.subtype e
  rw [map_pow,map_mul] at t
  exact t

theorem hsize (hP : P ∈ s) : lg W (P.1-d.r) = ht W P := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [lg_val (d.nz' hP)]
  exact d.size P hP

theorem xsize (hP : P ∈ s) : lg W (d.x P) = -ht W P := by
  rw [← d.hsize hP,eq_neg_iff_add_eq_zero,add_comm,← lg_mul (d.nz' hP) (d.nz hP),
    d.inv_x hP,lg_one]

theorem integral (hP : P ∈ s) : d.T.eval P.1 ∈ W.val := by
  rw [T,eval_add,eval_mul,eval_C,← d.hx P hP,← d.hy P hP]
  exact W.val.add_mem _ _ (d.x P).prop (W.val.mul_mem _ _ d.b.prop (d.y P).prop)

theorem lip (g : W.val[X]) (a b : W.val) :
    W.val.valuation (W.val.subtype (g.eval a)-W.val.subtype (g.eval b)) ≤ W.val.valuation ((a:L)-b) := by
  obtain ⟨c,hc⟩ := sub_dvd_eval_sub a b g
  rw [← map_sub,hc,map_mul,map_mul]
  exact mul_le_of_le_one_right zero_le ((W.val.valuation_le_one_iff _).mpr c.prop)

theorem gval (P : Pt) (h : W.val.valuation (d.x P) < 1) :
    W.val.valuation (W.val.subtype (d.g.eval (d.x P))) = 1 := by
  have hl := lip d.g (d.x P) 0
  have h0 := (W.val.valuation_eq_one_iff _).mp d.g0
  have hh : W.val.valuation (W.val.subtype (d.g.eval (d.x P))-W.val.subtype (d.g.eval 0)) <
      W.val.valuation (W.val.subtype (d.g.eval 0)) := by
    change W.val.valuation (W.val.subtype (d.g.eval 0)) = 1 at h0
    rw [h0]; exact hl.trans_lt (by simpa using h)
  have e := W.val.valuation.map_add_eq_of_lt_right hh
  rw [sub_add_cancel] at e
  exact e.trans h0

theorem ysize (hP : P ∈ s) : W.val.valuation (d.y P)^2 ≤ W.val.valuation (d.x P) := by
  rw [← map_pow,d.hv hP,map_mul]
  exact mul_le_of_le_one_right zero_le ((W.val.valuation_le_one_iff _).mpr (d.g.eval (d.x P)).prop)

theorem minors_eq (hP : P ∈ s) (hQ : Q ∈ s) :
    minors W (d.x P) (d.y P) (d.x Q) (d.y Q) ^ 2 =
      norm2 W (d.x P) (d.y P) (d.x Q) (d.y Q) := by
  have le (a : W.val) := (W.val.valuation_le_one_iff _).mpr a.prop
  have a (P Q : Pt) (hp : P ∈ s) (hq : Q ∈ s) (h : W.val.valuation (d.x P) ≤ W.val.valuation (d.x Q)) :=
    minor_eq_aux W (le _) (le _) (d.nz hp) (d.nz hq) (le _) (le _)
      (d.gval P) (d.gval Q) ((lip d.g (d.x Q) (d.x P)).trans_eq (W.val.valuation.map_sub_swap _ _))
      (d.hv hp) (d.hv hq) h
  rcases le_total (W.val.valuation (d.x P)) (W.val.valuation (d.x Q)) with h|h
  · exact a P Q hP hQ h
  rw [minors_symm,norm_symm]; exact a Q P hQ hP h

theorem add_val (a b : G W) :
    ((a+b).toMul).val = a.toMul.val * b.toMul.val := rfl

theorem nval (a : G W) (n : ℕ) :
    ((n • a).toMul).val = a.toMul.val^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,add_val,ih,pow_succ]

theorem off (hP : P ∈ s) (hQ : Q ∈ s) (hne : P ≠ Q) :
    d.T.eval Q.1 - d.T.eval P.1 ≠ 0 ∧
    2 • loc W (localPair P Q) =
      2 • lg W (d.T.eval Q.1 - d.T.eval P.1) + (ht W P + ht W Q) := by
  have e := wedge_formula W hne d.r (d.x P) (d.y P) (d.x Q) (d.y Q)
    ((W.val.valuation_le_one_iff _).mpr d.hr) (inv_eq_of_mul_eq_one_left (d.inv_x hP))
    (inv_eq_of_mul_eq_one_left (d.inv_x hQ)) (d.nz hP) (d.nz hQ) (d.hp P hP) (d.hp Q hQ)
    ((W.val.valuation_le_one_iff _).mpr (d.x P).prop)
    ((W.val.valuation_le_one_iff _).mpr (d.x Q).prop)
    (d.ysize hP) (d.ysize hQ) (d.minors_eq hP hQ)
  have et : W.val.valuation (d.T.eval Q.1-d.T.eval P.1) =
      rad W (d.x P) (d.y P) (d.x Q) (d.y Q) := by
    rw [T,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,← d.hx P hP,← d.hx Q hQ,
      ← d.hy P hP,← d.hy Q hQ,rad_symm]
    rw [show (d.x Q:L)+d.b*(d.y Q:L)-((d.x P:L)+d.b*(d.y P:L)) =
      ((d.x Q:L)-d.x P)+d.b*((d.y Q:L)-d.y P) by ring]
    exact (d.good P hP Q hQ).2.1
  rw [norm2,← et] at e
  have hn : d.T.eval Q.1-d.T.eval P.1 ≠ 0 := by
    intro hz
    have hn := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 6 (W.val.valuation.ne_zero_iff.mpr (d.nz hP)))
      (pow_ne_zero 6 (W.val.valuation.ne_zero_iff.mpr (d.nz hQ))))
      ((peak (wedge P Q)).toMul W).ne_zero)
    exact hn (by rw [e,hz]; simp)
  have hl : 2 • (6 • lg W (d.x P) + 6 • lg W (d.x Q) + loc W (peak (wedge P Q))) =
      lg W (d.x P) + lg W (d.x Q) + 2 • lg W (d.T.eval Q.1-d.T.eval P.1) := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [nval,add_val,add_val,nval,nval,add_val,add_val,nval,lg_val (d.nz hP),
      lg_val (d.nz hQ),lg_val hn]
    exact e
  rw [d.xsize hP,d.xsize hQ] at hl
  refine ⟨hn,?_⟩
  rw [localPair,ite_eq_right hne,map_sub,map_nsmul,map_add]
  change 2 • (loc W (peak (wedge P Q))-5 • (ht W P+ht W Q)) = _
  rw [show 2 • lg W (d.T.eval Q.1-d.T.eval P.1) =
      2 • (6 • -ht W P+6 • -ht W Q+loc W (peak (wedge P Q))) -
      (-ht W P + -ht W Q) by rw [hl]; abel]
  abel

theorem derivCongr (hP : (X-C P.1)*(X-C P.1) ∣ fac s) {a b : L[X]}
    (h : AdjoinRoot.mk (fac s) a = AdjoinRoot.mk (fac s) b) :
    (derivative a).eval P.1 = (derivative b).eval P.1 := by
  obtain ⟨k,hk⟩ := hP.trans (mk_eq_mk.mp h)
  have e := congrArg (fun g => (derivative g).eval P.1) hk
  simpa [derivative_mul,sub_eq_zero] using e

theorem derivU (hP : P ∈ s) (h : (X-C P.1)*(X-C P.1) ∣ fac s) :
    (derivative d.U).eval P.1 = -(d.x P:L)^2 := by
  have e := derivCongr h (d.inv.trans (map_one _).symm)
  simp only [derivative_mul,map_sub,derivative_X,derivative_C,derivative_one,sub_zero,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_zero,← d.hx P hP] at e
  linear_combination (d.x P:L)*e - ((derivative d.U).eval P.1) * d.inv_x hP

theorem derivV (hP : P ∈ s) (h : (X-C P.1)*(X-C P.1) ∣ fac s) :
    2*(d.y P:L)*(derivative d.V).eval P.1 =
      ((derivative d.f).eval (d.x P) : W.val) * (derivative d.U).eval P.1 := by
  have e := derivCongr h d.curveEq
  have hf : ev W d.U d.f = (d.f.map W.val.subtype).comp d.U := by
    rw [comp,eval₂_map]; rfl
  rw [hf,derivative_comp,eval_mul,eval_comp,← d.hx P hP,derivative_map,
    ← eval₂_eq_eval_map,show (d.x P:L) = W.val.subtype (d.x P) from rfl,
    eval₂_at_apply,derivative_pow] at e
  change _ = W.val.subtype ((derivative d.f).eval (d.x P)) * _
  rw [d.hy P hP]
  simpa [eval_mul,mul_comm,mul_assoc,mul_left_comm] using e

/-- At a repeated root the curve relation holds to first order. The
étale condition makes 2V + b f′(U) a unit, so the slope of T contributes
four copies of the height after multiplication by 2y. -/
theorem diag (hP : P ∈ s) (h : (X-C P.1)*(X-C P.1) ∣ fac s) :
    (2*P.2) * (slope d.T P).eval P.1 ≠ 0 ∧
    lg W ((2*P.2) * (slope d.T P).eval P.1) = 4 • ht W P := by
  let c := d.y P+d.y P+d.b*(derivative d.f).eval (d.x P)
  have hc : IsUnit c := by
    have e := (d.good P hP P hP).1
    simpa only [etale,sub_self,not_isUnit_zero,sec_diag,false_or,c] using e
  have t : (d.x P:L)^6 * ((2*P.2) * (slope d.T P).eval P.1) =
      (c:L) * (-(d.x P:L)^2) := by
    have et : (slope d.T P).eval P.1 =
        (derivative d.U).eval P.1 + (d.b:L)*(derivative d.V).eval P.1 := by
      change (sec d.T P.1).eval P.1 = _
      rw [sec_diag,T,map_add,derivative_C_mul,eval_add,eval_mul,eval_C]
    have ec : (c:L) = (d.y P:L)+d.y P+(d.b:L)*↑((derivative d.f).eval (d.x P)) := rfl
    rw [et,ec,← d.derivU hP h]
    have ed := d.derivV hP h
    rw [d.hp P hP] at ed ⊢
    linear_combination (d.b:L) * ed
  have hval := congrArg W.val.valuation t
  rw [map_mul,map_mul W.val.valuation (c:L), (W.val.valuation_eq_one_iff _).mp hc,
    one_mul,W.val.valuation.map_neg,map_pow,map_pow] at hval
  have hn : (2*P.2) * (slope d.T P).eval P.1 ≠ 0 :=
    W.val.valuation.ne_zero_iff.mp (right_ne_zero_of_mul (hval.trans_ne
      (pow_ne_zero _ (W.val.valuation.ne_zero_iff.mpr (d.nz hP)))))
  have hl : 6 • lg W (d.x P) + lg W ((2*P.2) * (slope d.T P).eval P.1) =
      2 • lg W (d.x P) := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [add_val,nval,nval,lg_val (d.nz hP),lg_val hn]
    exact hval
  rw [d.xsize hP] at hl
  exact ⟨hn,by rw [eq_sub_of_add_eq' hl]; abel⟩

theorem sym_k (P Q : Pt) (eq : P.1 = Q.1 → P = Q) :
    lg W (κ Q P) = lg W (κ P Q) := by
  by_cases e : P.1 = Q.1
  · rw [eq e]
  rw [κ,κ,ite_eq_right e,ite_eq_right (Ne.symm e)]
  apply Additive.toMul.injective
  apply Units.ext
  rw [lg_val (sub_ne_zero.mpr e),lg_val (sub_ne_zero.mpr (Ne.symm e)),
    W.val.valuation.map_sub_swap]

theorem pair_eq (hP : P ∈ s) (hQ : Q ∈ s) (eq : P.1 = Q.1 → P = Q)
    (h : (X-C P.1)*(X-C Q.1) ∣ fac s) :
    pair W Q P = pair W P Q ∧ (slope d.T P).eval Q.1 ≠ 0 ∧
      2 • pair W P Q = 2 • lg W ((slope d.T P).eval Q.1) + (ht W P + ht W Q) := by
  refine ⟨by rw [pair,pair,localPair_comm,sym_k P Q eq],?_⟩
  by_cases e : P.1 = Q.1
  · obtain rfl := eq e
    obtain ⟨hn,he⟩ := d.diag hP h
    obtain ⟨hy,ht'⟩ := mul_ne_zero_iff.mp hn
    rw [lg_mul hy ht'] at he
    refine ⟨ht',?_⟩
    rw [pair,κ,ite_eq_left rfl,localPair,ite_eq_left rfl,map_nsmul]
    change 2 • (5 • ht W P-lg W (2*P.2)) = _
    rw [eq_sub_of_add_eq' he]
    abel
  have he := congrArg (eval Q.1) (slope_spec d.T P)
  simp only [eval_mul,eval_sub,eval_C,eval_X] at he
  obtain ⟨hn,hb⟩ := d.off hP hQ (fun h => e (congrArg Prod.fst h))
  rw [← he] at hn hb
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  rw [lg_mul h1 h2] at hb
  refine ⟨h2,?_⟩
  rw [pair,← sym_k P Q eq,κ,ite_eq_right (Ne.symm e),smul_sub,hb]
  abel

end Data

abbrev Ix := Fin 11 ⊕ Fin 5

def row (w : L[X]) : Ix → L[X]
  | .inl i => X^i.val
  | .inr i => w*X^i.val

variable {R : L[X] → Prop}
theorem Closed.shift (c : Closed W q R) (z A : L[X]) (r : L) (hr : r ∈ W.val)
    (n : ℕ) (h : ∀ i ≤ n, R (A*z^i)) : R (A*(z+C r)^n) := by
  induction n generalizing A with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have h₁ := ih (A*z) (fun i hi => by
      rw [mul_assoc,← pow_succ']; exact h (i+1) (by omega))
    have h₂ := c.scale ⟨r,hr⟩ (ih A (fun i hi => h i (by omega)))
    convert c.add h₁ h₂ using 1
    change _ = A*z*(z+C r)^n + C r*(A*(z+C r)^n)
    ring

/-- Integral reduction by a product of linear factors, one factor at a time. -/
theorem Closed.reduce (c : Closed W q R) (U A : L[X]) (s : Divisor) (x : Pt → W.val)
    (h : ∀ i < s.card, R (A*U^i))
    (e : AdjoinRoot.mk q (A*(s.map fun P => U-C (x P:L)).prod) = 0)
    (g : W.val[X]) : R (A * ev W U g) := by
  induction s using Multiset.induction_on generalizing A g with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,mul_one] at e
    exact c.eq (by rw [map_zero,map_mul,e,zero_mul]) c.zero
  | cons P s ih =>
    rw [Multiset.card_cons] at h
    rw [Multiset.map_cons,Multiset.prod_cons,← mul_assoc] at e
    have h₁ (i) (hi : i < s.card) : R (A*(U-C (x P:L))*U^i) := by
      have t := c.scale (-(x P)) (h i (by omega))
      change R (C (-(x P:L)) * _) at t
      convert c.add (h (i+1) (by omega)) t using 1
      rw [map_neg]; ring
    have h₂ := ih _ h₁ e (g /ₘ (X-C (x P)))
    have h₃ := c.scale (g.eval (x P)) (h 0 (by omega))
    have eq := congrArg (ev W U) (g.modByMonic_add_div (X-C (x P)))
    rw [modByMonic_X_sub_C_eq_C_eval,map_add,map_mul,map_sub] at eq
    have ec (t : W.val) : ev W U (C t) = C (t:L) := eval₂_C _ _
    have ex : ev W U X = U := eval₂_X _ _
    rw [← eq,ec,ex,ec]
    convert c.add h₃ h₂ using 1
    ring

namespace Data
variable (d : Data W s w)
def z := X-C d.r

theorem cancel (i n : ℕ) (hi : i ≤ n) :
    AdjoinRoot.mk (fac s) (d.z^n*d.U^i) = AdjoinRoot.mk (fac s) (d.z^(n-i)) := by
  rw [show d.z^n*d.U^i = d.z^(n-i)*(d.z*d.U)^i by rw [mul_pow,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel hi],map_mul,map_pow _ (d.z*d.U),z,d.inv,one_pow,mul_one]

theorem low_x (i : ℕ) (hi : i ≤ 10) :
    AdjoinRoot.mk (fac s) (d.H*d.U^i) = AdjoinRoot.mk (fac s) (1*d.z^(10-i)) := by
  rw [one_mul]; exact d.cancel i 10 hi

theorem low_y (i : ℕ) (hi : i ≤ 4) :
    AdjoinRoot.mk (fac s) (d.H*d.V*d.U^i) = AdjoinRoot.mk (fac s) (w*d.z^(4-i)) := by
  rw [d.eqV,show d.H*(d.U^6*w)*d.U^i = w*(d.z^10*d.U^(6+i)) by unfold H z; ring,
    map_mul,map_mul (AdjoinRoot.mk _) w,d.cancel (6+i) 10 (by omega),
    show 10-(6+i) = 4-i by omega]

theorem prod_zero :
    AdjoinRoot.mk (fac s) (s.map fun P => d.U-C (d.x P:L)).prod = 0 := by
  have e : fac s ∣ (s.map fun P => d.U-C (d.x P:L)).prod := by
    unfold fac
    suffices ∀ t : Divisor, (∀ P ∈ t, P ∈ s) →
        (t.map fun P => X-C P.1).prod ∣ (t.map fun P => d.U-C (d.x P:L)).prod from
      this s fun _ h => h
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons P t ih =>
      intro ht
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
      apply mul_dvd_mul _ (ih fun _ h => ht _ (Multiset.mem_cons_of_mem h))
      rw [d.hx P (ht P (Multiset.mem_cons_self ..))]
      exact X_sub_C_dvd_sub_C_eval
  exact mk_eq_zero.mpr e

/-- Reduce a polynomial in T to a(U) + V b(U), then reduce both degrees
below the support size. Multiplication by H clears the denominators. -/
theorem lower (hd : s.card ≤ 5) (c : Closed W (fac s) R) (h : ∀ i, R (row w i))
    (g : W.val[X]) : R (d.H * ev W d.T g) := by
  have eq : AdjoinRoot.mk (fac s) d.V ^ 2 = d.f.eval₂ (idx W s) (AdjoinRoot.mk (fac s) d.U) := by
    rw [← map_pow,d.curveEq,ev_mk]
  obtain ⟨a,b,e⟩ := quadratic _ _ _ _ eq d.b g
  have ha : R (d.H * ev W d.U a) := by
    apply c.reduce _ _ s d.x _ (by rw [map_mul,d.prod_zero,mul_zero])
    intro i hi
    apply c.eq (d.low_x i (by omega)).symm
    unfold z
    rw [sub_eq_add_neg,← map_neg]
    apply c.shift _ _ _ (W.val.toSubring.neg_mem d.hr)
    intro j hj; rw [one_mul]; exact h (.inl ⟨j,by omega⟩)
  have hb : R (d.H*d.V * ev W d.U b) := by
    apply c.reduce _ _ s d.x _ (by rw [map_mul,d.prod_zero,mul_zero])
    intro i hi
    apply c.eq (d.low_y i (by omega)).symm
    unfold z
    rw [sub_eq_add_neg,← map_neg]
    apply c.shift _ _ _ (W.val.toSubring.neg_mem d.hr)
    intro j hj; exact h (.inr ⟨j,by omega⟩)
  apply c.eq _ (c.add ha hb)
  rw [map_add,map_mul,map_mul,map_mul,map_mul,ev_mk,ev_mk,ev_mk,T,map_add,map_mul]
  rw [show AdjoinRoot.mk (fac s) (C (d.b:L)) = idx W s d.b from rfl,e]
  ring

/-- Integral interpolation puts every Mumford row in the scaled Newton span. -/
theorem upper (c : Closed W (fac s) R) (h : ∀ g : W.val[X], R (d.H * ev W d.T g))
    (i : Ix) : R (row w i) := by
  let m := AdjoinRoot.mk (fac s)
  let j := idx W s
  let z' (P : Pt) := m (X-C P.1)
  have h₁ : (s.map z').prod = 0 := by
    have t := map_multiset_prod m (s.map fun P => X-C P.1)
    rw [Multiset.map_map] at t
    exact t.symm.trans mk_self
  have h₂ (U : L[X]) (x : Pt → W.val) (e : ∀ P ∈ s, (x P:L) = U.eval P.1) (P) (hp : P ∈ s) :
      z' P ∣ m U-j (x P) := by
    change m (X-C P.1) ∣ m U - m (C (x P:L))
    rw [← map_sub,e P hp]
    exact map_dvd m X_sub_C_dvd_sub_C_eval
  have eq : m d.V ^ 2 = d.f.eval₂ j (m d.U) :=
    (map_pow m d.V 2).symm.trans (d.curveEq.trans (ev_mk _ _))
  have hh (a b : W.val[X]) : R (d.H*ev W d.U a + d.H*d.V*ev W d.U b) := by
    obtain ⟨g,hg⟩ := interpolation _ _ _ _ eq s d.x d.y d.b d.hb d.onF
      (fun P hp Q hq => (d.good P hp Q hq).1) z' h₁ (h₂ d.U d.x d.hx) (h₂ d.V d.y d.hy) a b
    apply c.eq _ (h g)
    rw [map_add,map_mul,map_mul,map_mul,map_mul,ev_mk,ev_mk,ev_mk,T,map_add,map_mul]
    change m d.H * g.eval₂ j (m d.U + j d.b * m d.V) =
      m d.H * a.eval₂ j (m d.U) + m d.H * m d.V * b.eval₂ j (m d.U)
    rw [← hg]; ring
  have ex (n : ℕ) : ev W d.U (X^n) = d.U^n := by rw [map_pow,show ev W d.U X = d.U from eval₂_X _ _]
  rcases i with i|i
  · rw [row,← one_mul (X^i.val),show (X:L[X]) = d.z+C d.r by unfold z; ring]
    apply c.shift _ _ _ d.hr
    intro k hk
    have hk' : k ≤ 10 := by omega
    have t := hh (X^(10-k)) 0
    rw [map_zero,mul_zero,add_zero,ex] at t
    apply c.eq _ t
    rw [d.low_x _ (by omega),Nat.sub_sub_self hk']
  rw [row,show (X:L[X]) = d.z+C d.r by unfold z; ring]
  apply c.shift _ _ _ d.hr
  intro k hk
  have hk' : k ≤ 4 := by omega
  have t := hh 0 (X^(4-k))
  rw [map_zero,mul_zero,zero_add,ex] at t
  apply c.eq _ t
  rw [d.low_y _ (by omega),Nat.sub_sub_self hk']
end Data

open Filter
variable {p : K[X]}

/-- The lifted remainder is determined by congruence and the strict degree
bound, which transfers along the eventual degree equality. -/
theorem rem_transfer (a : ℕ → Pair p) {u : ℕ → K[X]} {f : L[X]} (h : Bounded u f) :
    Tracks (fun n => u n %ₘ (a n).u) (f %ₘ first a) := by
  let r (n : ℕ) := u n %ₘ (a n).u
  have br (n) : (r n).natDegree ≤ 5 :=
    (natDegree_modByMonic_le _ (a n).monic).trans (a n).small
  have hr : Bounded r (collect 5 r) := ⟨tracks_collect br,5,br⟩
  have he : first a ∣ f-collect 5 r := (h.sub hr).dvd (tracks_first a) fun n => by
    unfold r; rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]; exact dvd_mul_right _ _
  have hm := (first_spec a).1
  rw [modByMonic_eq_of_dvd_sub hm he,(modByMonic_eq_self_iff hm).mpr _]
  · exact hr.tracks
  rw [degree_eq_natDegree hm.ne_zero,degree_lt_iff_coeff_zero]
  intro j hj
  rw [hr.tracks]
  change liftF (↑(fun n => (r n).coeff j) : F) = 0
  rw [← map_zero liftF]
  apply congrArg liftF
  apply Germ.coe_eq.mpr
  filter_upwards [(first_spec a).2.2] with n hn
  have hl := degree_modByMonic_lt (u n) (a n).monic
  rw [degree_eq_natDegree (a n).monic.ne_zero,hn,degree_lt_iff_coeff_zero] at hl
  exact hl j hj

theorem tracks_row (a : ℕ → Pair p) (i : Ix) :
    Tracks (fun n => (a n).row i) (row (second a) i %ₘ first a) := by
  have bx (j : ℕ) : Bounded (fun _ => (X:K[X])^j) (X^j) := by
    simpa [curve] using Bounded.const ((X:K[X])^j)
  have bv : Bounded (fun n => (a n).v) (second a) :=
    ⟨tracks_second a,5,fun n => (natDegree_le_natDegree (a n).rem.le).trans (a n).small⟩
  rcases i with i|i
  · exact rem_transfer a (bx i.val)
  exact rem_transfer a (bv.mul (bx i.val))

theorem det_cast (a : Pair p) (r : Rows) (h : a.u.natDegree = n) (hn : n ≤ 5) :
    detRows a r = (Matrix.of fun i j : Fin n =>
      (a.row (r (Fin.castLE hn i))).coeff j.val).det := by
  subst n; rfl

theorem det_transfer (a : ℕ → Pair p) (r : Rows) (he : (divisor a).card = n) (hn : n ≤ 5) :
    points (detRows ∘ a) r =
    (mat (fac (divisor a)) (row (second a) ∘ r ∘ Fin.castLE hn)).det := by
  let M : Matrix (Fin n) (Fin n) (ℕ → K) := Matrix.of fun i j k =>
    ((a k).row (r (Fin.castLE hn i))).coeff j.val
  have e : points (detRows ∘ a) r = specialize M.det := by
    apply congrArg liftF
    apply Germ.coe_eq.mpr
    filter_upwards [(first_spec a).2.2] with k hk
    let v : (ℕ → K) →+* K := Pi.evalRingHom _ k
    change detRows (a k) r = v M.det
    rw [v.map_det,det_cast _ r (hk.trans ((divisor_degree a).symm.trans he)) hn]
    rfl
  rw [e,specialize.map_det,show fac (divisor a) = first a from divisor_prod a]
  congr 1
  ext i j
  exact (tracks_row a (r (Fin.castLE hn i)) j).symm

theorem peak_compare (W : Place) (a : ℕ → Pair p) (b : Fin (divisor a).card → L[X])
    (hn : (mat (fac (divisor a)) b).det ≠ 0)
    (hl : ∀ R, Closed W (fac (divisor a)) R → (∀ i, R (row (second a) i)) → ∀ i, R (b i))
    (hu : ∀ R, Closed W (fac (divisor a)) R → (∀ i, R (b i)) → ∀ i, R (row (second a) i)) :
    loc W (peak (points (detRows ∘ a))) = lg W (mat (fac (divisor a)) b).det := by
  have hd : (divisor a).card ≤ 5 := (divisor_degree a).trans_le (first_spec a).2.1
  let v := W.val.valuation
  let t := points (detRows ∘ a)
  have he : v (t (pick W t)) = v (mat (fac (divisor a)) b).det := by
    apply le_antisymm
    · unfold t
      rw [det_transfer _ _ rfl hd]
      apply transfer (W := W) (fac_spec _).1 b _ (perm_bound W b)
      exact fun R c h i => hu R c h _
    apply transfer (W := W) (fac_spec _).1 (row (second a)) _ _ b hl
    intro i
    let r := Function.extend (Fin.castLE hd) i (fun _ => Sum.inl 0)
    have e : r ∘ Fin.castLE hd = i := funext fun k => (Fin.castLE_injective hd).extend_apply i (fun _ => Sum.inl 0) k
    have hb := pick_le W t r
    change v (points (detRows ∘ a) r) ≤ _ at hb
    rw [det_transfer _ r rfl hd,e] at hb
    exact hb
  have ht := v.ne_zero_iff.mp (he.trans_ne (v.ne_zero_iff.mpr hn))
  apply Additive.toMul.injective
  apply Units.ext
  change (level W (t (pick W t))).val = (lg W _).toMul.val
  rw [level_val W ht,lg_val hn]
  exact he

theorem lg_prod (W : Place) (s : Divisor) (f : Pt → L) (h : ∀ P ∈ s, f P ≠ 0) :
    (s.map f).prod ≠ 0 ∧ lg W (s.map f).prod = (s.map fun P => lg W (f P)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [lg_one]
  | cons P s ih =>
    have hn := h P (Multiset.mem_cons_self ..)
    obtain ⟨he,hg⟩ := ih fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ)
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,
      lg_mul hn he,hg]
    exact ⟨mul_ne_zero hn he,rfl⟩

/-- Removing one diagonal term per occurrence gives precisely the division
by 2y in delta and the diagonal height correction. -/
theorem cross_eq (W : Place) (s : Divisor) (h : ∀ P ∈ s, P.2 ≠ 0) :
    cross W s = loc W (total s s - (s.map fun P => value (delta s P)).sum) -
      5 • (s.map (ht W)).sum := by
  rw [cross,total,map_sub,map_multiset_sum,map_multiset_sum,Multiset.map_map,
      Multiset.map_map,← Multiset.sum_map_nsmul,← Multiset.sum_map_sub,← Multiset.sum_map_sub]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  let := charF
  have hn : 2*P.2 ≠ 0 := mul_ne_zero two_ne_zero (h P hP)
  have hk (Q : Pt) (_ : Q ∈ s) : κ P Q ≠ 0 := by
    unfold κ; split
    · exact hn
    exact sub_ne_zero.mpr (by assumption)
  obtain ⟨hp,he⟩ := lg_prod W s (κ P) hk
  have hδ : lg W (delta s P) + lg W (κ P P) = (s.map fun Q => lg W (κ P Q)).sum := by
    rw [← he,show κ P P = 2*P.2 by simp [κ]]
    change lg W ((s.map (κ P)).prod / (2*P.2)) + _ = _
    rw [← lg_mul (div_ne_zero hp hn) hn,div_mul_cancel₀ _ hn]
  have ht' : loc W (atPoint s P) = (s.map fun Q => loc W (localPair P Q)).sum := by
    rw [atPoint,map_multiset_sum,Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun Q _ => congrArg (loc W) (localPair_comm Q P))
  simp only [Function.comp_apply]
  rw [show pair W P = (fun Q => loc W (localPair P Q) - lg W (κ P Q)) from rfl,
    Multiset.sum_map_sub,← hδ,ht']
  dsimp only
  rw [show localPair P P = 5 • xlog P.1 by simp [localPair],
    map_nsmul]
  unfold lg ht
  abel

theorem same_x (a : ℕ → Pair p) (P : Pt) (hp : P ∈ divisor a) (Q : Pt) (hq : Q ∈ divisor a)
    (e : P.1 = Q.1) : P = Q := by
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hq
  change x = y at e
  rw [e]

theorem equality (p : K[X]) (hp : Irreducible p) (hd : p.natDegree = 11)
    (a : ℕ → Pair p) (W : Place) :
    loc W (2 • peak (points (detRows ∘ a)) -
      (16 - (first a).natDegree) • mass (divisor a)) =
    loc W (total (divisor a) (divisor a) -
      ((divisor a).map fun P => value (delta (divisor a) P)).sum) := by
  obtain ⟨d⟩ := data_exists W hp hd a
  let s := divisor a
  have hs : s.card ≤ 5 := (divisor_degree a).trans_le (first_spec a).2.1
  have hh (P : Pt) (hP : P ∈ s) : d.H.eval P.1 ≠ 0 := by
    rw [Data.H,eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (d.nz' hP)
  obtain ⟨b,hb,hR,hn,he⟩ := basis W s d.T d.H (fun _ h => d.integral h) hh
    (fun P hP Q hQ h => d.pair_eq hP hQ (same_x a P hP Q hQ) h)
  have low (R) (c : Closed W (fac s) R) (h : ∀ i, R (row (second a) i)) (i) : R (b i) := by
    obtain ⟨g,hg⟩ := hb i
    rw [hg]; exact d.lower hs c h g
  have hl := peak_compare W a b hn low (fun R c h => d.upper c (hR R c h))
  have hm : loc W (mass s) = (s.map (ht W)).sum := by
    rw [mass,map_multiset_sum,Multiset.map_map]; rfl
  have ha : (s.map fun P => lg W (d.H.eval P.1)).sum = 10 • (s.map (ht W)).sum := by
    rw [← Multiset.sum_map_nsmul]
    congr 1
    apply Multiset.map_congr rfl
    intro P hP
    rw [Data.H,eval_pow,eval_sub,eval_X,eval_C,lg_pow (d.nz' hP),d.hsize hP]
  rw [ha,cross_eq W s (fun P hP => (valid a P hP).1)] at he
  rw [map_sub,map_nsmul,map_nsmul,hl,← divisor_degree]
  change 2 • lg W (mat (fac s) b).det - (16-s.card) • loc W (mass s) = _
  rw [hm,sub_nsmul _ (show s.card ≤ 16 by omega),← sub_eq_add_neg,sub_sub_eq_add_sub,he]
  abel

end Newton

/-- Compare the evaluation lattice with the Newton basis at a single
place. Repeated support points carry their full multiplicities. -/
theorem determinant_at (p : K[X]) (hp : Irreducible p) (hd : p.natDegree = 11)
    (a : ℕ → Pair p) (W : Place) :
    ((2 • peak (points (detRows ∘ a)) -
      (16 - (first a).natDegree) • mass (divisor a) : Logs).toMul W).val =
    ((total (divisor a) (divisor a) -
      ((divisor a).map fun P => value (delta (divisor a) P)).sum).toMul W).val := by
  exact congrArg (fun z : Newton.G W => z.toMul.val) (Newton.equality p hp hd a W)

theorem determinant_law (p : K[X]) (hp : Irreducible p) (hd : p.natDegree = 11) :
    DetLaw p := by
  intro a
  apply Additive.toMul.injective
  funext W
  exact Units.ext (determinant_at p hp hd a W)

end F711.HeightData.Geo
end
