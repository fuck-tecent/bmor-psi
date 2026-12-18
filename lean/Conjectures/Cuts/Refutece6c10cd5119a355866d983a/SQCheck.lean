import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SQBits

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.SQ

variable {A B a b u v w x y z t p : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def part (n x : ℕ) := 0<x ∧ Squarefree x ∧ ∃ k : ℕ, n=x*k^2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma exists_part (hn : 0<A) : ∃ x, part A x := by
  induction A using Nat.strong_induction_on with
  | ind A ih =>
    by_cases hs : Squarefree A
    · exact ⟨A, hn, hs, 1, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,d⟩ := hs
    obtain ⟨M,rfl⟩ := d
    have hm := Nat.pos_of_mul_pos_left hn
    have l : M < p*p*M := by
      have e := Nat.mul_le_mul_right M (Nat.mul_le_mul hp.two_le hp.two_le)
      omega
    obtain ⟨x,hx,s,k,r⟩ := ih M l hm
    exact ⟨x,hx,s,p*k,by rw [r];ring⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma odd_support (hp : p.Prime) (hA : 0<A) (hB : 0<B) (ha : 0<a) (ht : 0<t)
    (h : part A x) (d : p∣x) (e : A*B=a*t^2) : p∣a ∨ p∣B := by
  by_contra! no
  obtain ⟨hx,hs,k,r⟩ := h
  have hk : 0<k := Nat.pos_of_ne_zero (by rintro rfl; simp [r] at hA)
  have u := hp.factorization_pos_of_dvd hx.ne' d
  have v := (Nat.squarefree_iff_factorization_le_one hx.ne').mp hs p
  have eq := congrArg (fun m : ℕ => m.factorization p) e
  rw [Nat.factorization_mul hA.ne' hB.ne',Nat.factorization_mul ha.ne' (pow_ne_zero _ ht.ne'),
    r,Nat.factorization_mul hx.ne' (pow_ne_zero _ hk.ne'),Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd no.1,Nat.factorization_eq_zero_of_not_dvd no.2] at eq
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma sf_support (hx : part A x) (ha : 0<a)
    (f : ∀ p : ℕ, p.Prime → p∣x → p∣a) : x∣a := by
  apply (Nat.factorization_le_iff_dvd hx.1.ne' ha.ne').mp
  intro p
  by_cases h : p.Prime ∧ p∣x
  · exact ((Nat.squarefree_iff_factorization_le_one hx.1.ne').mp hx.2.1 p).trans
      (h.1.factorization_pos_of_dvd ha.ne' (f _ h.1 h.2))
  · simp only [(Nat.factorization_eq_zero_iff x p).mpr (show ¬p.Prime ∨ ¬p∣x ∨ x=0 by tauto),
      Nat.zero_le]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma from_pair (e : u^2=w^2+a*t^2) (_hw : 0<w) (ha : 0<a) (ht : 0<t) :
    w<u ∧ (u+w)*(u-w)=a*t^2 := by
  have l : w<u := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    have : 0<a*t^2 := by positivity
    omega
  constructor
  · exact l
  have r := Nat.sub_add_cancel l.le
  generalize u-w = q at r ⊢
  rw [←r] at e ⊢
  nlinarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma cop_pair (e : u^2=w^2+a*t^2) (hc : w.Coprime t) : u.Coprime t := by
  apply Nat.coprime_of_dvd
  intro p hp du dt
  have uu := dvd_pow du (by decide : 2 ≠ 0)
  rw [e] at uu
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_pow dt (by decide : 2 ≠ 0)) a)).mpr uu),dt⟩) hc

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma bound_part (ha : 0<a) (ht : 0<t) (hc : w.Coprime t) (hA : 0<A) (hB : 0<B)
    (h : part A x) (e : A*B=a*t^2) (f : A=B+2*w ∨ B=A+2*w) : x∣2*a := by
  apply sf_support h (by positivity)
  intro p hp d
  by_contra no
  obtain ⟨d2,da⟩ := not_or.mp (mt hp.dvd_mul.mpr no)
  have db := (odd_support hp hA hB ha ht h d e).resolve_left da
  have dA : p∣A := by obtain ⟨k,r⟩ := h.2.2; rw [r]; exact dvd_mul_of_dvd_left d _
  have dt : p∣t := by
    have d1 := dvd_mul_of_dvd_left dA B
    rw [e] at d1
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp d1).resolve_left da)
  have dw : p∣2*w := by
    rcases f with g|g
    · rw [g] at dA
      exact (Nat.dvd_add_iff_right db).mpr dA
    · rw [g] at db
      exact (Nat.dvd_add_iff_right dA).mpr db
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,(hp.dvd_mul.mp dw).resolve_left d2,dt⟩) hc

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma partner (ha : 0<a) (ht : 0<t) (hx : part A x) (hy : part B y)
    (e : A*B=a*t^2) : (x*y*a).sqrt^2 = x*y*a := by
  obtain ⟨r,h⟩ := hx.2.2
  obtain ⟨s,g⟩ := hy.2.2
  have e' : (a*t)^2 = (r*s)^2*(x*y*a) := by
    rw [h,g] at e
    calc
      _ = a*(a*t^2) := by ring
      _ = _ := by rw [←e];ring
  have d : r*s ∣ a*t := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨_,e'⟩
  obtain ⟨z,eq⟩ := d
  have hpos : 0< r*s := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at eq
    exact (Nat.mul_pos ha ht).ne' eq
  rw [eq,mul_pow] at e'
  have he := Nat.eq_of_mul_eq_mul_left (pow_pos hpos 2) e'
  rw [←he,sq z,Nat.sqrt_eq,sq]

end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

variable {m p a b x y z f g u v w t A B : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def divisors (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter fun x => 0<x && n % x==0 &&
    (List.range (x.sqrt+1)).all (fun j => j<2 || x % (j*j)!=0)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def linked (a x : ℕ) : List ℕ :=
  (divisors (2*a)).filter fun f => (x*f*a).sqrt^2 == x*f*a

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma member (h : part A x) (ha : 0<a) (d : x∣a) : x∈divisors a := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ha d)),?_⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨decide_eq_true h.1,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd d)⟩,?_⟩
  intro j _
  by_cases hj : j<2
  · simp [hj]
  · have : x % (j*j)≠0 := by
      intro e
      have hz : IsUnit j := h.2.1 j (Nat.dvd_of_mod_eq_zero e)
      rw [Nat.isUnit_iff] at hz
      omega
    simp [this]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma both (ha : 0<a) (ht : 0<t) (hw : 0<w) (hc : w.Coprime t)
    (e : u^2=w^2+a*t^2) (x1 : part (u+w) x) (x2 : part (u-w) f) :
    x∈divisors (2*a) ∧ f∈linked a x := by
  obtain ⟨l,h⟩ := from_pair e hw ha ht
  have eq : u+w=u-w+2*w := by omega
  exact ⟨member x1 (by positivity) (bound_part ha ht hc (by omega) (by omega) x1 h (.inl eq)),
    List.mem_filter.mpr ⟨member x2 (by positivity) (bound_part ha ht hc (by omega) (by omega)
      x2 (by rw [mul_comm];exact h) (.inr eq)),beq_iff_eq.mpr (partner ha ht x1 x2 h)⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def roots (m r : ℕ) : List ℕ := (List.range m).filter fun x => x*x % m == r

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma root_mem (hm : 0< m) (e : u^2=w^2+a*t^2) :
    u % m ∈ roots m (((w % m)^2+a*(t % m)^2) % m) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hm),beq_iff_eq.mpr ?_⟩
  rw [←sq]
  have eu := (Nat.mod_modEq u m).pow 2
  rw [e] at eu
  exact eu.trans (((Nat.mod_modEq w m).pow 2).add (((Nat.mod_modEq t m).pow 2).mul_left a)).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def rows (a b m p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).flatMap fun w =>
  (List.range m).flatMap fun t =>
  if w % p=0 ∧ t % p=0 then [] else
  (roots m ((w^2+a*t^2) % m)).flatMap fun u =>
  (roots m ((w^2+b*t^2) % m)).map fun v => (u,v,w)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem mem_rows (hm : 0< m) (hp : p.Prime) (d : p∣m)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) (hc : w.Coprime t) :
    (u % m,v % m,w % m) ∈ rows a b m p := by
  apply List.mem_flatMap.mpr
  refine ⟨w % m,List.mem_range.mpr (Nat.mod_lt _ hm),List.mem_flatMap.mpr
    ⟨t % m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  have no : ¬(w % m % p=0 ∧ t % m % p=0) := by
    rw [Nat.mod_mod_of_dvd w d,Nat.mod_mod_of_dvd t d]
    exact fun z => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mod_eq_zero z.1,Nat.dvd_of_mod_eq_zero z.2⟩ hc
  rw [ite_eq_right no]
  exact List.mem_flatMap.mpr ⟨_,root_mem hm e,List.mem_map.mpr ⟨_,root_mem hm r,rfl⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def allowed (a b m p x y z f g : ℕ) : Bool :=
  (rows a b m p).any fun r =>
    let u:=r.1
    let v:=r.2.1
    let w:=r.2.2
    (residues m x).testBit ((u+w) % m) &&
    (residues m y).testBit ((v+w) % m) &&
    (residues m z).testBit ((u+v) % m) &&
    (residues m f).testBit ((u+m-w) % m) &&
    (residues m g).testBit ((v+m-w) % m)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma plus_res (hm : 0< m) (h : part (u+w) x) :
    (residues m x).testBit ((u % m+w % m) % m) = true := by
  obtain ⟨k,r⟩ := h.2.2
  apply yes_square hm (z:=k)
  rw [←r]
  exact (Nat.mod_modEq u m).add (Nat.mod_modEq w m)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma minus_res (hm : 0< m) (l : w≤u) (h : part (u-w) x) :
    (residues m x).testBit ((u % m+m-w % m) % m) = true := by
  obtain ⟨k,r⟩ := h.2.2
  apply yes_square hm (z:=k)
  rw [←r]
  have e : u % m+m ≡ u [MOD m] := by simp [Nat.ModEq]
  exact e.sub (by have := Nat.mod_lt w hm;omega) l (Nat.mod_modEq w m)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def fitsMod (a b x y z f g : ℕ) (c : ℕ × ℕ) : Bool :=
  if 0<c.1 ∧ Nat.Prime c.2 ∧ c.2∣c.1 then allowed a b c.1 c.2 x y z f g else true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def discharge (a b : ℕ) (ms : List (ℕ × ℕ)) : Bool :=
  (divisors (2*a)).all fun x =>
  (linked a x).all fun f =>
  (divisors (2*b)).all fun y =>
  (linked b y).all fun g =>
  (divisors (2*(a-b))).all fun z =>
  (x==z && y==z) || (f==z && g==z) || !(ms.all (fitsMod a b x y z f g))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem forced {ms : List (ℕ × ℕ)} (passed : discharge a b ms = true)
    (ha : b<a) (hb : 0<b) (hw : 0<w) (ht : 0<t) (hc : w.Coprime t)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2)
    (x1 : part (u+w) x) (x2 : part (u-w) f)
    (y1 : part (v+w) y) (y2 : part (v-w) g) (z1 : part (u+v) z) :
    (x=z ∧ y=z) ∨ (f=z ∧ g=z) := by
  have hl := hb.trans ha
  obtain ⟨hx,hf⟩ := both hl ht hw hc e x1 x2
  obtain ⟨hy,hg⟩ := both hb ht hw hc r y1 y2
  have uw := (from_pair e hw hl ht).1
  have vw := (from_pair r hw hb ht).1
  have eq : u^2=v^2+(a-b)*t^2 := by
    rw [e,r,Nat.sub_mul]
    have := Nat.mul_le_mul_right (t^2) ha.le
    omega
  obtain ⟨vu,ep⟩ := from_pair eq (by omega) (by omega) ht
  have hz := member z1 (show 0<2*(a-b) by omega) (bound_part (by omega) ht
    (cop_pair r hc) (by omega) (by omega) z1 ep (.inl (by omega)))
  have good : ms.all (fitsMod a b x y z f g)=true := by
    apply List.all_eq_true.mpr
    rintro ⟨m,p⟩ _
    unfold fitsMod
    split
    · next hh =>
        obtain ⟨hm,hp,hd⟩ := hh
        refine List.any_eq_true.mpr ⟨_,mem_rows hm hp hd e r hc,?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨plus_res hm x1,plus_res hm y1⟩,plus_res hm z1⟩,minus_res hm uw.le x2⟩,
          minus_res hm vw.le y2⟩
    · rfl
  unfold discharge at passed
  have i := List.all_eq_true.mp passed _ hx
  have j := List.all_eq_true.mp i _ hf
  have k := List.all_eq_true.mp j _ hy
  have l := List.all_eq_true.mp k _ hg
  have t' := List.all_eq_true.mp l _ hz
  simpa [good] using t'

end Next672.SQ
end

end
