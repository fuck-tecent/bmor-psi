import Conjectures.OddPerfect.ZelinskyZ08.Tree

/- Uses Dimweaker's verified Z08 prime-factor representation and next-prime bounds,
   from goldbach-proofs commit 97c4a0c02fac4e9300f9fd78f800036bede01f85. -/
namespace Z11
open Finset Zed08

def permitted (b c d : ℕ) : Prop :=
  b = 5 ∧ ((c = 17 ∧
    d ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} : Finset ℕ)) ∨
    (c = 19 ∧ (d = 97 ∨ d = 103)))

def tailOK (P T m r : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p ∧ m < p) ∧
    l.length = r ∧ P * l.prod = T * mProd l + 3

def classify : Prop :=
  ∀ (b c d : ℕ) (rest : List ℕ), tailOK 3 4 3 7 (b::c::d::rest) → permitted b c d

lemma first_unique {I U V : Finset ℕ} (hu : U ⊆ I) (hv : V ⊆ I)
    (he : U.card = V.card)
    (hs : ∀ p ∈ U, ∀ q ∈ I \ U, p < q)
    (ht : ∀ p ∈ V, ∀ q ∈ I \ V, p < q) :
    U = V := by
  by_contra h
  have hn : ¬ U ⊆ V := fun hm => h (eq_of_subset_of_card_le hm he.ge)
  have hn' : ¬ V ⊆ U := fun hm => h (eq_of_subset_of_card_le hm he.le).symm
  obtain ⟨p,hp,hp'⟩ := not_subset.mp hn
  obtain ⟨q,hq,hq'⟩ := not_subset.mp hn'
  exact (hs p hp q (mem_sdiff.mpr ⟨hv hq,hq'⟩)).not_ge
    (ht q hq p (mem_sdiff.mpr ⟨hu hp,hp'⟩)).le

lemma first_four {R : ℕ} (hR : 1 < R) (ho : Odd R) (hs : Squarefree R)
    (h3 : 3 ∣ R) (hc : R.primeFactors.card = 8) (he : R = 2*R.totient + 3)
    (U : Finset ℕ) (hu : U ⊆ R.primeFactors) (hu4 : U.card = 4)
    (hu' : ∀ p ∈ U, ∀ q ∈ R.primeFactors \ U, p < q) :
    ∃ b c d rest, U = {3,b,c,d} ∧ tailOK 3 4 3 7 (b::c::d::rest) := by
  obtain ⟨l,hl,hp,hlen,hprod,hm,_⟩ := asTree hR ho hs
  have hset : l.toFinset = R.primeFactors := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have hxl := List.mem_toFinset.mp hx
      refine Nat.mem_primeFactors.mpr ⟨(hp _ hxl).1,?_,by omega⟩
      rw [← hprod]
      exact List.dvd_prod hxl
    · rw [List.toFinset_card_of_nodup hl.nodup,hlen]
  rw [hc] at hlen
  obtain ⟨a,b,c,d,rest,rfl⟩ : ∃ a b c d rest, l = a::b::c::d::rest := by
    match l with
    | a::b::c::d::rest => exact ⟨a,b,c,d,rest,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hlen
  have ha : a = 3 := by
    obtain ⟨hpa,hoa⟩ := hp a List.mem_cons_self
    have h3' : 3 ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,by omega⟩
    rw [← hset,List.mem_toFinset,List.mem_cons] at h3'
    rcases h3' with h|h
    · exact h.symm
    have := (List.pairwise_cons.mp hl).1 3 h
    have := hpa.two_le
    rw [Nat.odd_iff] at hoa
    omega
  subst a
  refine ⟨b,c,d,rest,?_,(List.pairwise_cons.mp hl).2,?_,?_,?_⟩
  · let F : List ℕ := [3,b,c,d]
    have hpair : (F ++ rest).Pairwise (· < ·) := hl
    obtain ⟨hf,_,hsep⟩ := List.pairwise_append.mp hpair
    change (F ++ rest).toFinset = R.primeFactors at hset
    rw [List.toFinset_append] at hset
    have eq : U = F.toFinset := by
      apply first_unique hu _ _ hu'
      · intro p hp q hq
        obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
        rw [← hset] at hq
        exact hsep p (List.mem_toFinset.mp hp) q
          (List.mem_toFinset.mp ((mem_union.mp hq).resolve_left hq'))
      · rw [← hset]; exact subset_union_left
      · rw [hu4,List.toFinset_card_of_nodup hf.nodup]
        rfl
    simpa [F] using eq
  · intro p h
    exact ⟨(hp p (List.mem_cons_of_mem _ h)).1,(hp p (List.mem_cons_of_mem _ h)).2,
      (List.pairwise_cons.mp hl).1 p h⟩
  · simpa using hlen
  · rw [List.prod_cons] at hprod
    rw [mProd_cons] at hm
    omega

theorem reduction (H : classify) : (
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R → 3 ∣ R →
 R.primeFactors.card = 8 → R = 2*R.totient + 3 →
 let I := R.primeFactors
 let first := fun (U : Finset ℕ) (j : ℕ) =>
   U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
 ∀ U : Finset ℕ, first U 4 →
 ((∃ p ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} : Finset ℕ),
    U = {3,5,17,p}) ∨ U = {3,5,19,97} ∨ U = {3,5,19,103})) := by
  intro R hR ho hs h3 hc he
  dsimp only
  rintro U ⟨hu,hc4,hu'⟩
  obtain ⟨b,c,d,rest,rfl,h⟩ := first_four hR ho hs h3 hc he U hu hc4 hu'
  rcases H b c d rest h with ⟨rfl,⟨rfl,hd⟩|⟨rfl,rfl|rfl⟩⟩
  · exact Or.inl ⟨d,hd,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end Z11

namespace Z11
open Zed08

def sweep (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | depth+1, lo, hi =>
    if hi ≤ lo then true else
    if hi = lo+1 then f lo else
      let mid := (lo+hi)/2
      sweep f depth lo mid && sweep f depth mid hi

def canPrime (p : ℕ) : Bool :=
  if p ≤ 13 then decide (p.Prime) else Nat.gcd p 30030 == 1

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun x => ((T*(x-1)-3) % (D*x-T)) != 0)
      24 start ((2*T-1)/D+1)
  | r+1, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun x =>
      !(canPrime x) || (3 % Nat.gcd P (x-1) != 0) ||
        scan r (P*x) (T*(x-1)) x)
      24 start (((r+3)*T-1)/D+1)

set_option maxHeartbeats 800000 in
lemma scan_big : scan 5 3 4 10 = true := by decide +kernel

end Z11

namespace Z11
open Zed08

lemma sweep_sound {f : ℕ → Bool} {k lo hi x : ℕ} (h : sweep f k lo hi = true)
    (hl : lo ≤ x) (hu : x < hi) : f x = true := by
  induction k generalizing lo hi with
  | zero => simp [sweep] at h; omega
  | succ k ih =>
    rw [sweep, ite_eq_right (by omega)] at h
    split at h
    · rwa [show x = lo by omega]
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1,h2⟩ := h
      by_cases hh : x < (lo+hi)/2
      · exact ih h1 hl hh
      · exact ih h2 (by omega) hu

lemma canPrime_ok {p : ℕ} (hp : Nat.Prime p) : canPrime p = true := by
  unfold canPrime
  split
  · exact decide_eq_true hp
  · rename_i h
    rw [beq_iff_eq]
    apply hp.coprime_iff_not_dvd.mpr
    rw [show 30030 = 2 * 3 * 5 * 7 * 11 * 13 by decide]
    simp only [hp.dvd_mul,not_or]
    exact ⟨⟨⟨⟨⟨fun h2 => by have := Nat.le_of_dvd (by decide) h2; omega,
      fun h3 => by have := Nat.le_of_dvd (by decide) h3; omega⟩,
      fun h5 => by have := Nat.le_of_dvd (by decide) h5; omega⟩,
      fun h7 => by have := Nat.le_of_dvd (by decide) h7; omega⟩,
      fun h11 => by have := Nat.le_of_dvd (by decide) h11; omega⟩,
      fun h13 => by have := Nat.le_of_dvd (by decide) h13; omega⟩

lemma step_bounds {P T m r x : ℕ} {xs : List ℕ}
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (h : tailOK P T m (r+2) (x::xs)) :
    max (m+1) (T/(T-P)+1) ≤ x ∧ x < ((r+2)*T-1)/(T-P)+1 ∧
    P*x < T*(x-1) ∧ 3 % Nat.gcd P (x-1) = 0 ∧ tailOK (P*x) (T*(x-1)) x (r+1) xs := by
  obtain ⟨hs,hp',hl,he⟩ := h
  obtain ⟨hx,hxo,hmx⟩ := hp' x List.mem_cons_self
  obtain ⟨hmin,hs'⟩ := List.pairwise_cons.mp hs
  have hne : xs ≠ [] := by intro hh; simp [hh] at hl
  have hlow := lowerNext hp ht (by omega) hxo (by omega) hmin hne (by omega)
  have hup := upperNext hpt (x := x) (qs := x::xs)
      (by intro p hy; rcases List.mem_cons.mp hy with rfl|hy
          · exact le_rfl
          · exact (hmin _ hy).le) hx.pos (by omega)
  rw [hl] at hup
  rw [List.prod_cons,mProd_cons,← mul_assoc,← mul_assoc] at he
  refine ⟨max_le hmx (Nat.div_lt_of_lt_mul hlow),?_,?_,?_,hs',?_,by simpa using hl,he⟩
  · apply Nat.succ_le_succ
    apply (Nat.le_div_iff_mul_le (by omega : 0 < T-P)).mpr
    rw [mul_comm]
    omega
  · rw [Nat.sub_mul] at hlow
    rw [Nat.mul_sub_one]
    omega
  · apply Nat.mod_eq_zero_of_dvd
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right P (x-1)) T
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (mProd xs))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) x) _
  · intro p hy
    have hu := hp' p (List.mem_cons_of_mem _ hy)
    exact ⟨hu.1,hu.2.1,hmin p hy⟩

lemma scan_sound {r P T m : ℕ} {l : List ℕ}
    (h : scan r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
      have hy := (hrest.2.1 y List.mem_cons_self).1.two_le
      have hx := (hs.2.1 x List.mem_cons_self).1.two_le
      have he := hrest.2.2.2
      simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
      have heq : T*(x-1)-3 = ((T-P)*x-T)*y := by
        rw [Nat.mul_sub_one] at he
        rw [Nat.sub_mul T P, Nat.sub_right_comm, ← Nat.mul_sub_one, Nat.sub_mul]
        have := Nat.le_mul_of_pos_right (T*(x-1)) (by omega : 0 < y)
        omega
      rw [scan] at h
      have hf := sweep_sound h hl hu
      simp [heq] at hf
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      rw [scan] at h
      have hf := sweep_sound h hl hu
      simp only [canPrime_ok hx,hg,Bool.not_true,Bool.false_or,
        bne_self_eq_false] at hf
      exact ih hf (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

theorem second_small {b c d : ℕ} {rest : List ℕ}
    (h : tailOK 3 4 3 7 (b::c::d::rest)) : b = 5 ∨ b = 7 := by
  by_cases hs : 10 < b
  · have he : tailOK 3 4 10 7 (b::c::d::rest) := by
      refine ⟨h.1,?_,h.2.2⟩
      intro p hp
      have hf := h.2.1 p hp
      refine ⟨hf.1,hf.2.1,?_⟩
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hs
      · exact hs.trans ((List.pairwise_cons.mp h.1).1 p hp)
    exact (scan_sound scan_big (by decide) (by decide) le_rfl (by decide) (by decide) he).elim
  obtain ⟨hb,ho,hb3⟩ := h.2.1 b List.mem_cons_self
  rw [Nat.odd_iff] at ho
  have hn : b ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hb)
  omega

end Z11

namespace Z11

set_option maxHeartbeats 800000 in
lemma scan_five : scan 4 15 16 46 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma scan_seven : scan 4 21 24 18 = true := by decide +kernel

lemma raise_min {P T m m' r x : ℕ} {xs : List ℕ} (h : tailOK P T m r (x::xs))
    (hx : m' < x) : tailOK P T m' r (x::xs) := by
  refine ⟨h.1,?_,h.2.2⟩
  intro p hp
  have hf := h.2.1 p hp
  refine ⟨hf.1,hf.2.1,?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · exact hx
  · exact hx.trans ((List.pairwise_cons.mp h.1).1 p hp)

def triples (b c : ℕ) : Prop :=
  (b = 5 ∧ c ∈ ({17,19,23,29,37,43} : Finset ℕ)) ∨
  (b = 7 ∧ c ∈ ({11,13,17} : Finset ℕ))

lemma first_three {b c d : ℕ} {rest : List ℕ}
    (h : tailOK 3 4 3 7 (b::c::d::rest)) : triples b c := by
  obtain ⟨_,_,_,_,ht⟩ := step_bounds (by decide) (by decide) (by decide) (by decide)
      (by decide) (r := 5) h
  have hc := ht.2.1 c List.mem_cons_self
  rcases second_small h with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    have ht' : tailOK 15 16 5 6 (c::d::rest) := ht
    have hub : c ≤ 46 := by
      by_contra! hh
      exact scan_sound scan_five (by decide) (by decide) (by decide) (by decide)
        (by decide) (raise_min ht' hh)
    obtain ⟨hl,_,_,hg,_⟩ := step_bounds (r := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht'
    have check : ∀ x ∈ Finset.range 47, 17 ≤ x → x.Prime →
        3 % Nat.gcd 15 (x-1) = 0 → x ∈ ({17,19,23,29,37,43} : Finset ℕ) := by decide +kernel
    exact check c (Finset.mem_range.mpr (by omega)) (by norm_num at hl; omega) hc.1 hg
  · right
    refine ⟨rfl,?_⟩
    have ht' : tailOK 21 24 7 6 (c::d::rest) := ht
    have hub : c ≤ 18 := by
      by_contra! hh
      exact scan_sound scan_seven (by decide) (by decide) (by decide) (by decide)
        (by decide) (raise_min ht' hh)
    have check : ∀ x ∈ Finset.range 19, 7 < x → x.Prime →
        x ∈ ({11,13,17} : Finset ℕ) := by decide +kernel
    exact check c (Finset.mem_range.mpr (by omega)) hc.2.2 hc.1

end Z11

namespace Z11

def admissible (b c d : ℕ) : Prop :=
  let P := 3*b*c
  let T := 4*(b-1)*(c-1)
  triples b c ∧ d.Prime ∧ c < d ∧ T < (T-P)*d ∧ (T-P)*d < 5*T ∧
    3 % Nat.gcd P (d-1) = 0 ∧ ¬permitted b c d

def remaining : Prop :=
  ∀ b c d, admissible b c d → ∀ xs,
    ¬ tailOK (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 4 xs

theorem reduce_four (h : remaining) : classify := by
  intro b c d rest hbc
  have h3 := first_three hbc
  have first := hbc.2.1 b List.mem_cons_self
  obtain ⟨_,_,hb,_,hbc'⟩ := step_bounds (r := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) hbc
  have second := hbc'.2.1 c List.mem_cons_self
  have hb4 : 4 ≤ 4*(b-1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨_,_,hc,_,hcd⟩ := step_bounds (r := 4) ((by decide : Odd 3).mul first.2.1)
    ((by decide : Even 4).mul_right _) hb4 hb (by omega) hbc'
  have third := hcd.2.1 d List.mem_cons_self
  have hc4 : 4 ≤ 4*(b-1)*(c-1) := hb4.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨hlo,hhi,_,hg,hrest⟩ := step_bounds (r := 3)
    (((by decide : Odd 3).mul first.2.1).mul second.2.1)
    (((by decide : Even 4).mul_right _).mul_right _) hc4 hc (by omega) hcd
  by_contra hbad
  refine h b c d ⟨h3,third.1,third.2.2,?_,?_,hg,hbad⟩ rest hrest
  · rw [mul_comm _ d]
    exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hc)).mp
      (le_trans (le_max_right _ _) hlo)
  · have := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hc)).mp
      (Nat.lt_succ_iff.mp hhi)
    rw [mul_comm d] at this
    omega

theorem reduce_statement (h : remaining) : (
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R → 3 ∣ R →
 R.primeFactors.card = 8 → R = 2*R.totient + 3 →
 let I := R.primeFactors
 let first := fun (U : Finset ℕ) (j : ℕ) =>
   U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
 ∀ U : Finset ℕ, first U 4 →
 ((∃ p ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} : Finset ℕ),
    U = {3,5,17,p}) ∨ U = {3,5,19,97} ∨ U = {3,5,19,103})) := reduction (reduce_four h)

end Z11

namespace Z11

open Zed08

def wheel (x : ℕ) : Bool :=
  if x ≤ 31 then decide (Nat.Prime x) else Nat.gcd x 200560490130 == 1

lemma wheel_eq {x : ℕ} (hx : x < 1369) : wheel x = true ↔ Nat.Prime x := by
  unfold wheel
  split
  · exact decide_eq_true_iff
  rename_i h
  rw [beq_iff_eq]
  constructor
  · intro hg
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have hm : x.minFac < 37 := by
      by_contra! h'
      have := Nat.pow_le_pow_left h' 2
      omega
    have hc : ∀ p ∈ Finset.range 37, Nat.Prime p → p ∣ 200560490130 := by decide +kernel
    have hp := Nat.minFac_prime (n := x) (by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (hc _ (Finset.mem_range.mpr hm) hp)
    rw [hg, Nat.dvd_one] at hd
    exact hp.ne_one hd
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    have hn (q : ℕ) (h₁ : 0 < q) (h₂ : q ≤ 31) : ¬ x ∣ q := by
      intro hd
      have := Nat.le_of_dvd h₁ hd
      omega
    rw [show 200560490130 = 2*3*5*7*11*13*17*19*23*29*31 by decide]
    simp only [hp.dvd_mul,not_or]
    repeat' first | constructor | apply hn <;> decide

instance (b c : ℕ) : Decidable (triples b c) := by unfold triples; infer_instance
instance (b c d : ℕ) : Decidable (permitted b c d) := by unfold permitted; infer_instance

def bound (b c : ℕ) : ℕ :=
  let T := 4*(b-1)*(c-1)
  (5*T-1)/(T-3*b*c)+1


def valid (b c d : ℕ) : Bool :=
  let T := 4*(b-1)*(c-1)
  let P := 3*b*c
  let y := (T-P)*d
  decide (c < d) && decide (T < y) && decide (y < 5*T) &&
    wheel d && (3 % Nat.gcd P (d-1) == 0) && !decide (permitted b c d) && decide (triples b c)

lemma valid_iff {b c d : ℕ} (hd : d < 1369) : valid b c d = true ↔ admissible b c d := by
  simp only [valid,admissible,Bool.and_eq_true,decide_eq_true_eq,wheel_eq hd,
    beq_iff_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩
    exact ⟨g,d,a,b,c,e,f⟩
  · rintro ⟨g,d,a,b,c,e,f⟩
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩

lemma small_bound {b c : ℕ} (h : triples b c) : bound b c ≤ 1369 := by
  simp only [triples,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl <;> decide

def candidates (b c : ℕ) : List ℕ :=
  (List.range (bound b c)).filter (valid b c)

theorem mem_candidates {b c d : ℕ} : d ∈ candidates b c ↔ admissible b c d := by
  rw [candidates, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hd,h⟩
    have hh : triples b c := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact (valid_iff (hd.trans_le (small_bound hh))).mp h
  · intro h
    have hd : d < bound b c := by
      obtain ⟨_,_,_,hl,hu,_⟩ := h
      have hp : 0 < 4*(b-1)*(c-1)-3*b*c := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hl
        omega
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm]
      omega
    exact ⟨hd,(valid_iff (hd.trans_le (small_bound h.1))).mpr h⟩

def pairs : List (ℕ × ℕ) :=
  [(5,17),(5,19),(5,23),(5,29),(5,37),(5,43),(7,11),(7,13),(7,17)]

def prefixes : List (ℕ × ℕ × ℕ) :=
  pairs.flatMap fun p => (candidates p.1 p.2).map (fun d => (p.1,p.2,d))

theorem mem_prefixes {b c d : ℕ} : (b,c,d) ∈ prefixes ↔ admissible b c d := by
  simp only [prefixes,List.mem_flatMap,List.mem_map,mem_candidates,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,e⟩,_,x,h,rfl,rfl,rfl⟩
    exact h
  · intro h
    refine ⟨(b,c),?_,d,h,rfl,rfl,rfl⟩
    have hp := h.1
    simp [triples] at hp
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    simp only [and_or_left, or_assoc] at hp
    exact hp

theorem nodup_prefixes : prefixes.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    apply List.Nodup.map
    · intro m n h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · exact List.nodup_range.filter _
  · have hd : pairs.Nodup := by decide +kernel
    refine hd.imp ?_
    rintro ⟨b,c⟩ ⟨b',c'⟩ hn x hx hy
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d',_,he⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at he
    exact hn (Prod.ext he.1.symm he.2.1.symm)

def counts (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => counts b c n + (valid b c n).toNat

lemma count_length (b c n : ℕ) :
    ((List.range n).filter (valid b c)).length = counts b c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,counts]
    simp only [List.filter_cons, List.filter_nil]
    cases valid b c n <;> rfl

theorem length_eq (b c : ℕ) :
    (candidates b c).length = counts b c (bound b c) := count_length _ _ _


set_option maxHeartbeats 800000 in
lemma slice5_17 : (candidates 5 17).length = 88 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice5_19 : (candidates 5 19).length = 47 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice5_23 : (candidates 5 23).length = 28 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice5_29 : (candidates 5 29).length = 21 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice5_37 : (candidates 5 37).length = 16 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice5_43 : (candidates 5 43).length = 13 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice7_11 : (candidates 7 11).length = 16 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice7_13 : (candidates 7 13).length = 11 := by
  rw [length_eq]
  decide +kernel

set_option maxHeartbeats 800000 in
lemma slice7_17 : (candidates 7 17).length = 10 := by
  rw [length_eq]
  decide +kernel

theorem prefix_count : prefixes.length = 250 := by
  simp only [prefixes,pairs,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil,slice5_17,slice5_19,slice5_23,slice5_29,slice5_37,slice5_43,slice7_11,slice7_13,slice7_17]

end Z11

namespace Z11
open Zed08

lemma wheel_prime {x : ℕ} (hp : x.Prime) : wheel x = true := by
  unfold wheel
  split
  · exact decide_eq_true hp
  rename_i h
  rw [beq_iff_eq]
  apply hp.coprime_iff_not_dvd.mpr
  have hn (q : ℕ) (h₁ : 0 < q) (h₂ : q ≤ 31) : ¬ x ∣ q := by
    intro hd
    have := Nat.le_of_dvd h₁ hd
    omega
  rw [show 200560490130 = 2*3*5*7*11*13*17*19*23*29*31 by decide]
  simp only [hp.dvd_mul,not_or]
  repeat' first | constructor | apply hn <;> decide

def sift : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      (T*(x-1)-3) % (D*x-T) != 0) 24 (start/2) (((2*T-1)/D+1)/2)
  | r+1, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun x =>
      !(wheel x) || (3 % Nat.gcd P (x-1) != 0) ||
        sift r (P*x) (T*(x-1)) x)
      24 start (((r+3)*T-1)/D+1)

lemma sift_sound {r P T m : ℕ} {l : List ℕ}
    (h : sift r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
      have hy := (hrest.2.1 y List.mem_cons_self).1.two_le
      have hx := (hs.2.1 x List.mem_cons_self).1.two_le
      have he := hrest.2.2.2
      simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
      have heq : T*(x-1)-3 = ((T-P)*x-T)*y := by
        rw [Nat.mul_sub_one] at he
        rw [Nat.sub_mul T P, Nat.sub_right_comm, ← Nat.mul_sub_one, Nat.sub_mul]
        have := Nat.le_mul_of_pos_right (T*(x-1)) (by omega : 0 < y)
        omega
      rw [sift] at h
      obtain ⟨k,hk⟩ := (hs.2.1 x List.mem_cons_self).2.1
      rw [Nat.zero_add] at hu
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [hk, Nat.add_sub_cancel] at heq
      simp [heq] at hf
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      rw [sift] at h
      have hf := sweep_sound h hl hu
      simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,
        bne_self_eq_false] at hf
      exact ih hf (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest


end Z11

namespace Z11
open Zed08

lemma pair_sum {P T x y : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3) :
    T*(x+y) = (T-P)*(x*y)+T+3 := by
  zify [hp.le, hx.le, hy.le] at he ⊢
  linear_combination he

lemma pair_congruent {P T x y s : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3)
    (hs : T*s % (T-P) = (T+3) % (T-P)) :
    x+y ≡ s [MOD (T-P)/Nat.gcd (T-P) T] := by
  have hu : T*(x+y) ≡ T*s [MOD T-P] := by
    change T*(x+y) % (T-P) = T*s % (T-P)
    rw [pair_sum hp hx hy he,add_assoc, Nat.add_mod, Nat.mul_mod_right,zero_add, Nat.mod_mod,hs]
  exact Nat.ModEq.cancel_left_div_gcd (Nat.sub_pos_of_lt hp) hu


lemma upper_by_y {P T x y r : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3) (hx' : T < (T-P)*x)
    (hr : r ≤ y) (hr' : T < (T-P)*r) :
    x ≤ T*r / ((T-P)*r-T) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hr')).mpr
  have hs := pair_sum hp hx hy he
  have h := Nat.mul_le_mul_left ((T-P)*x-T) hr
  zify [hp.le,hr'.le,hx'.le] at h hs ⊢
  linarith only [h, hs, Nat.cast_nonneg (α := ℤ) T]

lemma cap_by_residue {P T x y s hi : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3)
    (hs : T*s % (T-P) = (T+3) % (T-P)) (hx' : T < (T-P)*x) (hu : x ≤ hi)
    (hr : T < (T-P)*(s % ((T-P)/Nat.gcd (T-P) T)-hi)) :
    x ≤ T*(s % ((T-P)/Nat.gcd (T-P) T)-hi) /
      ((T-P)*(s % ((T-P)/Nat.gcd (T-P) T)-hi)-T) := by
  apply upper_by_y hp hx hy he hx' _ hr
  have hm := Nat.mod_le (x+y) ((T-P)/Nat.gcd (T-P) T)
  have hc : (x+y) % ((T-P)/Nat.gcd (T-P) T) = s % ((T-P)/Nat.gcd (T-P) T) :=
    pair_congruent hp hx hy he hs
  rw [hc] at hm
  omega

end Z11

namespace Z11
open Zed08

-- The inverse is only a hint. The checker tests its congruence before use.
def coeff (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, d, t, a, b =>
      if t = 0 then a else
        coeff M fuel t (d % t) b ((a + M - (d/t*b) % M) % M)

def likelySum (D T : ℕ) : ℕ :=
  1 + (3 / Nat.gcd D T) * coeff D 96 D (T % D) 0 1

def endAt (P T hi : ℕ) : ℕ :=
  let D := T-P
  let s := likelySum D T
  let r := s % (D / Nat.gcd D T) - hi
  if T*s % D = (T+3) % D ∧ T < D*r then min hi (T*r/(D*r-T))
  else hi

lemma endAt_sound {P T x y hi : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3)
    (hx' : T < (T-P)*x) (hu : x ≤ hi) : x ≤ endAt P T hi := by
  unfold endAt
  dsimp only
  split
  · rename_i h
    exact le_min hu (cap_by_residue hp hx hy he h.1 hx' hu h.2)
  · exact hu

def prune : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      (T*(x-1)-3) % (D*x-T) != 0) 24 (start/2) ((endAt P T ((2*T-1)/D)+1)/2)
  | r+1, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun x =>
      !(wheel x) || (3 % Nat.gcd P (x-1) != 0) ||
        prune r (P*x) (T*(x-1)) x)
      24 start (((r+3)*T-1)/D+1)

lemma prune_sound {r P T m : ℕ} {l : List ℕ}
    (h : prune r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
      have hy := (hrest.2.1 y List.mem_cons_self).1.two_le
      have hx := (hs.2.1 x List.mem_cons_self).1.two_le
      have he := hrest.2.2.2
      simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
      rw [Nat.zero_add] at hu
      have hx' : T < (T-P)*x := by
        rw [Nat.sub_mul]
        rw [Nat.mul_sub_one] at hlt
        omega
      have hm' := endAt_sound hpt hx hy he hx' (Nat.le_of_lt_succ hu)
      have heq : T*(x-1)-3 = ((T-P)*x-T)*y := by
        rw [Nat.mul_sub_one] at he
        rw [Nat.sub_mul T P, Nat.sub_right_comm, ← Nat.mul_sub_one, Nat.sub_mul]
        have := Nat.le_mul_of_pos_right (T*(x-1)) (by omega : 0 < y)
        omega
      rw [prune] at h
      obtain ⟨k,hk⟩ := (hs.2.1 x List.mem_cons_self).2.1
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [hk, Nat.add_sub_cancel] at heq
      simp [heq] at hf
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      rw [prune] at h
      have hf := sweep_sound h hl hu
      simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,
        bne_self_eq_false] at hf
      exact ih hf (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest


end Z11

namespace Z11

set_option maxHeartbeats 800000 in
theorem no_seven_seventeen : prune 3 357 384 17 = true := by decide +kernel

theorem remove_pair {d : ℕ} {l : List ℕ}
    (h : tailOK 357 384 17 5 (d::l)) : False :=
  prune_sound no_seven_seventeen (by decide) (by decide) (by decide) (by decide) (by decide) h

end Z11

namespace Z11

set_option maxHeartbeats 800000 in
lemma high5_17 : prune 3 255 256 907 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high5_19 : prune 3 285 288 269 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high5_23 : prune 3 345 352 113 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high5_29 : prune 3 435 448 73 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high5_37 : prune 3 555 576 53 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high5_43 : prune 3 645 672 47 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high7_11 : prune 3 231 240 53 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma high7_13 : prune 3 273 288 31 = true := by decide +kernel

def cutoff (b c : ℕ) : ℕ :=
  if b = 5 then
    if c = 17 then 907 else if c = 19 then 269 else if c = 23 then 113
    else if c = 29 then 73 else if c = 37 then 53 else 47
  else if c = 11 then 53 else if c = 13 then 31 else 17

lemma bound_d {b c d : ℕ} {xs : List ℕ} (h : triples b c)
    (hs : tailOK (3*b*c) (4*(b-1)*(c-1)) c 5 (d::xs)) : d ≤ cutoff b c := by
  by_contra! hh
  have he := raise_min hs hh
  simp only [triples,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prune_sound high5_17 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high5_19 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high5_23 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high5_29 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high5_37 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high5_43 (by decide) (by decide) (by decide) (by decide) (by decide) he
  · rcases h with rfl|rfl|rfl
    · exact prune_sound high7_11 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound high7_13 (by decide) (by decide) (by decide) (by decide) (by decide) he
    · exact prune_sound no_seven_seventeen (by decide) (by decide) (by decide) (by decide) (by decide) he

end Z11

namespace Z11
open Zed08

def band (P T a b : ℕ) : Bool :=
  sweep (fun d => !(wheel d) || (3 % Nat.gcd P (d-1) != 0) ||
    prune 2 (P*d) (T*(d-1)) d) 16 (a+1) (b+1)

lemma band_sound {P T a b m d : ℕ} {xs : List ℕ}
    (h : band P T a b = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m 5 (d::xs)) (hu : d ≤ b) : d ≤ a := by
  by_contra! hd
  obtain ⟨_,_,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
  obtain ⟨hx,ho,hmx⟩ := hs.2.1 d List.mem_cons_self
  unfold band at h
  have hf := sweep_sound (x := d) h hd (Nat.lt_succ_of_le hu)
  simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,
    bne_self_eq_false] at hf
  exact prune_sound hf (hp.mul ho) (ht.mul_right _) (hT.trans
    (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

set_option maxHeartbeats 800000 in
lemma lower255_883 : band 255 256 883 907 = true := by decide +kernel

end Z11

namespace Z11

set_option maxHeartbeats 800000 in
lemma lower255_863 : band 255 256 863 883 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_857 : band 255 256 857 863 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_839 : band 255 256 839 857 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_827 : band 255 256 827 839 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_809 : band 255 256 809 827 = true := by decide +kernel

end Z11

namespace Z11

set_option maxHeartbeats 800000 in
lemma lower255_797 : band 255 256 797 809 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_787 : band 255 256 787 797 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_773 : band 255 256 773 787 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_769 : band 255 256 769 773 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_757 : band 255 256 757 769 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower255_743 : band 255 256 743 757 = true := by decide +kernel

end Z11

namespace Z11

set_option maxHeartbeats 800000 in
lemma lower285_263 : band 285 288 263 269 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower285_257 : band 285 288 257 263 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower285_239 : band 285 288 239 257 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower345_109 : band 345 352 109 113 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma lower435_67 : band 435 448 67 73 = true := by decide +kernel

end Z11

namespace Z11

def reducedBound (b c : ℕ) : ℕ :=
  if b = 5 then
    if c = 17 then 743 else if c = 19 then 239 else if c = 23 then 109
    else if c = 29 then 67 else if c = 37 then 53 else 47
  else if c = 11 then 53 else if c = 13 then 31 else 17

lemma bound_reduced {b c d : ℕ} {xs : List ℕ} (h : triples b c)
    (hs : tailOK (3*b*c) (4*(b-1)*(c-1)) c 5 (d::xs)) : d ≤ reducedBound b c := by
  have high := bound_d h hs
  simp only [triples,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · have lower {a b : ℕ} (hab : band 255 256 a b = true) : d ≤ b → d ≤ a :=
        band_sound hab (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have high := lower lower255_883 high
      have high := lower lower255_863 high
      have high := lower lower255_857 high
      have high := lower lower255_839 high
      have high := lower lower255_827 high
      have high := lower lower255_809 high
      have high := lower lower255_797 high
      have high := lower lower255_787 high
      have high := lower lower255_773 high
      have high := lower lower255_769 high
      have high := lower lower255_757 high
      have high := lower lower255_743 high
      exact high
    · have lower {a b : ℕ} (hab : band 285 288 a b = true) : d ≤ b → d ≤ a :=
        band_sound hab (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have high := lower lower285_263 high
      have high := lower lower285_257 high
      have high := lower lower285_239 high
      exact high
    · have lower {a b : ℕ} (hab : band 345 352 a b = true) : d ≤ b → d ≤ a :=
        band_sound hab (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have high := lower lower345_109 high
      exact high
    · have lower {a b : ℕ} (hab : band 435 448 a b = true) : d ≤ b → d ≤ a :=
        band_sound hab (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have high := lower lower435_67 high
      exact high
    · exact high
    · exact high
  · rcases h with rfl|rfl|rfl
    · exact high
    · exact high
    · exact high

end Z11

namespace Z11

def shorter (b c : ℕ) : List ℕ :=
  (List.range (min (bound b c) (reducedBound b c+1))).filter (valid b c)

lemma mem_shorter {b c d : ℕ} : d ∈ shorter b c ↔ admissible b c d ∧ d ≤ reducedBound b c := by
  rw [← mem_candidates]
  simp only [shorter,candidates,List.mem_filter,List.mem_range,lt_min_iff,Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

def smaller : List (ℕ × ℕ × ℕ) :=
  pairs.flatMap fun p => (shorter p.1 p.2).map (fun d => (p.1,p.2,d))

theorem mem_smaller {b c d : ℕ} : (b,c,d) ∈ smaller ↔ admissible b c d ∧ d ≤ reducedBound b c := by
  simp only [smaller,List.mem_flatMap,List.mem_map,mem_shorter,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,e⟩,_,x,h,rfl,rfl,rfl⟩
    exact h
  · intro h
    refine ⟨(b,c),?_,d,h,rfl,rfl,rfl⟩
    have hp := h.1.1
    simp [triples] at hp
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    simp only [and_or_left, or_assoc] at hp
    exact hp


theorem nodup_smaller : smaller.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    apply List.Nodup.map
    · intro m n h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · exact List.nodup_range.filter _
  · have hd : pairs.Nodup := by decide +kernel
    refine hd.imp ?_
    rintro ⟨b,c⟩ ⟨b',c'⟩ hn x hx hy
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d',_,he⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at he
    exact hn (Prod.ext he.1.symm he.2.1.symm)

theorem shorter_length (b c : ℕ) :
    (shorter b c).length = counts b c (min (bound b c) (reducedBound b c+1)) := count_length _ _ _

set_option maxHeartbeats 800000 in
theorem smaller_count : smaller.length = 82 := by
  simp only [smaller,pairs,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil,shorter_length]
  decide +kernel

def lowRemaining : Prop :=
  ∀ b c d : ℕ, (b,c,d) ∈ smaller → ∀ xs,
    ¬ tailOK (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 4 xs

theorem reduce_low (h : lowRemaining) : classify := by
  intro b c d rest hbc
  have h3 := first_three hbc
  have first := hbc.2.1 b List.mem_cons_self
  obtain ⟨_,_,hb,_,hbc'⟩ := step_bounds (r := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) hbc
  have second := hbc'.2.1 c List.mem_cons_self
  have hb4 : 4 ≤ 4*(b-1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨_,_,hc,_,hcd⟩ := step_bounds (r := 4) ((by decide : Odd 3).mul first.2.1)
    ((by decide : Even 4).mul_right _) hb4 hb (by omega) hbc'
  have third := hcd.2.1 d List.mem_cons_self
  have hc4 : 4 ≤ 4*(b-1)*(c-1) := hb4.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨hlo,hhi,_,hg,hrest⟩ := step_bounds (r := 3)
    (((by decide : Odd 3).mul first.2.1).mul second.2.1)
    (((by decide : Even 4).mul_right _).mul_right _) hc4 hc (by omega) hcd
  by_contra hbad
  refine h b c d (mem_smaller.mpr ⟨⟨h3,third.1,third.2.2,?_,?_,hg,hbad⟩,bound_reduced h3 hcd⟩) rest hrest
  · rw [mul_comm _ d]
    exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hc)).mp
      (le_trans (le_max_right _ _) hlo)
  · have := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hc)).mp
      (Nat.lt_succ_iff.mp hhi)
    rw [mul_comm d] at this
    omega

theorem reduce_low_statement (h : lowRemaining) : (
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R → 3 ∣ R →
 R.primeFactors.card = 8 → R = 2*R.totient + 3 →
 let I := R.primeFactors
 let first := fun (U : Finset ℕ) (j : ℕ) =>
   U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
 ∀ U : Finset ℕ, first U 4 →
 ((∃ p ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} : Finset ℕ),
    U = {3,5,17,p}) ∨ U = {3,5,19,97} ∨ U = {3,5,19,103})) := reduction (reduce_low h)

end Z11

namespace Z11

/-- Using the half-sum retains parity after cancelling the common divisor. -/
lemma half_congruent {P T x y s : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (he : P*x*y = T*(x-1)*(y-1)+3)
    (hs : (T*2)*s % (T-P) = (T+3) % (T-P)) :
    (x+y)/2 ≡ s [MOD (T-P)/Nat.gcd (T-P) (T*2)] := by
  have hc : 2*((x+y)/2) = x+y := by
    obtain ⟨u,hu⟩ := ox
    obtain ⟨v,hv⟩ := oy
    omega
  have hu : (T*2)*((x+y)/2) ≡ (T*2)*s [MOD T-P] := by
    change (T*2)*((x+y)/2) % (T-P) = (T*2)*s % (T-P)
    rw [mul_assoc,hc,pair_sum hp hx hy he,add_assoc, Nat.add_mod,
      Nat.mul_mod_right,zero_add,Nat.mod_mod,hs]
  exact Nat.ModEq.cancel_left_div_gcd (Nat.sub_pos_of_lt hp) hu

def smallHalf (D T : ℕ) : ℕ :=
  (3 / Nat.gcd D (2*T)) * coeff D 96 D ((2*T) % D) 0 1 +
    (D+1)/2

def nextHalf (D T hi : ℕ) : ℕ :=
  let M := D / Nat.gcd D (T*2)
  let a := smallHalf D T % M
  let low := (T+D) / D
  let b := a + ((low + M - 1 - a) / M)*M
  if b < hi then b else 2*b-hi

lemma nextHalf_sound {P T x y hi : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (he : P*x*y = T*(x-1)*(y-1)+3)
    (hx' : T < (T-P)*x) (hu : x ≤ hi) (hxy : x < y)
    (hs : T*2*smallHalf (T-P) T % (T-P) = (T+3) % (T-P)) :
    nextHalf (T-P) T hi ≤ y := by
  let D := T-P
  let M := D / Nat.gcd D (T*2)
  let a := smallHalf D T % M
  let k := (x+y)/2
  let low := (T+D) / D
  have hd : 0 < D := Nat.sub_pos_of_lt hp
  have hM : 0 < M := Nat.div_pos (Nat.gcd_le_left _ hd)
    (Nat.gcd_pos_of_pos_left _ hd)
  have hl : low ≤ k := by
    unfold low
    rw [Nat.add_div_right _ hd]
    have h : T/D < x := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hx')
    unfold k
    omega
  have hr : k % M = a := half_congruent hp hx hy ox oy he hs
  have hk := Nat.mod_add_div k M
  rw [hr,mul_comm M] at hk
  have hv : (low + M - 1 - a) / M < k/M + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM,add_mul,one_mul]
    omega
  have ht := Nat.mul_le_mul_right M (Nat.le_of_lt_succ hv)
  let b := a + ((low + M - 1 - a) / M)*M
  change (if b < hi then b else 2*b-hi) ≤ y
  have hb : b ≤ k := by unfold b; omega
  unfold k at *
  split <;> omega

def cap (P T hi : ℕ) : ℕ :=
  let D := T-P
  let r := nextHalf D T hi
  if T*2*smallHalf D T % D = (T+3) % D ∧ T < D*r then min hi (T*r/(D*r-T))
  else hi

lemma cap_sound {P T x y hi : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (he : P*x*y = T*(x-1)*(y-1)+3)
    (hx' : T < (T-P)*x) (hu : x ≤ hi) (hxy : x < y) : x ≤ cap P T hi := by
  unfold cap
  dsimp only
  split
  · rename_i h
    exact le_min hu (upper_by_y hp hx hy he hx'
      (nextHalf_sound hp hx hy ox oy he hx' hu hxy h.1) h.2)
  · exact hu

end Z11

namespace Z11
open Zed08
def parityScan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      (T*(x-1)-3) % (D*x-T) != 0) 24 (start/2) ((cap P T ((2*T-1)/D)+1)/2)
  | r+1, P, T, m =>
    let D := T-P
    let start := max (m+1) (T/D+1)
    sweep (fun x =>
      !(wheel x) || (3 % Nat.gcd P (x-1) != 0) ||
        parityScan r (P*x) (T*(x-1)) x)
      24 start (((r+3)*T-1)/D+1)

lemma parityScan_sound {r P T m : ℕ} {l : List ℕ}
    (h : parityScan r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
      have hy := (hrest.2.1 y List.mem_cons_self).1.two_le
      have hx := (hs.2.1 x List.mem_cons_self).1.two_le
      have he := hrest.2.2.2
      simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
      rw [Nat.zero_add] at hu
      have hx' : T < (T-P)*x := by
        rw [Nat.sub_mul]
        rw [Nat.mul_sub_one] at hlt
        omega
      have hm' := cap_sound hpt hx hy (hs.2.1 x List.mem_cons_self).2.1
        (hrest.2.1 y List.mem_cons_self).2.1 he hx' (Nat.le_of_lt_succ hu)
        (hrest.2.1 y List.mem_cons_self).2.2
      have heq : T*(x-1)-3 = ((T-P)*x-T)*y := by
        rw [Nat.mul_sub_one] at he
        rw [Nat.sub_mul T P, Nat.sub_right_comm, ← Nat.mul_sub_one, Nat.sub_mul]
        have := Nat.le_mul_of_pos_right (T*(x-1)) (by omega : 0 < y)
        omega
      rw [parityScan] at h
      obtain ⟨k,hk⟩ := (hs.2.1 x List.mem_cons_self).2.1
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [hk, Nat.add_sub_cancel] at heq
      simp [heq] at hf
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      rw [parityScan] at h
      have hf := sweep_sound h hl hu
      simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,
        bne_self_eq_false] at hf
      exact ih hf (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest


end Z11

namespace Z11
set_option maxHeartbeats 800000 in
lemma small_31 : parityScan 2 8463 8640 31 = true := by decide +kernel
end Z11

namespace Z11

def live := smaller.erase (7,13,31)

lemma original31 : (7,13,31) ∈ smaller := by
  rw [mem_smaller]
  exact ⟨(valid_iff (by decide)).mp (by decide +kernel), by decide⟩

lemma live_count : live.length = 81 := by
  rw [live,List.length_erase_of_mem original31,smaller_count]

lemma live_nodup : live.Nodup := nodup_smaller.erase _

def liveRemaining : Prop :=
  ∀ b c d : ℕ, (b,c,d) ∈ live → ∀ xs,
    ¬ tailOK (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 4 xs

lemma live_reduction (h : liveRemaining) : lowRemaining := by
  intro b c d hd xs hx
  by_cases hb : (b,c,d) = (7,13,31)
  · simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl,rfl,rfl⟩ := hb
    exact parityScan_sound small_31 (by decide) (by decide) (by decide) (by decide) (by decide) hx
  exact h b c d ((List.mem_erase_of_ne hb).mpr hd) xs hx

theorem classify_live (h : liveRemaining) : classify := reduce_low (live_reduction h)

end Z11

namespace Z11

set_option maxHeartbeats 1000000 in
lemma small_7_11_53 : parityScan 2 12243 12480 53 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma small_5_19_239 : parityScan 2 68115 68544 239 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma small_5_23_109 : parityScan 2 37605 38016 109 = true := by decide +kernel

end Z11

namespace Z11

def reviewed : List (ℕ × ℕ × ℕ) := [(7,11,53),(5,19,239),(5,23,109)]
def pending := live.filter fun t => decide (t ∉ reviewed)

lemma pending_nodup : pending.Nodup := live_nodup.filter _

lemma reviewed_in_live : reviewed ⊆ live := by
  intro t ht
  simp only [reviewed,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  all_goals
    rw [live,List.mem_erase_of_ne (by decide),mem_smaller]
    exact ⟨(valid_iff (by decide)).mp (by decide +kernel), by decide⟩

lemma pending_count : pending.length = 78 := by
  have he : pending.toFinset = live.toFinset \ reviewed.toFinset := by
    ext t
    simp only [pending,List.mem_toFinset,List.mem_filter,Finset.mem_sdiff,decide_eq_true_eq]
  have hsub : reviewed.toFinset ⊆ live.toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr (reviewed_in_live (List.mem_toFinset.mp ht))
  rw [← List.toFinset_card_of_nodup pending_nodup,he,Finset.card_sdiff_of_subset hsub,
    List.toFinset_card_of_nodup live_nodup,List.toFinset_card_of_nodup (by decide : reviewed.Nodup),
    live_count]
  decide

def pendingRemaining : Prop :=
  ∀ b c d : ℕ, (b,c,d) ∈ pending → ∀ xs,
    ¬ tailOK (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 4 xs

end Z11

namespace Z11

lemma reduce_pending (h : pendingRemaining) : liveRemaining := by
  intro b c d hd xs hx
  by_cases ht : (b,c,d) ∈ reviewed
  · simp only [reviewed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact parityScan_sound small_7_11_53 (by decide) (by decide) (by decide) (by decide) (by decide) hx
    · exact parityScan_sound small_5_19_239 (by decide) (by decide) (by decide) (by decide) (by decide) hx
    · exact parityScan_sound small_5_23_109 (by decide) (by decide) (by decide) (by decide) (by decide) hx
  exact h b c d (List.mem_filter.mpr ⟨hd,decide_eq_true ht⟩) xs hx

theorem classify_pending (h : pendingRemaining) : classify := classify_live (reduce_pending h)

end Z11
