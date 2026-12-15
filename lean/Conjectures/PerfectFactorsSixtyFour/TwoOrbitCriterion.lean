import Mathlib
noncomputable section
open scoped Classical
namespace Orb
abbrev K := ZMod 31
abbrev V := Bool ⊕ (Bool × K)
def a : V := Sum.inl false
def b : V := Sum.inl true
def X := fun i : K => (Sum.inr (false, i) : V)
def Y := fun i : K => (Sum.inr (true, i) : V)
def tr := fun (d : K) (v : V) => match v with
        | Sum.inl t => (Sum.inl t : V)
        | Sum.inr (t,i) => (Sum.inr (t,i + d) : V)
def move := fun (d : K) (m : V → V) (v : V) => tr d (m (tr (-d) v))
def valid := fun m : V → V =>
        Function.Involutive m ∧ ∀ v, m v ≠ v
def h := fun (m n : V → V) =>
        ∀ c : V → Bool, (∀ v, c (m v) = c v) → (∀ v, c (n v) = c v) →
          ∀ v w, c v = c w
def cross := fun m : V → V =>
        (Finset.univ.filter fun i : K => ∃ j, m (X i) = Y j).card
def fixed := fun (e : K) (v : V) => match v with
        | Sum.inl t => (Sum.inl (!t) : V)
        | Sum.inr (false,i) => Y (i + e)
        | Sum.inr (true,j) => X (j - e)
def rows : K → (V → V) → (V → V) → Option (Bool × K) → V → V := fun (e : K) (F G : V → V) (r : Option (Bool × K)) => match r with
        | none => fixed e
        | some (false,d) => move d F
        | some (true,d) => move d G
def rep := fun u v : V =>
        (u = a ∧ v = b) ∨
        ((u = a ∨ u = b) ∧ (v = X 0 ∨ v = Y 0)) ∨
        (∃ d : K, u = X 0 ∧ v = Y d) ∨
        (∃ d : K, 1 ≤ d.val ∧ d.val ≤ 15 ∧
          ((u = X 0 ∧ v = X d) ∨ (u = Y 0 ∧ v = Y d)))
def tests := fun (e : K) (F G : V → V) =>
        valid F ∧ valid G ∧
        (∀ u v, rep u v → ∃! r, rows e F G r u = v) ∧
        h (fixed e) F ∧ h (fixed e) G ∧
        (∀ d : K, 1 ≤ d.val → d.val ≤ 15 →
          h F (move d F) ∧ h G (move d G)) ∧
        (∀ d : K, h F (move d G))

abbrev R := Option (Bool × K)
abbrev M := V → V
def family (T : Set M) : Prop := (∀ m ∈ T, valid m) ∧ (∀ u v, u ≠ v → ∃! m, m ∈ T ∧ m u = v) ∧
          (∀ m ∈ T, ∀ n ∈ T, m ≠ n → h m n) ∧
          (∀ m ∈ T, ∀ d : K, move d m ∈ T)

end Orb
end

namespace Orb

private theorem moveStart (m : M) : move 0 m = m := by
  ext v
  change tr 0 (m (tr (-0) v)) = m v
  have zero (x : V) : tr 0 x = x := by
    rcases x with _|⟨_,_⟩ <;> simp [tr]
  rw [neg_zero,zero,zero]

private theorem frontDistinct {u v : V} (hr : rep u v) : u ≠ v := by
  rcases hr with (⟨rfl,rfl⟩|⟨h1,h2⟩|⟨d,rfl,rfl⟩|⟨d,hd,_,h1⟩)
  · exact Bool.false_ne_true ∘ Sum.inl.inj
  · rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> simp [a,b,X,Y]
  · simp [X,Y]
  · have ne : (0:K) ≠ d := by
      rintro rfl
      simp at hd
    rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [X,Y,ne]

private theorem frontTests {T : Set M} (ht : family T) (e : K) (F G : M)
    (rg : T = Set.range (rows e F G)) (inj : Function.Injective (rows e F G)) :
    tests e F G := by
  have mem (r : R) : rows e F G r ∈ T := rg.symm ▸ Set.mem_range_self r
  have f0 : rows e F G (some (false,0)) = F := moveStart _
  have g0 : rows e F G (some (true,0)) = G := moveStart _
  have hf : F ∈ T := f0 ▸ mem _
  have hg : G ∈ T := g0 ▸ mem _
  have hj (r t : R) (hne : r ≠ t) : h (rows e F G r) (rows e F G t) :=
    ht.2.2.1 _ (mem r) _ (mem t) (mt (@inj r t) hne)
  refine ⟨ht.1 _ hf,ht.1 _ hg,?_,?_,?_,?_,?_⟩
  · intro u v huv
    obtain ⟨m,⟨hm,hem⟩,uniq⟩ := ht.2.1 u v (frontDistinct huv)
    rw [rg] at hm
    obtain ⟨r,rfl⟩ := hm
    exact ⟨r,hem,fun t h' => inj (uniq _ ⟨mem t,h'⟩)⟩
  · exact f0 ▸ hj none (some (false,0)) (by simp)
  · exact g0 ▸ hj none (some (true,0)) (by simp)
  · intro d hd _
    have dne : (0:K) ≠ d := by rintro rfl; simp at hd
    have p1 := hj (some (false,0)) (some (false,d)) (by simp [dne])
    have p2 := hj (some (true,0)) (some (true,d)) (by simp [dne])
    rw [f0] at p1
    rw [g0] at p2
    exact ⟨p1,p2⟩
  · intro d
    have both := hj (some (false,0)) (some (true,d)) (by simp)
    rw [f0] at both
    exact both

private theorem frontRange {T : Set M} (ht : family T) (e : K) (F G : M)
    (he : fixed e ∈ T) (hf : F ∈ T) (hg : G ∈ T)
    (fx : F a = X 0) (gy : G a = Y 0) :
    T = Set.range (rows e F G) ∧ Function.Injective (rows e F G) := by
  have mem (r : R) : rows e F G r ∈ T := by
    rcases r with _|⟨_|_,d⟩
    · exact he
    · exact ht.2.2.2 F hf d
    · exact ht.2.2.2 G hg d
  have atA (z : Bool) (d : K) : rows e F G (some (z,d)) a = Sum.inr (z,d) := by
    cases z
    · change tr d (F a) = _
      rw [fx]
      simp [tr, X]
    · change tr d (G a) = _
      rw [gy]
      simp [tr, Y]
  have atB : rows e F G none a = b := rfl
  constructor
  · ext m
    constructor
    · intro hm
      have hn := (ht.1 m hm).2 a
      have ex : ∃ r : R, rows e F G r a = m a := by
        cases eq : m a with
        | inl z =>
          cases z
          · exact False.elim (hn eq)
          · exact ⟨none,atB⟩
        | inr y => exact ⟨some y,atA y.1 y.2⟩
      obtain ⟨r,hr⟩ := ex
      exact ⟨r,(ht.2.1 a (m a) hn.symm).unique ⟨mem r,hr⟩ ⟨hm,rfl⟩⟩
    · rintro ⟨r,rfl⟩
      exact mem r
  · intro r t heq
    have ha := congrFun heq a
    rcases r with _|⟨z,d⟩ <;> rcases t with _|⟨w,l⟩ <;>
      simp only [atA,atB,b,Sum.inr.injEq, Prod.mk.injEq,Option.some.injEq,
        reduceCtorEq] at ha ⊢
    simp_all only [and_self]

private def frontRev : R → R := Option.map (fun p => (!p.1,p.2))

theorem forward (T : Set M) (ht : family T) (fixedRow : ∃ e : K, fixed e ∈ T) :
    ∃ (e : K) (F G : M), tests e F G ∧ cross G ≤ cross F ∧ T = Set.range (rows e F G) := by
  obtain ⟨e,he⟩ := fixedRow
  obtain ⟨F,⟨hf,fx⟩,_⟩ := ht.2.1 a (X 0) (by simp [a,X])
  obtain ⟨G,⟨hg,gy⟩,_⟩ := ht.2.1 a (Y 0) (by simp [a,Y])
  obtain ⟨rg,inj⟩ := frontRange ht e F G he hf hg fx gy
  rcases le_total (cross G) (cross F) with hle|hle
  · exact ⟨e,F,G,frontTests ht e F G rg inj,hle,rg⟩
  · have inv : Function.Involutive frontRev := by
      rintro (_|⟨_|_,d⟩) <;> rfl
    have eq : rows e G F = (rows e F G) ∘ frontRev := by
      funext r
      rcases r with _|⟨_|_,d⟩ <;> rfl
    have rg' : T = Set.range (rows e G F) := by
      rw [eq,Set.range_comp, inv.surjective.range_eq, Set.image_univ, ← rg]
    have inj' : Function.Injective (rows e G F) := by
      rw [eq]
      exact inj.comp inv.injective
    exact ⟨e,G,F,frontTests ht e G F rg' inj',hle,rg'⟩

end Orb

namespace Orb

theorem getFixed (T : Set M) (ht : family T) : ∃ e : K, fixed e ∈ T := by
  obtain ⟨m, ⟨hm, ha⟩, hu⟩ := ht.2.1 a b (by simp [a, b])
  obtain ⟨hinv, hfree⟩ := ht.1 m hm
  have hb : m b = a := by rw [← ha, hinv a]
  have stable (i : K) : move i m = m := by
    refine hu _ ⟨ht.2.2.2 m hm i, ?_⟩
    change tr i (m a) = b
    rw [ha]
    rfl
  have hx (i : K) : m (X i) = tr i (m (X 0)) := by
    calc
      m (X i) = move i m (X i) := by rw [stable]
      _ = _ := by simp [move, tr, X]
  obtain ⟨e, he⟩ : ∃ e, m (X 0) = Y e := by
    cases h0 : m (X 0) with
    | inl t =>
      have hc := hinv (X 0)
      rw [h0] at hc
      cases t
      · change m a = X 0 at hc
        rw [ha] at hc
        cases hc
      · change m b = X 0 at hc
        rw [hb] at hc
        cases hc
    | inr pair =>
      rcases pair with ⟨t, d⟩
      cases t
      · change m (X 0) = X d at h0
        have hc := hinv (X 0)
        rw [h0, hx d, h0] at hc
        have hd : d + d = 0 := by simpa [tr, X] using hc
        rw [← two_mul] at hd
        have hz : d = 0 := by
          have htwo : (16 : K) * 2 = 1 := by decide
          have hmul := congrArg (fun t : K => 16 * t) hd
          simpa only [← mul_assoc, htwo, one_mul, mul_zero] using hmul
        rw [hz] at h0
        exact (hfree _ h0).elim
      · exact ⟨d, rfl⟩
  have hxy (i : K) : m (X i) = Y (i + e) := by
    rw [hx, he]
    change Y (e + i) = _
    rw [add_comm]
  have hyx (j : K) : m (Y j) = X (j - e) := by
    have hc := hinv (X (j - e))
    rw [hxy, sub_add_cancel] at hc
    exact hc
  have heq : m = fixed e := by
    funext v
    rcases v with (t | ⟨t, i⟩)
    · cases t
      · exact ha
      · exact hb
    · cases t
      · exact hxy i
      · exact hyx i
  exact ⟨e, heq ▸ hm⟩

end Orb

open scoped Classical
namespace Orb

private def rowMark : V → ℕ
  | .inr (true, _) => 1
  | _ => 0

private theorem rowMark_move (d : K) (v : V) : rowMark (tr d v) = rowMark v := by
  rcases v with t | ⟨(_ | _), i⟩ <;> rfl

private theorem rowMark_sum (v : V) :
    rowMark v = ∑ j : K, if v = Y j then 1 else 0 := by
  rcases v with t | ⟨(_ | _), i⟩ <;> simp [rowMark, Y]

private theorem rowMark_cross (m : M) :
    (∑ d : K, rowMark (move d m (X 0))) = cross m := by
  calc
    _ = ∑ d : K, rowMark (m (X (-d))) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [move, rowMark_move]
      simp [X, tr]
    _ = ∑ i : K, rowMark (m (X i)) :=
      Equiv.sum_comp (Equiv.neg K) (fun i => rowMark (m (X i)))
    _ = cross m := by
      unfold cross
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases m (X i) with t | ⟨(_ | _), j⟩ <;> simp [rowMark, Y]

private theorem rowMark_total (e : K) (F G : M) (ht : tests e F G) :
    cross F + cross G = 30 := by
  have col (j : K) :
      (∑ r : R, if rows e F G r (X 0) = Y j then (1 : ℕ) else 0) = 1 := by
    obtain ⟨r,hr,hu⟩ := ht.2.2.1 (X 0) (Y j) (Or.inr (Or.inr (Or.inl ⟨j,rfl,rfl⟩)))
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · exact fun s _ h => ite_eq_right (fun h' => h (hu s h'))
    · simp
  have total : (∑ r : R, rowMark (rows e F G r (X 0))) = 31 := by
    simp_rw [rowMark_sum]
    rw [Finset.sum_comm]
    simp [col, K, ZMod.card]
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at total
  change 1 + ((∑ d : K, rowMark (move d G (X 0))) +
    ∑ d : K, rowMark (move d F (X 0))) = 31 at total
  rw [rowMark_cross, rowMark_cross] at total
  omega

private def orbitTag : V → Bool
  | .inl _ => false
  | .inr (t,_) => t

private def orbitColor (m : M) : V → Bool
  | .inl t => orbitTag (m (.inl t))
  | .inr (t,_) => t

private theorem orbitColor_tr (m : M) (d : K) (v : V) :
    orbitColor m (tr d v) = orbitColor m v := by
  rcases v with t | ⟨t, i⟩ <;> rfl

private theorem rowMark_positive (m : M) (ok : valid m) (hc : h m (move 1 m)) :
    0 < cross m := by
  by_contra hn
  have no (i j : K) : m (X i) ≠ Y j := by
    intro he
    exact hn (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,he⟩⟩)
  have inv (v : V) : orbitColor m (m v) = orbitColor m v := by
    have back := ok.1 v
    cases v with
    | inl t =>
      change orbitColor m (m (.inl t)) = orbitTag (m (.inl t))
      rcases he : m (.inl t) with s | ⟨s,j⟩
      · rw [he] at back
        change orbitTag (m (.inl s)) = false
        rw [back]
        rfl
      · rfl
    | inr u =>
      obtain ⟨t,i⟩ := u
      rcases he : m (.inr (t,i)) with s | ⟨s,j⟩
      · rw [he] at back
        change orbitTag (m (.inl s)) = t
        rw [back]
        rfl
      · rw [he] at back
        cases t <;> cases s
        · rfl
        · exact False.elim (no i j he)
        · exact False.elim (no j i back)
        · rfl
  have hinv (v : V) : orbitColor m (move 1 m v) = orbitColor m v := by
    rw [move, orbitColor_tr, inv, orbitColor_tr]
  exact Bool.false_ne_true (hc (orbitColor m) inv hinv (X 0) (Y 0))

theorem countFG (e : K) (F G : M) (ht : tests e F G) :
    cross F + cross G = 30 ∧ cross F ≤ 29 ∧ cross G ≤ 29 := by
  have both := ht.2.2.2.2.2.1 1 (by decide) (by decide)
  have hf := rowMark_positive F ht.1 both.1
  have hg := rowMark_positive G ht.2.1 both.2
  have eq := rowMark_total e F G ht
  omega

end Orb

namespace Orb

private theorem backTr (d e : K) (v : V) : tr d (tr e v) = tr (e+d) v := by
  rcases v with t | ⟨t, i⟩ <;> simp [tr, add_assoc]

private theorem backZero (v : V) : tr 0 v = v := by
  rcases v with t | ⟨t, i⟩ <;> simp [tr]

private theorem backLeft (d : K) (v : V) : tr (-d) (tr d v) = v := by
  rw [backTr, add_neg_cancel, backZero]

private theorem backRight (d : K) (v : V) : tr d (tr (-d) v) = v := by
  rw [backTr, neg_add_cancel, backZero]

private theorem backMove (d e : K) (F : M) : move d (move e F) = move (e+d) F := by
  funext v
  simp only [move, backTr, neg_add_rev]

private theorem backFixed (d e : K) : move d (fixed e) = fixed e := by
  funext v
  rcases v with t | ⟨(_|_),i⟩
  · rfl
  · simp [move, fixed, tr, Y]
    abel
  · simp [move, fixed, tr, X]
    abel

private theorem backFixedValid (e : K) : valid (fixed e) := by
  constructor
  · rintro (t | ⟨(_|_), i⟩) <;> simp [fixed, X, Y]
  · rintro ((_|_) | ⟨(_|_), i⟩) <;> simp [fixed, X, Y]

private theorem backValid (d : K) {F : M} (hv : valid F) : valid (move d F) := by
  constructor
  · intro v
    simp only [move, backLeft, hv.1 (tr (-d) v), backRight]
  · intro v he
    have hx := congrArg (tr (-d)) he
    exact hv.2 (tr (-d) v) (by simpa only [move, backLeft] using hx)

private theorem backSymm {F G : M} (hh : h F G) : h G F :=
  fun c hg hf => hh c hf hg

private theorem backShift (d : K) {F G : M} (hh : h F G) : h (move d F) (move d G) := by
  intro c hf hg v w
  have keep (A : M) (ha : ∀ u, c (move d A u) = c u) (u : V) :
      c (tr d (A u)) = c (tr d u) := by
    simpa only [move, backLeft] using ha (tr d u)
  simpa only [backRight] using
    hh (fun u => c (tr d u)) (keep F hf) (keep G hg) (tr (-d) v) (tr (-d) w)

private theorem backShiftFixed {e : K} {F : M} (hh : h (fixed e) F) (d : K) :
    h (fixed e) (move d F) := by
  simpa only [backFixed] using backShift d hh

private theorem backPair {F G : M} (d e : K) (hh : h F (move (e - d) G)) :
    h (move d F) (move e G) := by
  simpa only [backMove, sub_add_cancel] using backShift d hh

private theorem backSame {F : M} (hs : ∀ d : K, 1 ≤ d.val → d.val ≤ 15 → h F (move d F))
    (d e : K) (ne : move d F ≠ move e F) : h (move d F) (move e F) := by
  have nz : e-d ≠ 0 := sub_ne_zero.mpr (fun he => ne (by rw [he]))
  have hn : 0 < (e-d).val := ZMod.val_pos.mpr nz
  by_cases hle : (e-d).val ≤ 15
  · exact backPair d e (hs _ hn hle)
  have hv : (d-e).val = 31 - (e-d).val := by
    rw [← neg_sub, ZMod.neg_val, ite_eq_right nz]
  have hb : (e-d).val < 31 := ZMod.val_lt _
  exact backSymm (backPair e d (hs _ (by omega) (by omega)))

theorem back (e : K) (F G : M) (ht : tests e F G)
    (hu : ∀ u v : V, u ≠ v → ∃! m, m ∈ Set.range (rows e F G) ∧ m u = v) :
    family (Set.range (rows e F G)) := by
  obtain ⟨vf, vg, _, hf, hg, hs, hm⟩ := ht
  refine ⟨?_, hu, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    rcases r with _ | ⟨(_|_),d⟩
    · exact backFixedValid e
    · exact backValid d vf
    · exact backValid d vg
  · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ ne
    rcases r with _ | ⟨(_|_),d⟩ <;> rcases s with _ | ⟨(_|_),g⟩ <;>
      simp only [rows] at ne ⊢
    · exact (ne rfl).elim
    · exact backShiftFixed hf g
    · exact backShiftFixed hg g
    · exact backSymm (backShiftFixed hf d)
    · exact backSame (fun i hi hl => (hs i hi hl).1) d g ne
    · exact backPair d g (hm _)
    · exact backSymm (backShiftFixed hg d)
    · exact backSymm (backPair g d (hm _))
    · exact backSame (fun i hi hl => (hs i hi hl).2) d g ne
  · rintro _ ⟨r, rfl⟩ d
    rcases r with _ | ⟨(_|_),g⟩
    · exact ⟨none, (backFixed d e).symm⟩
    · exact ⟨some (false,g+d), (backMove d g F).symm⟩
    · exact ⟨some (true,g+d), (backMove d g G).symm⟩

end Orb

namespace Orb

private theorem urTrAdd (i j : K) (v : V) : tr i (tr j v) = tr (j+i) v := by
  rcases v with t | ⟨t,x⟩ <;> simp [tr,add_assoc]

private theorem urNeg (i : K) (v : V) : tr (-i) (tr i v) = v := by
  rw [urTrAdd,add_neg_cancel]
  rcases v with t | ⟨t,x⟩ <;> simp [tr]

private theorem urPos (i : K) (v : V) : tr i (tr (-i) v) = v := by
  simpa using urNeg (-i) v

private theorem urComp (i j : K) (m : M) : move i (move j m) = move (j+i) m := by
  funext v
  simp only [move,urTrAdd,neg_add_rev]

private theorem urClose (e : K) (F G : M) {m : M} (hm : m ∈ Set.range (rows e F G)) (i : K) :
    move i m ∈ Set.range (rows e F G) := by
  obtain ⟨r,rfl⟩ := hm
  rcases r with _ | ⟨(_|_),j⟩
  · refine ⟨none,?_⟩
    funext v
    rcases v with t | ⟨(_|_),x⟩ <;> simp [rows,move,tr,fixed,X,Y]
    all_goals abel
  · exact ⟨some (false,j+i),(urComp i j F).symm⟩
  · exact ⟨some (true,j+i),(urComp i j G).symm⟩

private theorem urInv (e : K) (F G : M) (ht : tests e F G) {m : M}
    (hm : m ∈ Set.range (rows e F G)) : Function.Involutive m := by
  obtain ⟨r,rfl⟩ := hm
  intro v
  rcases r with _ | ⟨(_|_),j⟩
  · rcases v with (_|_) | ⟨(_|_),x⟩ <;> simp [rows,fixed,X,Y]
  · change move j F (move j F v) = v
    simp only [move,urNeg,ht.1.1 _,urPos]
  · change move j G (move j G v) = v
    simp only [move,urNeg,ht.2.1.1 _,urPos]

private theorem urExtend (P : V → V → Prop) (hrep : ∀ u v, rep u v → P u v)
    (flip : ∀ {u v}, P u v → P v u) (shift : ∀ i u v, P u v → P (tr i u) (tr i v)) :
    ∀ u v : V, u ≠ v → P u v := by
  have pin (p : V) (hp : p = a ∨ p = b) (L : K → V) (hl : L = X ∨ L = Y) (i : K) :
      P p (L i) := by
    have hv : L 0 = X 0 ∨ L 0 = Y 0 := by rcases hl with rfl|rfl <;> simp
    have h := shift i _ _ (hrep p (L 0) (Or.inr (Or.inl ⟨hp,hv⟩)))
    rcases hp with rfl|rfl <;> rcases hl with rfl|rfl <;> simpa [tr,a,b,X,Y] using h
  have sh (L W : K → V) (hl : L = X ∨ L = Y) (hw : W = X ∨ W = Y) (i j : K)
      (prem : P (L 0) (W (j-i))) : P (L i) (W j) := by
    have h := shift i _ _ prem
    rcases hl with rfl|rfl <;> rcases hw with rfl|rfl <;> simpa [tr,X,Y] using h
  have across (i j : K) : P (X i) (Y j) := by
    apply sh X Y (Or.inl rfl) (Or.inr rfl)
    exact hrep _ _ (Or.inr (Or.inr (Or.inl ⟨_,rfl,rfl⟩)))
  have short (L : K → V) (hl : L = X ∨ L = Y) (i j : K)
      (lo : 1 ≤ (j-i).val) (hi : (j-i).val ≤ 15) : P (L i) (L j) := by
    apply sh L L hl hl
    apply hrep
    refine Or.inr (Or.inr (Or.inr ⟨j-i,lo,hi,?_⟩))
    rcases hl with rfl|rfl <;> simp
  have same (L : K → V) (hl : L = X ∨ L = Y) (i j : K) (hne : L i ≠ L j) : P (L i) (L j) := by
    have hn : j-i ≠ 0 := sub_ne_zero.mpr (fun he => hne (congrArg L he.symm))
    have hv := (ZMod.val_ne_zero _).mpr hn
    by_cases h : (j-i).val ≤ 15
    · exact short L hl i j (by omega) h
    have hv' := ZMod.val_lt (j-i)
    have hneg : (i-j).val = 31 - (j-i).val := by
      rw [← neg_sub j i,ZMod.neg_val,ite_eq_right hn]
    exact flip (short L hl j i (by omega) (by omega))
  have classify (u : V) : u = a ∨ u = b ∨ (∃ i, u = X i) ∨ (∃ i, u = Y i) := by
    rcases u with (_|_) | ⟨(_|_),i⟩ <;> simp [a,b,X,Y]
  have ab : P a b := hrep _ _ (Or.inl ⟨rfl,rfl⟩)
  intro u v hne
  rcases classify u with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases classify v with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact (hne rfl).elim
  · exact ab
  · exact pin a (Or.inl rfl) X (Or.inl rfl) j
  · exact pin a (Or.inl rfl) Y (Or.inr rfl) j
  · exact flip ab
  · exact (hne rfl).elim
  · exact pin b (Or.inr rfl) X (Or.inl rfl) j
  · exact pin b (Or.inr rfl) Y (Or.inr rfl) j
  · exact flip (pin a (Or.inl rfl) X (Or.inl rfl) i)
  · exact flip (pin b (Or.inr rfl) X (Or.inl rfl) i)
  · exact same X (Or.inl rfl) i j hne
  · exact across i j
  · exact flip (pin a (Or.inl rfl) Y (Or.inr rfl) i)
  · exact flip (pin b (Or.inr rfl) Y (Or.inr rfl) i)
  · exact flip (across j i)
  · exact same Y (Or.inr rfl) i j hne

theorem uniqueRev (e : K) (F G : M) (ht : tests e F G) :
    ∀ u v : V, u ≠ v → ∃! m, m ∈ Set.range (rows e F G) ∧ m u = v := by
  apply urExtend (fun u v => ∃! m, m ∈ Set.range (rows e F G) ∧ m u = v)
  · intro u v huv
    obtain ⟨r,hr,uniq⟩ := ht.2.2.1 u v huv
    refine ⟨rows e F G r, ⟨⟨r,rfl⟩,hr⟩,?_⟩
    rintro m ⟨⟨s,rfl⟩,hs⟩
    exact congrArg (rows e F G) (uniq s hs)
  · rintro u v ⟨m,⟨hm,he⟩,uniq⟩
    refine ⟨m,⟨hm,by rw [← he,urInv e F G ht hm]⟩,?_⟩
    rintro n ⟨hn,hn'⟩
    exact uniq n ⟨hn,by rw [← hn',urInv e F G ht hn]⟩
  · rintro i u v ⟨m,⟨hm,he⟩,uniq⟩
    refine ⟨move i m, ⟨urClose e F G hm i,by simp only [move,urNeg,he]⟩,?_⟩
    rintro n ⟨hn,hn'⟩
    have eq := uniq (move (-i) n) ⟨urClose e F G hn (-i), by simp only [move,neg_neg,hn',urNeg]⟩
    rw [← eq]
    funext x
    simp only [move,neg_neg,urPos]

end Orb

open Orb


theorem Conjectures.PerfectFactorsSixtyFour.TwoOrbitCriterion : (by
    classical
    exact let K := ZMod 31
      let V := Bool ⊕ (Bool × K)
      let a : V := Sum.inl false
      let b : V := Sum.inl true
      let X := fun i : K => (Sum.inr (false, i) : V)
      let Y := fun i : K => (Sum.inr (true, i) : V)
      let tr := fun (d : K) (v : V) => match v with
        | Sum.inl t => (Sum.inl t : V)
        | Sum.inr (t,i) => (Sum.inr (t,i + d) : V)
      let move := fun (d : K) (m : V → V) (v : V) => tr d (m (tr (-d) v))
      let valid := fun m : V → V =>
        Function.Involutive m ∧ ∀ v, m v ≠ v
      let h := fun (m n : V → V) =>
        ∀ c : V → Bool, (∀ v, c (m v) = c v) → (∀ v, c (n v) = c v) →
          ∀ v w, c v = c w
      let cross := fun m : V → V =>
        (Finset.univ.filter fun i : K => ∃ j, m (X i) = Y j).card
      let fixed := fun (e : K) (v : V) => match v with
        | Sum.inl t => (Sum.inl (!t) : V)
        | Sum.inr (false,i) => Y (i + e)
        | Sum.inr (true,j) => X (j - e)
      let rows : K → (V → V) → (V → V) → Option (Bool × K) → V → V := fun (e : K) (F G : V → V) (r : Option (Bool × K)) => match r with
        | none => fixed e
        | some (false,d) => move d F
        | some (true,d) => move d G
      let rep := fun u v : V =>
        (u = a ∧ v = b) ∨
        ((u = a ∨ u = b) ∧ (v = X 0 ∨ v = Y 0)) ∨
        (∃ d : K, u = X 0 ∧ v = Y d) ∨
        (∃ d : K, 1 ≤ d.val ∧ d.val ≤ 15 ∧
          ((u = X 0 ∧ v = X d) ∨ (u = Y 0 ∧ v = Y d)))
      let tests := fun (e : K) (F G : V → V) =>
        valid F ∧ valid G ∧
        (∀ u v, rep u v → ∃! r, rows e F G r u = v) ∧
        h (fixed e) F ∧ h (fixed e) G ∧
        (∀ d : K, 1 ≤ d.val → d.val ≤ 15 →
          h F (move d F) ∧ h G (move d G)) ∧
        (∀ d : K, h F (move d G))
      ∀ T : Set (V → V),
        (((∀ m ∈ T, valid m) ∧ (∀ u v, u ≠ v → ∃! m, m ∈ T ∧ m u = v) ∧
          (∀ m ∈ T, ∀ n ∈ T, m ≠ n → h m n) ∧
          (∀ m ∈ T, ∀ d : K, move d m ∈ T)) ↔
         (∃ (e : K) (F G : V → V), tests e F G ∧
           15 ≤ cross F ∧ cross F ≤ 29 ∧ cross F + cross G = 30 ∧
           T = Set.range (rows e F G)))) := by
  classical
  intro K' V' a' b' X' Y' tr' move' valid' h' cross' fixed' rows' rep' tests'
  have etr : tr' = tr := by
    funext d v
    rcases v with _|⟨_,_⟩ <;> rfl
  have em : move' = move := by
    unfold move'
    rw [etr]
    rfl
  have ef : fixed' = fixed := by
    funext e v
    rcases v with _|⟨_|_,_⟩ <;> rfl
  have er : rows' = rows := by
    funext e F G r
    rcases r with _|⟨_|_,d⟩
    · exact congrFun ef e
    · exact congrFun (congrFun em d) F
    · exact congrFun (congrFun em d) G
  have ex : tests' = tests := by
    unfold tests'
    rw [er,ef,em]
    rfl
  rw [ex,er,em]
  change ∀ T : Set M, family T ↔ ∃ (e : K) (F G : M), tests e F G ∧
    15 ≤ cross F ∧ cross F ≤ 29 ∧ cross F + cross G = 30 ∧ T = Set.range (rows e F G)
  intro T
  constructor
  · intro ht
    obtain ⟨e,F,G,t,le,eq⟩ := forward T ht (getFixed T ht)
    obtain ⟨sum,l,_⟩ := countFG e F G t
    exact ⟨e,F,G,t,by omega,l,sum,eq⟩
  · rintro ⟨e,F,G,t,_,_,_,rfl⟩
    exact back e F G t (uniqueRev e F G t)
