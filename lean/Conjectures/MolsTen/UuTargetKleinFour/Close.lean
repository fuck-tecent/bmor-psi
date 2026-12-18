import Conjectures.MolsTen.UuTargetKleinFour.Model
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen

namespace Cl

theorem one_bit (k i : Nat) : (one k).testBit i = decide (k = i) := by
  simp [one, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem lor_bit (x y k : Nat) :
    (Nat.lor x y).testBit k = true ↔ x.testBit k = true ∨ y.testBit k = true := by
  simp [Nat.testBit_or]

theorem clear_of (x y : Nat) (h : ∀ i, x.testBit i = true → y.testBit i = true → False) :
    clear x y = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and]
  exact fun hx => Bool.eq_false_iff.mpr (h i hx)

def Fits (z n : Nat) : Prop := ∀ i, n ≤ i → z.testBit i = false

theorem loc_ok : ∀ i : Fin 108, loc (one i.val) = i.val := by decide +kernel

theorem bottom (r : Nat) (hn : r ≠ 0) :
    ∃ k : Nat, r.testBit k = true ∧ (∀ i, r.testBit i = true → k ≤ i) ∧
    (∀ i, (r.testBit i && !(r-1).testBit i) = decide (k = i)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : r % 2 = 1
    · refine ⟨0,by simp [h],fun i _ => Nat.zero_le i,?_⟩
      intro i
      cases i with
      | zero => simp; omega
      | succ i =>
        have hdiv : (r-1)/2 = r/2 := by omega
        simp [Nat.testBit_succ,hdiv]
    obtain ⟨k,hk,hl,hb⟩ := ih (r/2) (by omega) (by omega)
    refine ⟨k+1,by simpa only [Nat.testBit_succ] using hk,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simp [h] at hi
      | succ i => exact Nat.succ_le_succ (hl i (by simpa only [Nat.testBit_succ] using hi))
    · intro i
      cases i with
      | zero => simp [h]
      | succ i =>
        have hdiv : (r-1)/2 = r/2-1 := by omega
        simpa [Nat.testBit_succ,hdiv] using hb i

theorem first_spec (r : Nat) (hn : r ≠ 0) (hr : Fits r 108) :
    ∃ k : Nat, k < 108 ∧ first r = one k ∧ r.testBit k = true ∧ ∀ i, r.testBit i = true → k ≤ i := by
  obtain ⟨k,hk,hl,hb⟩ := bottom r hn
  have hk' : k < 108 := by
    by_contra! e
    rw [hr k e] at hk
    contradiction
  have hbnd : r < 2^108 := by
    apply (Nat.log2_lt hn).mp
    by_contra! hh
    have hh' := hr r.log2 hh
    simp [Nat.testBit_log2 hn] at hh'
  refine ⟨k,hk',?_,hk,hl⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change (r &&& (2^108-r)).testBit i = (one k).testBit i
  have he : 2^108-r = 2^108-((r-1)+1) := by omega
  rw [he,Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega),one_bit]
  by_cases hi : i < 108
  · simpa [hi] using hb i
  · simp [hi,show k ≠ i by omega]

theorem bits_aux {r n i : Nat} (hr : Fits r 108)
    (hs : ∀ j, r.testBit j = true → 108 ≤ j+n) (hi : r.testBit i = true) :
    i / 3 ∈ bits n r := by
  induction n generalizing r with
  | zero => simp [hr i (by have := hs i hi; omega)] at hi
  | succ n ih =>
    have hn : r ≠ 0 := by intro e; simp [e] at hi
    obtain ⟨k,hk,he,hkt,hl⟩ := first_spec r hn hr
    have hlo : loc (one k) = k := loc_ok ⟨k,hk⟩
    simp only [bits, beq_iff_eq, ite_eq_right hn, he,hlo, List.mem_cons]
    by_cases eq : i = k
    · left; exact congrArg (· / 3) eq
    right
    apply ih
    · intro j hj
      simp [Nat.testBit_xor,one_bit,hr j hj,show k ≠ j by omega]
    · intro j hj
      by_cases hkj : k = j
      · subst j
        simp [Nat.testBit_xor,one_bit,hkt] at hj
      · simp [Nat.testBit_xor,one_bit,hkj] at hj
        have := hl j hj
        have h0 := hs k hkt
        omega
    · simp [Nat.testBit_xor, one_bit, hi, Ne.symm eq]

theorem bits_mem {r i : Nat} (hr : Fits r 108) (hi : r.testBit i = true) :
    i / 3 ∈ bits 108 r :=
  bits_aux hr (fun _ _ => by omega) hi

def code (e : Edge) : Nat := 6*e.1.val+e.2.val

theorem code_lt (e : Edge) : code e < 36 := by unfold code; omega

theorem code_left (e : Edge) : code e / 6 = e.1.val := by unfold code; omega
theorem code_right (e : Edge) : code e % 6 = e.2.val := by unfold code; omega

theorem code_inj {e g : Edge} : code e = code g → e = g := by
  intro he
  apply Prod.ext
  · apply Fin.ext
    rw [← code_left e, ← code_left g, he]
  · apply Fin.ext
    rw [← code_right e, ← code_right g, he]

theorem top_code (t : Packed) (a : Ax) (h : Mark) :
    tops (coord t a) h.val = code (readT t a h) := by
  let d := Nat.land (Nat.shiftRight (coord t a) (6*h.val)) 63
  change d % 36 = 6 * ((d/6) % 6) + d % 6
  omega

theorem entry_val (f : Packed) (a : Ax) (p : Place) :
    entry (coord f a) p.val = (decode f a p).val := by rfl

theorem erase_bit (r z i : Nat) :
    (erase r z).testBit i = true ↔ r.testBit i = true ∧ z.testBit i = false := by
  simp only [erase, Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases r.testBit i <;> cases z.testBit i <;> decide

theorem tint_fits (c h z : Nat) : Fits (erase (tintMask c h) z) 108 := by
  intro j hj
  have hm : many.testBit j = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show many < 2^108 by decide)
      (Nat.pow_le_pow_right (by decide) hj))
  simp [erase,tintMask,stripe,Nat.testBit_xor,Nat.testBit_and,hm]

theorem many_digit :
    ∀ (d : Fin 36) (m : Mark), ((many * m.val) >>> (3*d.val)) &&& 7 = m.val := by
  decide +kernel

theorem many_bit : ∀ d : Fin 36, many.testBit (3*d.val) = true := by
  decide +kernel

theorem tint_bit {c : Nat} {e : Edge} {m : Mark} (ht : edgeAt c e = m.val) :
    (tintMask c m.val).testBit (3*code e) = true := by
  let d : Fin 36 := ⟨code e,code_lt e⟩
  let k := 3*code e
  have hd : (c >>> k) &&& (2^3-1) = ((many * m.val) >>> k) &&& (2^3-1) :=
    ht.trans (many_digit d m).symm
  have hb (i : Nat) (hi : i < 3) :
      (c ^^^ many*m.val).testBit (i+k) = false := by
    have he := congrArg (fun x : Nat => x.testBit i) hd
    simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,hi,
      decide_true,Bool.true_and,Nat.testBit_shiftRight] at he
    rw [Nat.testBit_xor, Nat.add_comm i k, he]
    simp
  have hm : many.testBit k = true := many_bit d
  have hb0 : (c ^^^ many*m.val).testBit k = false := by simpa using hb 0 (by omega)
  change (tintMask c m.val).testBit k = true
  simp only [tintMask,stripe,Nat.mul_eq,Nat.xor_eq,Nat.land_eq,Nat.lor_eq,Nat.shiftRight_eq',
    Nat.testBit_xor many, Nat.testBit_and, Nat.testBit_or,Nat.testBit_shiftRight,hm,hb0,
    hb 1 (by decide), hb 2 (by decide)]
  rfl

theorem edge_in {c z : Nat} {e : Edge} {m : Mark} (ht : edgeAt c e = m.val)
    (hz : z.testBit (3*code e) = false) :
    code e ∈ bits 108 (erase (tintMask c m.val) z) := by
  have h := bits_mem (tint_fits c m.val z) ((erase_bit _ _ _).mpr ⟨tint_bit ht,hz⟩)
  simpa using h

theorem cell_hit (e : Edge) (i : Nat) :
    (cellBit (code e)).testBit i = true ↔ 3*code e = i := by
  simp [cellBit, one_bit]

theorem cell_same (e g : Edge) :
    (cellBit (code e)).testBit (3*code g) = true ↔ e = g := by
  rw [cell_hit]
  exact ⟨fun he => code_inj (by omega), fun he => by rw [he]⟩

theorem tmask_hit (t : Packed) (a : Ax) (e : Edge) :
    (tmask (coord t a)).testBit (3*code e) = true ↔ ∃ h, readT t a h = e := by
  have e0 : tops (coord t a) 0 = code (readT t a 0) := top_code t a 0
  have e1 : tops (coord t a) 1 = code (readT t a 1) := top_code t a 1
  have e2 : tops (coord t a) 2 = code (readT t a 2) := top_code t a 2
  have e3 : tops (coord t a) 3 = code (readT t a 3) := top_code t a 3
  simp only [tmask, lor_bit, e0, e1, e2, e3, cell_same]
  constructor
  · rintro ((h | h) | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨h,hg⟩
    fin_cases h <;> simp at hg <;> simp [hg]

theorem table0 : ∀ h : Mark, ∃ p : Place, p.val = p0 h.val ∧ onLine h true p := by
  unfold onLine
  decide +kernel

theorem table1 : ∀ h : Mark, ∃ p : Place, p.val = p1 h.val ∧ onLine h true p := by
  unfold onLine
  decide +kernel

theorem row_hit : ∀ (x : Un) (e : Edge),
    (rowMask x.val).testBit (3*code e) = true → x = e.1 := by decide +kernel

theorem col_hit : ∀ (x : Un) (e : Edge),
    (colMask x.val).testBit (3*code e) = true → x = e.2 := by decide +kernel

theorem forbid_miss {f : Packed} {b d : Ax} {e : Edge} {h : Mark}
    (hl : Fresh (decode f) b h true e.1) (hr : Fresh (decode f) d h true e.2) :
    (forbid (coord f b) (coord f d) h.val).testBit (3*code e) = false := by
  obtain ⟨i,hi,hi'⟩ := table0 h
  obtain ⟨j,hj,hj'⟩ := table1 h
  apply Bool.eq_false_iff.mpr
  intro xx
  simp only [forbid,lor_bit,←hi,←hj,entry_val] at xx
  rcases xx with ((hx | hx) | hx | hx)
  · exact hl i hi' (row_hit _ _ hx).symm
  · exact hl j hj' (row_hit _ _ hx).symm
  · exact hr i hi' (col_hit _ _ hx).symm
  · exact hr j hj' (col_hit _ _ hx).symm

theorem both {x y : Bool} (h : x = true ∧ y = true) : (x && y) = true := by simp [h.1,h.2]

def encPair (m : MMap) (a : Ax) (h : Mark) : Pair :=
  (code (m a h 0), code (m a h 1))
def encTri (m : MMap) (h : Mark) : Tri :=
  (encPair m 0 h, encPair m 1 h, encPair m 2 h)
def encHs (m : MMap) : Hs := (encTri m 0,encTri m 1,encTri m 2,encTri m 3)

variable {f t c : Packed} {m : MMap}

theorem opt_mem (hm : Middle (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) :
    encPair m a h ∈ opts (coord f (a+1)) (coord f (a+2)) (coord t a) (coord c a) h.val := by
  let z := Nat.lor (forbid (coord f (a+1)) (coord f (a+2)) h.val) (tmask (coord t a))
  have hz (d : Fin 2) : z.testBit (3*code (m a h d)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    rcases (lor_bit _ _ _).mp hh with hd|hd
    · rw [forbid_miss (hm.left a h d) (hm.right a h d)] at hd
      contradiction
    · obtain ⟨k,hk⟩ := (tmask_hit _ _ _).mp hd
      exact hm.disj a h d k hk.symm
  have h0 := edge_in (m:=shade h 0) (c:=coord c a) (hm.tint a h 0) (hz 0)
  have h1 := edge_in (m:=shade h 1) (c:=coord c a) (hm.tint a h 1) (hz 1)
  have good : ok (code (m a h 0)) (code (m a h 1)) = true := by
    change (!(code (m a h 0) / 6 == code (m a h 1) / 6) &&
      !(code (m a h 0) % 6 == code (m a h 1) % 6)) = true
    simp [code_left, code_right, Fin.val_inj, hm.leftNe a h, hm.rightNe a h]
  have he : (shade h 1).val = (h.val+3) % 4 := by rfl
  rw [he] at h1
  exact List.mem_flatMap.mpr ⟨_,h0,List.mem_map.mpr ⟨_,
    List.mem_filter.mpr ⟨h1,good⟩,rfl⟩⟩

theorem apart_ok (hm : Middle (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) :
    apart (encPair m a h) (encPair m (a+1) h) = true := by
  apply clear_of
  intro i hx hy
  change (Nat.lor (one (code (m a h 0) % 6)) (one (code (m a h 1) % 6))).testBit i = true at hx
  change (Nat.lor (one (code (m (a+1) h 0) / 6))
    (one (code (m (a+1) h 1) / 6))).testBit i = true at hy
  simp only [lor_bit, one_bit, code_right, code_left, decide_eq_true_eq] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hm.apart a h 0 0 (Fin.ext (hx.trans hy.symm))
  · exact hm.apart a h 0 1 (Fin.ext (hx.trans hy.symm))
  · exact hm.apart a h 1 0 (Fin.ext (hx.trans hy.symm))
  · exact hm.apart a h 1 1 (Fin.ext (hx.trans hy.symm))

theorem trip_mem (hm : Middle (decode f) (readT t) (readC c) m) (h : Mark) :
    encTri m h ∈ trip f t c h.val := by
  exact List.mem_flatMap.mpr ⟨_,opt_mem hm 0 h,List.mem_flatMap.mpr
    ⟨_,List.mem_filter.mpr ⟨opt_mem hm 1 h,apart_ok hm 0 h⟩,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨opt_mem hm 2 h,both
      ⟨apart_ok hm 1 h,apart_ok hm 2 h⟩⟩, rfl⟩⟩⟩

theorem pair_hit (m : MMap) (a : Ax) (h : Mark) (i : Nat) :
    (pairMask (encPair m a h)).testBit i = true ↔ ∃ d, 3*code (m a h d) = i := by
  simp only [pairMask,encPair,lor_bit,cell_hit]
  constructor
  · rintro (e|e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
  · rintro ⟨d,e⟩
    fin_cases d
    · left; exact e
    · right; exact e

theorem tri_hit (m : MMap) (h : Mark) (i : Nat)
    (he : (triMask (encTri m h)).testBit i = true) :
    ∃ a d, 108*a.val + 3*code (m a h d) = i := by
  simp only [triMask,encTri,lor_bit,Nat.shiftLeft_eq',Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,pair_hit] at he
  rcases he with ⟨d,hd⟩|⟨hi,d,hd⟩|⟨hi,d,hd⟩
  · exact ⟨0,d,by simpa using hd⟩
  · refine ⟨1,d,?_⟩
    change 108*1+3*code (m 1 h d) = i
    omega
  · refine ⟨2,d,?_⟩
    change 108*2+3*code (m 2 h d) = i
    omega

theorem tri_apart (hm : Middle (decode f) (readT t) (readC c) m) {h k : Mark}
    (hne : h ≠ k) (i : Nat)
    (hh : (triMask (encTri m h)).testBit i = true)
    (hk : (triMask (encTri m k)).testBit i = true) : False := by
  obtain ⟨a,d,ha⟩ := tri_hit _ _ _ hh
  obtain ⟨b,j,hb⟩ := tri_hit _ _ _ hk
  have hl := code_lt (m a h d)
  have hr := code_lt (m b k j)
  have e : a = b := Fin.ext (by omega)
  subst b
  have he : m a h d = m a k j := code_inj (by omega)
  have hh' := hm.inject a (show (fun hd : Mark × Fin 2 => m a hd.1 hd.2) (h,d) =
    (fun hd : Mark × Fin 2 => m a hd.1 hd.2) (k,j) from he)
  exact hne (congrArg Prod.fst hh')

theorem walk_ok (hm : Middle (decode f) (readT t) (readC c) m) {g : Hs → Bool}
    (hg : g (encHs m) = true) : walk f t c g = true := by
  apply List.any_eq_true.mpr
  refine ⟨encTri m 0, trip_mem hm 0, List.any_eq_true.mpr ⟨encTri m 1,trip_mem hm 1,?_⟩⟩
  apply both
  refine ⟨clear_of _ _ (tri_apart hm (h:=0) (k:=1) (by decide)),?_⟩
  refine List.any_eq_true.mpr ⟨encTri m 2,trip_mem hm 2,both ⟨?_,?_⟩⟩
  · apply clear_of
    intro i hi hj
    rcases (lor_bit _ _ _).mp hi with hi|hi <;> exact tri_apart hm (by decide) i hi hj
  refine List.any_eq_true.mpr ⟨encTri m 3,trip_mem hm 3,both ⟨?_,hg⟩⟩
  apply clear_of
  intro i hi hj
  rcases (lor_bit _ _ _).mp hi with hi|hi
  · rcases (lor_bit _ _ _).mp hi with hi|hi <;> exact tri_apart hm (by decide) i hi hj
  · exact tri_apart hm (by decide) i hi hj

def spot (a : Ax) (l : Lab) : Nat :=
  if l.val < 4 then 4*a.val+l.val else 12+6*a.val+(l.val-4)
def bundle (v : Triple) : Nat :=
  Nat.lor (one (spot 0 (v 0))) (Nat.lor (one (spot 1 (v 1))) (one (spot 2 (v 2))))

theorem spot_inj {a b : Ax} {l v : Lab} (h : spot a l = spot b v) : a = b ∧ l = v := by
  unfold spot at h
  constructor <;> apply Fin.ext <;> split at h <;> split at h <;> omega

theorem bundle_hit (v : Triple) (i : Nat) :
    (bundle v).testBit i = true ↔ ∃ a, spot a (v a) = i := by
  simp only [bundle,lor_bit,one_bit,decide_eq_true_eq]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨a,ha⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)

theorem arm_bundle : ∀ (a : Ax) (s : Mark) (e : Edge),
    armBits a.val s.val (code e) = bundle (arm a s e) := by
  decide +kernel

theorem pack_at (w : Packed) (a : Ax) : packAt w a.val = coord w a := by fin_cases a <;> rfl
theorem tri_at (m : MMap) (h : Mark) (a : Ax) :
    triAt (encTri m h) a.val = encPair m a h := by fin_cases a <;> rfl

theorem used_miss {a : Ax} {e : Edge} (hu : ¬ Used (readT t) m a e) :
    (usedMask t (encHs m) a.val).testBit (3*code e) = false := by
  have hx (h : Mark) : ¬ (pairMask (encPair m a h)).testBit (3*code e) = true := by
    intro he
    obtain ⟨d,hd⟩ := (pair_hit _ _ _ _).mp he
    exact hu (Or.inr ⟨h,d,code_inj (by omega)⟩)
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [usedMask,encHs,lor_bit,pack_at,tri_at,tmask_hit] at hh
  rcases hh with ht | ((h|h)|h|h)
  · exact hu (Or.inl ht)
  · exact hx 0 h
  · exact hx 1 h
  · exact hx 2 h
  · exact hx 3 h

theorem core_mem {v : Triple} (hc : Core (readT t) (readC c) m v) {k : Nat}
    (hk : k < 12) (hb : (bundle v).testBit k = true) :
    bundle v ∈ core t c (encHs m) k := by
  obtain ⟨a,s,e,hm,hu,rfl⟩ := hc
  rw [← arm_bundle] at hb ⊢
  simp only [armBits,lor_bit,one_bit,decide_eq_true_eq] at hb
  have hd : Nat.div k 4 = a.val := by change k / 4 = _; omega
  have hm' : Nat.mod k 4 = s.val := by change k % 4 = _; omega
  simp only [core,hd,hm',pack_at]
  exact List.mem_map.mpr ⟨code e,edge_in (m:=s) hm (used_miss hu),rfl⟩

theorem tops_mem (t : Packed) (h : Mark) (a : Ax) :
    bundle (topArm (readT t) h a) ∈ topsAt t h.val := by
  unfold topArm
  rw [← arm_bundle,← top_code]
  fin_cases a
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))

theorem mids_mem (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    bundle (midArm m h p) ∈ midsAt (encHs m) h.val := by
  obtain ⟨a,d⟩ := p
  unfold midArm
  rw [← arm_bundle]
  have he : hAt (encHs m) h.val = encTri m h := by fin_cases h <;> rfl
  simp only [midsAt,he,encTri,encPair,List.mem_cons,List.not_mem_nil,or_false]
  fin_cases a <;> fin_cases d
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

def Complete (v : Lab → Triple) : Prop := ∀ a, Function.Bijective (fun i => v i a)

theorem separated {v : Lab → Triple} (hv : Complete v) {i j : Lab} (hne : i ≠ j)
    (k : Nat) (hi : (bundle (v i)).testBit k = true) (hj : (bundle (v j)).testBit k = true) :
    False := by
  obtain ⟨a,ha⟩ := (bundle_hit _ _).mp hi
  obtain ⟨b,hb⟩ := (bundle_hit _ _).mp hj
  obtain ⟨rfl,he⟩ := spot_inj (ha.trans hb.symm)
  exact hne ((hv a).1 he)

theorem small_hit {v : Lab → Triple} (hv : Complete v) (k : Nat) (hk : k < 12) :
    ∃ i, (bundle (v i)).testBit k = true := by
  let a : Ax := ⟨k/4,by omega⟩
  let l : Lab := ⟨k % 4,by omega⟩
  obtain ⟨i,hi⟩ := (hv a).2 l
  refine ⟨i,(bundle_hit _ _).mpr ⟨a,?_⟩⟩
  change v i a = l at hi
  rw [hi]
  simp only [spot,l,a]
  split <;> omega

def Ready (v : Lab → Triple) (g : Nat → List Nat) (x : Nat) : Prop :=
  ∀ i, (∀ k, (bundle (v i)).testBit k = true → x.testBit k = true) ∨
    ((∀ k, (bundle (v i)).testBit k = true → x.testBit k = false) ∧
      ∀ k, k < 12 → (bundle (v i)).testBit k = true → bundle (v i) ∈ g k)

theorem ready_add {v : Lab → Triple} {g : Nat → List Nat} {x : Nat}
    (hv : Complete v) (hr : Ready v g x) (j : Lab) :
    Ready v g (Nat.lor x (bundle (v j))) := by
  intro i
  by_cases he : i = j
  · subst i
    exact Or.inl fun k hk => (lor_bit _ _ _).mpr (Or.inr hk)
  rcases hr i with hh|⟨hy,hg⟩
  · exact Or.inl fun k hk => (lor_bit _ _ _).mpr (Or.inl (hh k hk))
  right
  refine ⟨?_,hg⟩
  intro k hk
  have hm := Bool.eq_false_iff.mpr (separated hv he k hk)
  simp [Nat.testBit_or,hy k hk,hm]

theorem fill_ok {v : Lab → Triple} {g : Nat → List Nat} {x : Nat}
    (hv : Complete v) (hr : Ready v g x) (ks : List Nat) (hks : ∀ k ∈ ks, k < 12) :
    fill g x ks = true := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    have hk := hks k (by simp)
    have hs : ∀ j ∈ ks, j < 12 := fun j hj => hks j (List.mem_cons_of_mem _ hj)
    rw [fill]
    split
    · exact ih hr hs
    rename_i hmiss
    obtain ⟨i,hi⟩ := small_hit hv k hk
    rcases hr i with hh|⟨hx,hg⟩
    · exact (hmiss (hh k hi)).elim
    apply List.any_eq_true.mpr
    refine ⟨bundle (v i),hg k hk hi,both ⟨?_,ih (ready_add hv hr i) hs⟩⟩
    apply clear_of
    intro j hj hj'
    rw [hx j hj'] at hj
    contradiction


def block (v : Lab → Triple) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (bundle (v 0)) (bundle (v 1))) (bundle (v 2))) (bundle (v 3))

theorem ready_block {v : Lab → Triple} (hv : Complete v)
    (hc : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (v i)) :
    Ready v (core t c (encHs m)) (block v) := by
  intro i
  by_cases hi : 4 ≤ i.val
  · right
    refine ⟨?_,fun _ hk he => core_mem (hc i hi) hk he⟩
    intro k hk
    apply Bool.eq_false_iff.mpr
    intro hb
    simp only [block,lor_bit] at hb
    have hne (j : Lab) (hj : j.val < 4) : i ≠ j := by intro hh; subst i; omega
    rcases hb with ((h|h)|h)|h <;> exact separated hv (hne _ (by decide)) k hk h
  left
  intro k hk
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
  rcases he with rfl|rfl|rfl|rfl <;> simp only [block,lor_bit,hk] <;> simp

theorem line_ok {v : Lab → Triple} (hv : Complete v)
    (hc : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (v i))
    (h : Mark)
    (ha : bundle (v 1) ∈ topsAt t (h+2).val)
    (hb : bundle (v 2) ∈ midsAt (encHs m) (partner h).val)
    (hd : bundle (v 3) ∈ midsAt (encHs m) (partner h+2).val) :
    line t c (encHs m) h.val (bundle (v 0)) = true := by
  have ep : (partner h).val = Nat.mod h.val 2 := by fin_cases h <;> rfl
  have eq : (partner h+2).val = Nat.mod h.val 2 + 2 := by fin_cases h <;> rfl
  rw [ep] at hb
  rw [eq] at hd
  apply List.any_eq_true.mpr
  refine ⟨_,ha,both ⟨clear_of _ _ (separated hv (i:=0) (j:=1) (by decide)),?_⟩⟩
  refine List.any_eq_true.mpr ⟨_,hb,both ⟨?_,?_⟩⟩
  · apply clear_of
    intro k hk hj
    rcases (lor_bit _ _ _).mp hk with hk|hk <;> exact separated hv (by decide) k hk hj
  refine List.any_eq_true.mpr ⟨_,hd,both ⟨?_,?_⟩⟩
  · apply clear_of
    intro k hk hj
    simp only [lor_bit] at hk
    rcases hk with (hk|hk)|hk <;> exact separated hv (by decide) k hk hj
  exact fill_ok hv (ready_block hv hc) _ (by decide +kernel)

def layout (a b d e : Triple) (r : Un → Triple) : Lab → Triple :=
  ![a,b,d,e,r 0,r 1,r 2,r 3,r 4,r 5]

theorem layout_big (a b d e : Triple) (r : Un → Triple) (z : Un) :
    layout a b d e r (big z) = r z := by fin_cases z <;> rfl

theorem layout_ok {a b d e : Triple} {r : Un → Triple}
    (h : ∀ i : Ax, ∀ l : Lab, l = a i ∨ l = b i ∨ l = d i ∨ l = e i ∨ ∃ z, l = r z i) :
    Complete (layout a b d e r) := by
  intro i
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro l
  rcases h i l with he|he|he|he|⟨z,he⟩
  · exact ⟨0,he.symm⟩
  · exact ⟨1,he.symm⟩
  · exact ⟨2,he.symm⟩
  · exact ⟨3,he.symm⟩
  · exact ⟨big z,by dsimp only; rw [layout_big,he]⟩

theorem layout_core {a b d e : Triple} {r : Un → Triple}
    (hc : ∀ z, Core (readT t) (readC c) m (r z)) :
    ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (layout a b d e r i) := by
  intro i hi
  let z : Un := ⟨i.val-4,by omega⟩
  have hz : i = big z := by apply Fin.ext; simp only [big,z]; omega
  rw [hz,layout_big]
  exact hc z

theorem seed_eq (v : Ax → Mark) :
    bundle (fun a => small (v a)) = seed (v 0).val (v 1).val (v 2).val := by
  have h (a : Ax) : spot a (small (v a)) = 4*a.val+(v a).val := by simp [spot,small,(v a).isLt]
  simp [bundle,seed,h]

theorem either_ok (hl : Low (readT t) (readC c) m) (h s u w : Mark) (hne : s ≠ h)
    (hh : ∀ j k : Mark, j ≠ h → k ≠ h → j ≠ s → k ≠ s → j ≠ k →
      (j = u ∧ k = w) ∨ (j = w ∧ k = u)) :
    eitherLine t c (encHs m) h.val s.val u.val w.val = true := by
  obtain ⟨v,a,p,q,r,h0,hv,hn,hc,he⟩ := hl h s hne
  let g := layout (fun i => small (v i)) (topArm (readT t) (h+2) a)
    (midArm m (partner h) p) (midArm m (partner h+2) q) r
  have hg : Complete g := layout_ok he
  have hg' : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (g i) := layout_core hc
  have hp := line_ok hg hg' h (tops_mem t (h+2) a) (mids_mem m (partner h) p)
    (mids_mem m (partner h+2) q)
  change line t c (encHs m) h.val (bundle (fun i => small (v i))) = true at hp
  rw [seed_eq,h0] at hp
  have hs1 : v 1 ≠ s := by rw [← h0]; exact hv.ne (by decide)
  have hs2 : v 2 ≠ s := by rw [← h0]; exact hv.ne (by decide)
  rcases hh (v 1) (v 2) (hn 1) (hn 2) hs1 hs2 (hv.ne (by decide)) with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at hp
    simp [eitherLine,hp]
  · rw [h1,h2] at hp
    simp [eitherLine,hp]

theorem down_ok (hl : Low (readT t) (readC c) m) :
    down t c (encHs m) = true := by
  exact both ⟨either_ok hl 0 1 2 3 (by decide) (by decide +kernel),
    both ⟨either_ok hl 1 2 0 3 (by decide) (by decide +kernel),
    both ⟨either_ok hl 2 3 0 1 (by decide) (by decide +kernel),
    both ⟨either_ok hl 3 0 1 2 (by decide) (by decide +kernel),
    both ⟨either_ok hl 0 2 1 3 (by decide) (by decide +kernel),
      either_ok hl 1 0 2 3 (by decide) (by decide +kernel)⟩⟩⟩⟩⟩

end Cl

theorem close_sound (f t c : Packed) (m : MMap) :
    Legal (decode f) → Paint (decode f) (readT t) (readC c) →
    Middle (decode f) (readT t) (readC c) m → Low (readT t) (readC c) m →
    close f t c = true → False := by
  intro _ _ hm hl hh
  simp [close,Cl.walk_ok hm (Cl.down_ok hl)] at hh

end KTen

