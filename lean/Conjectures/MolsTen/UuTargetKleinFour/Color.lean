import Conjectures.MolsTen.UuTargetKleinFour.WheelModel
import Mathlib.Data.Finset.Sort

namespace KTen
namespace Front
namespace Color

structure Colored (k : Nat) (d : Un → Un → Nat) : Prop where
  bound : ∀ x y, d x y ≤ 4
  miss : ∀ x y, d x y = 4 ↔ VoidEdge k x y
  row : ∀ x y z, d x y < 4 → d x y = d x z → y = z
  col : ∀ x y z, d x z < 4 → d x z = d y z → x = y

theorem lift_onto {x y : Nat} {g : Packed} (hi : IsoOk x y g)
    (c : Edge → Nat) (hb : ∀ e, c e ≤ 4)
    (hm : ∀ e, c e = 4 ↔ ∃ p : Place, e = (unpack x p, unpack y p))
    (hp : ∀ e v, c e < 4 → c e = c v → e.1 = v.1 ∨ e.2 = v.2 → e = v) :
    ∃ d, Colored g.1 d ∧ ∀ e : Edge, d (remap g.2.1 e.1) (remap g.2.2 e.2) = c e := by
  let u := Equiv.ofBijective _ hi.rows
  let v := Equiv.ofBijective _ hi.cols
  let d : Un → Un → Nat := fun r s => c (u.symm r,v.symm s)
  refine ⟨d, ⟨fun r s => hb _,?_,?_,?_⟩,?_⟩
  · intro r s
    obtain ⟨a,rfl⟩ := u.surjective r
    obtain ⟨b,rfl⟩ := v.surjective s
    change c (u.symm (u a),v.symm (v b)) = 4 ↔ VoidEdge g.1 (remap g.2.1 a) (remap g.2.2 b)
    rw [u.symm_apply_apply,v.symm_apply_apply,hm,hi.image]
    simp only [Prod.mk.injEq]
  · intro r s t h he
    have eq := hp (u.symm r,v.symm s) (u.symm r,v.symm t) h he (Or.inl rfl)
    exact v.symm.injective (congrArg Prod.snd eq)
  · intro r s t h he
    have eq := hp (u.symm r,v.symm t) (u.symm s,v.symm t) h he (Or.inr rfl)
    exact u.symm.injective (congrArg Prod.fst eq)
  · intro e
    change c (u.symm (u e.1),v.symm (v e.2)) = c e
    rw [u.symm_apply_apply,v.symm_apply_apply]

theorem row_onto {k : Nat} {d : Un → Un → Nat} (hd : Colored k d) (x : Un) (m : Mark) :
    ∃ y : Un, d x y = m.val := by
  let f : Un → Un := fun y =>
    if y = x then 5 else ⟨d x y, by have := hd.bound x y; omega⟩
  have hin : Function.Injective f := by
    intro y z he
    have hz := hd.bound x z
    have hy := hd.bound x y
    have eq := congrArg Fin.val he
    by_cases h1 : y = x
    · by_cases h2 : z = x
      · exact h1.trans h2.symm
      · simp [f,h1,h2] at eq
        omega
    · by_cases h2 : z = x
      · simp [f,h1,h2] at eq
        omega
      · simp [f,h1,h2] at eq
        by_cases hl : d x y < 4
        · exact hd.row x y z hl eq
        have hf : d x y = 4 := by omega
        have hg : d x z = 4 := eq.symm.trans hf
        have hfy := ((hd.miss x y).mp hf).resolve_left h1
        have hfz := ((hd.miss x z).mp hg).resolve_left h2
        exact hfy.trans hfz.symm
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hin) ⟨m.val,by omega⟩
  have he := congrArg Fin.val hy
  by_cases h : y = x
  · simp [f,h] at he
    omega
  · exact ⟨y,by simpa [f,h] using he⟩

theorem factor {k : Nat} {d : Un → Un → Nat} (hd : Colored k d) (m : Mark) :
    ∃ p : Un → Un, Function.Injective p ∧
      (∀ x, ¬VoidEdge k x (p x)) ∧ ∀ x y, p x = y ↔ d x y = m.val := by
  choose p hp using fun x => row_onto hd x m
  refine ⟨p,?_,?_,?_⟩
  · intro x y e
    have h : d x (p x) < 4 := by rw [hp];omega
    exact hd.col x y (p x) h (by rw [hp,e,hp])
  · intro x h
    have hh := (hd.miss x (p x)).mpr h
    rw [hp] at hh
    omega
  · intro x y
    constructor
    · rintro rfl; exact hp x
    · intro h
      exact hd.row x _ _ (by rw [hp];omega) ((hp x).trans h.symm)

def markBit (x y : Un) : Nat := Nat.shiftLeft 1 (ix x.val y.val)

def pattern (a b c d e f : Un) : Nat :=
  Nat.lor (markBit 0 a) (Nat.lor (markBit 1 b) (Nat.lor (markBit 2 c)
    (Nat.lor (markBit 3 d) (Nat.lor (markBit 4 e) (markBit 5 f)))))

def code (p : Un → Un) : Nat := pattern (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

def allowed (k : Nat) (x : Un) (used : List Un) : List Un :=
  (List.finRange 6).filter fun y =>
    y != x && y != remap (predMap k) x && !(used.contains y)

def permList (k : Nat) : List Nat :=
  (allowed k 0 []).flatMap fun a =>
  (allowed k 1 [a]).flatMap fun b =>
  (allowed k 2 [a,b]).flatMap fun c =>
  (allowed k 3 [a,b,c]).flatMap fun d =>
  (allowed k 4 [a,b,c,d]).flatMap fun e =>
  (allowed k 5 [a,b,c,d,e]).map fun f => pattern a b c d e f

def reference (k : Nat) := ((List.range 82).map (pm k)).filter (· != 0)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem exact_list : ∀ k : Mark, permList k.val = reference k.val := by decide +kernel

theorem allowed_mem (k : Nat) (x : Un) (l : List Un) (p : Un → Un)
    (hp : Function.Injective p) (hf : ∀ i, ¬VoidEdge k i (p i)) (hx : x ∉ l) :
    p x ∈ allowed k x (l.map p) := by
  have ha : p x ≠ x := fun h => hf x (Or.inl h)
  have hb : p x ≠ remap (predMap k) x := fun h => hf x (Or.inr h)
  have hc : p x ∉ l.map p := by
    intro he
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
    exact hx ((hp eq) ▸ hy)
  simpa [allowed,ha,hb] using hc

theorem perm_complete (k : Nat) (hk : k < 4) (p : Un → Un)
    (hp : Function.Injective p) (hf : ∀ i, ¬VoidEdge k i (p i)) :
    ∃ i, i < 82 ∧ pm k i = code p := by
  have hm : code p ∈ permList k := by
    have h := fun x l => allowed_mem k x l p hp hf
    refine List.mem_flatMap.mpr ⟨p 0, h 0 [] (by decide),?_⟩
    refine List.mem_flatMap.mpr ⟨p 1, h 1 [0] (by decide),?_⟩
    refine List.mem_flatMap.mpr ⟨p 2, h 2 [0,1] (by decide),?_⟩
    refine List.mem_flatMap.mpr ⟨p 3, h 3 [0,1,2] (by decide),?_⟩
    refine List.mem_flatMap.mpr ⟨p 4, h 4 [0,1,2,3] (by decide),?_⟩
    exact List.mem_map.mpr ⟨p 5,h 5 [0,1,2,3,4] (by decide),rfl⟩
  have hz : permList k = reference k := exact_list ⟨k,hk⟩
  rw [hz] at hm
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
  exact ⟨i,List.mem_range.mp hi,he⟩

theorem code_bit (p : Un → Un) (q : Nat) :
    (code p).testBit q = true ↔ ∃ x, ix x.val (p x).val = q := by
  simp only [code,pattern,markBit,Nat.lor_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨x,h⟩
    fin_cases x <;> simp_all

theorem ix_inj {x y s t : Un} (h : ix x.val y.val = ix s.val t.val) : x = s ∧ y = t := by
  change 6*x.val+y.val = 6*s.val+t.val at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem at_cell (p : Un → Un) (x y : Un) :
    (code p).testBit (ix x.val y.val) = true ↔ p x = y := by
  rw [code_bit]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨rfl,h⟩ := ix_inj hz
    exact h
  · rintro rfl
    exact ⟨x,rfl⟩

theorem code_ne (p : Un → Un) : code p ≠ 0 := by
  have h := (at_cell p 0 (p 0)).mpr rfl
  intro he
  simp [he] at h

theorem code_sep (p q : Un → Un) (h : ∀ x, p x ≠ q x) :
    code p &&& code q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨x,hx⟩ := (code_bit p j).mp hp
  obtain ⟨y,hy⟩ := (code_bit q j).mp hq
  obtain ⟨rfl,he⟩ := ix_inj (hx.trans hy.symm)
  exact h x he

theorem palette {k : Nat} {d : Edge → Nat} (hk : k < 4) (hd : EdgePaint k d) :
    ∃ r : Mark → Nat, Covers k d r ∧ (∀ m, pm k (r m) ≠ 0) ∧
      ∀ m n, m ≠ n → pm k (r m) &&& pm k (r n) = 0 := by
  let b := fun x y : Un => d (x,y)
  have hb : Colored k b := by
    refine ⟨fun x y => hd.1 (x,y),fun x y => hd.2.1 (x,y),?_,?_⟩
    · intro x y z hh he
      exact congrArg Prod.snd (hd.2.2 (x,y) (x,z) hh he (.inl rfl))
    · intro x y z hh he
      exact congrArg Prod.fst (hd.2.2 (x,z) (y,z) hh he (.inr rfl))
  choose p pinj pvoid pe using fun m => factor hb m
  choose r rlt rp using fun m => perm_complete k hk (p m) (pinj m) (pvoid m)
  have re (m : Mark) (x y : Un) :
      d (x,y) = m.val ↔ (pm k (r m)).testBit (ix x.val y.val) = true := by
    rw [rp,at_cell]
    exact (pe m x y).symm
  have hne (m : Mark) : pm k (r m) ≠ 0 := by rw [rp]; exact code_ne _
  have hs (m n : Mark) (h : m ≠ n) : pm k (r m) &&& pm k (r n) = 0 := by
    rw [rp,rp]
    apply code_sep
    intro x he
    exact h (Fin.ext (((pe m x _).mp he).symm.trans ((pe n x _).mp rfl)))
  refine ⟨r,⟨?_,rlt,re⟩,hne,hs⟩
  intro m n he
  by_contra h
  have h0 := hs m n h
  rw [he,Nat.and_self] at h0
  exact hne n h0

end Color

theorem color_sound (k : Nat) (d : Edge → Nat) (hk : k < 4) (hd : EdgePaint k d) :
    ∃ (i j l n : Nat) (r : Mark → Nat),
      Quad k i j l n ∧ Covers k d r ∧ ∀ m, r m ∈ quart i j l n := by
  obtain ⟨r,hc,hn,hs⟩ := Color.palette hk hd
  let S := Finset.univ.image r
  have ht : S.card = 4 := by
    rw [show S = Finset.univ.image r by rfl, Finset.card_image_of_injective _ hc.1]
    simp [Mark]
  let e := S.orderEmbOfFin ht
  have hmem (m : Mark) : e m ∈ S := S.orderEmbOfFin_mem ht m
  have pick (m : Mark) : ∃ a, r a = e m := by
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp (hmem m)
    exact ⟨a,he⟩
  have he0 (m : Mark) : pm k (e m) ≠ 0 := by
    obtain ⟨a,ha⟩ := pick m
    rw [← ha]
    exact hn a
  have he1 (m n : Mark) (h : m ≠ n) : pm k (e m) &&& pm k (e n) = 0 := by
    obtain ⟨a,ha⟩ := pick m
    obtain ⟨b,hb⟩ := pick n
    rw [← ha, ← hb]
    exact hs a b (fun hh => h (e.injective (ha.symm.trans ((congrArg r hh).trans hb))))
  have hm : e 3 < 82 := by
    obtain ⟨a,ha⟩ := pick 3
    rw [← ha]
    exact hc.2.1 a
  refine ⟨e 0,e 1,e 2,e 3,r,?_, hc,?_⟩
  · exact ⟨e.strictMono (by decide),e.strictMono (by decide),e.strictMono (by decide),hm,
      he0 0,he0 1,he0 2,he0 3,he1 0 1 (by decide),he1 0 2 (by decide),
      he1 0 3 (by decide),he1 1 2 (by decide),he1 1 3 (by decide),he1 2 3 (by decide)⟩
  · intro m
    have hr : r m ∈ Finset.univ.image e := by
      rw [show Finset.univ.image e = S from S.image_orderEmbOfFin_univ ht]
      exact Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hr
    rw [← he]
    fin_cases x <;> simp [quart]

end Front
end KTen

