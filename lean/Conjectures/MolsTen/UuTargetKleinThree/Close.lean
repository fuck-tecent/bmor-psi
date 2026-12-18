import Conjectures.MolsTen.UuTargetKleinThree.Split
import Conjectures.MolsTen.UuTargetKleinFour.Close
import Conjectures.MolsTen.UuTargetKleinFour.Sparse
import Conjectures.MolsTen.UuTargetKleinFour.SparseSound

namespace KThree.Cl3
open KTen KTen.Cl

def s0Val (h : Nat) : Nat :=
  if h == 0 then 0 else if h == 1 then 2 else if h == 2 then 1 else 3

def s1Val (h : Nat) : Nat :=
  if h == 0 then 3 else if h == 1 then 0 else if h == 2 then 2 else 1

theorem s0_eq (h : Mark) : s0Val h.val = (shade3 h 0).val := by
  fin_cases h <;> rfl

theorem s1_eq (h : Mark) : s1Val h.val = (shade3 h 1).val := by
  fin_cases h <;> rfl

def midsAt3 (w : Hs) (h : Nat) : List Nat :=
  let z := hAt w h
  let l0 := s0Val h
  let l1 := s1Val h
  [armBits 0 l0 z.1.1, armBits 1 l0 z.2.1.1, armBits 2 l0 z.2.2.1,
   armBits 0 l1 z.1.2, armBits 1 l1 z.2.1.2, armBits 2 l1 z.2.2.2]

def line3 (t c : Packed) (w : Hs) (h v : Nat) : Bool :=
  (topsAt t (Nat.mod (h+2) 4)).any fun a =>
    clear v a &&
    ((midsAt3 w (Nat.mod h 2)).any fun b =>
      let x := Nat.lor v a
      clear x b &&
      ((midsAt3 w (Nat.mod h 2 + 2)).any fun d =>
        let y := Nat.lor x b
        clear y d &&
        fill (core t c w) (Nat.lor y d) [0,1,2,3,4,5,6,7,8,9,10,11]))

def eitherLine3 (t c : Packed) (w : Hs) (h s u v : Nat) : Bool :=
  line3 t c w h (seed s u v) || line3 t c w h (seed s v u)

def down3 (t c : Packed) (w : Hs) : Bool :=
  eitherLine3 t c w 0 1 2 3 &&
  (eitherLine3 t c w 1 2 0 3 &&
  (eitherLine3 t c w 2 3 0 1 &&
  (eitherLine3 t c w 3 0 1 2 &&
  (eitherLine3 t c w 0 2 1 3 &&
  eitherLine3 t c w 1 0 2 3))))

theorem mids3_mem (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    bundle (midArm3 m h p) ∈ midsAt3 (encHs m) h.val := by
  obtain ⟨a, d⟩ := p
  unfold midArm3
  rw [← arm_bundle]
  have he : hAt (encHs m) h.val = encTri m h := by fin_cases h <;> rfl
  simp only [midsAt3, he, s0_eq, s1_eq, encTri, encPair, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases a <;> fin_cases d
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem line3_ok {t c : Packed} {m : MMap} {v : Lab → Triple} (hv : Complete v)
    (hc : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (v i))
    (h : Mark)
    (ha : bundle (v 1) ∈ topsAt t (h+2).val)
    (hb : bundle (v 2) ∈ midsAt3 (encHs m) (partner h).val)
    (hd : bundle (v 3) ∈ midsAt3 (encHs m) (partner h+2).val) :
    line3 t c (encHs m) h.val (bundle (v 0)) = true := by
  have ep : (partner h).val = Nat.mod h.val 2 := by fin_cases h <;> rfl
  have eq : (partner h+2).val = Nat.mod h.val 2 + 2 := by fin_cases h <;> rfl
  rw [ep] at hb
  rw [eq] at hd
  apply List.any_eq_true.mpr
  refine ⟨_, ha, both ⟨clear_of _ _ (separated hv (i:=0) (j:=1) (by decide)), ?_⟩⟩
  refine List.any_eq_true.mpr ⟨_, hb, both ⟨?_, ?_⟩⟩
  · apply clear_of
    intro k hk hj
    rcases (lor_bit _ _ _).mp hk with hk|hk <;> exact separated hv (by decide) k hk hj
  refine List.any_eq_true.mpr ⟨_, hd, both ⟨?_, ?_⟩⟩
  · apply clear_of
    intro k hk hj
    simp only [lor_bit] at hk
    rcases hk with (hk|hk)|hk <;> exact separated hv (by decide) k hk hj
  exact fill_ok hv (ready_block hv hc) _ (by decide +kernel)

theorem either3_ok {t c : Packed} {m : MMap} (hl : Low3 (readT t) (readC c) m)
    (h s u w : Mark) (hne : s ≠ h)
    (hh : ∀ j k : Mark, j ≠ h → k ≠ h → j ≠ s → k ≠ s → j ≠ k →
      (j = u ∧ k = w) ∨ (j = w ∧ k = u)) :
    eitherLine3 t c (encHs m) h.val s.val u.val w.val = true := by
  obtain ⟨v, a, p, q, r, h0, hv, hn, hc, he⟩ := hl h s hne
  let g := layout (fun i => small (v i)) (topArm (readT t) (h+2) a)
    (midArm3 m (partner h) p) (midArm3 m (partner h+2) q) r
  have hg : Complete g := layout_ok he
  have hg' : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (g i) := layout_core hc
  have hp := line3_ok hg hg' h (tops_mem t (h+2) a) (mids3_mem m (partner h) p)
    (mids3_mem m (partner h+2) q)
  change line3 t c (encHs m) h.val (bundle (fun i => small (v i))) = true at hp
  rw [seed_eq, h0] at hp
  have hs1 : v 1 ≠ s := by rw [← h0]; exact hv.ne (by decide)
  have hs2 : v 2 ≠ s := by rw [← h0]; exact hv.ne (by decide)
  rcases hh (v 1) (v 2) (hn 1) (hn 2) hs1 hs2 (hv.ne (by decide)) with ⟨h1, h2⟩|⟨h1, h2⟩
  · rw [h1, h2] at hp; simp [eitherLine3, hp]
  · rw [h1, h2] at hp; simp [eitherLine3, hp]

theorem down3_ok {t c : Packed} {m : MMap} (hl : Low3 (readT t) (readC c) m) :
    down3 t c (encHs m) = true := by
  exact both ⟨either3_ok hl 0 1 2 3 (by decide) (by decide +kernel),
    both ⟨either3_ok hl 1 2 0 3 (by decide) (by decide +kernel),
    both ⟨either3_ok hl 2 3 0 1 (by decide) (by decide +kernel),
    both ⟨either3_ok hl 3 0 1 2 (by decide) (by decide +kernel),
    both ⟨either3_ok hl 0 2 1 3 (by decide) (by decide +kernel),
      either3_ok hl 1 0 2 3 (by decide) (by decide +kernel)⟩⟩⟩⟩⟩

end KThree.Cl3

namespace KThree.RunnerS3
open KTen KTen.Cl KTen.Front KTen.RunnerS KThree.Cl3

def chart3 (f t c : Packed) (a : Ax) (h v : Nat) : List Pair :=
  let B := coord f (a+1)
  let D := coord f (a+2)
  let U := tmask (coord t a)
  let C := coord c a
  (List.range 4).filterMap fun q =>
    let qr := quadCell (dir a) v q
    let qs := quadCell (dir a) v (Nat.mod (q+2) 4)
    let x := box B D h qr
    let y := box B D h qs
    bif Nat.beq (colorAt C x) (s0Val h) && Nat.beq (colorAt C y) (s1Val h) &&
        !U.testBit (3*x) && !U.testBit (3*y) then some (x,y) else none

def menu3 (f t c rel : Packed) (h : Nat) : List Tri :=
  let X := rowBits rel.1 h
  let Y := rowBits rel.2.1 h
  let Z := rowBits rel.2.2 h
  (scan 36 X).flatMap fun p =>
    let i := Nat.div p 6
    let j := Nat.mod p 6
    ((scan 6 (sext Y j)).filter fun k => Z.testBit (6*i+k)).flatMap (fun k =>
      let q := 6*j+k
      let r := 6*i+k
      (chart3 f t c 0 h p).flatMap fun a =>
        (chart3 f t c 1 h q).flatMap fun b =>
          (chart3 f t c 2 h r).map fun d => (a,b,d))

def walk3 (f t c rel : Packed) (g : Hs → Bool) : Bool :=
  let W := menu3 f t c rel
  (W 0).any fun a =>
    (W 1).any fun b =>
      follows a b &&
      ((W 2).any fun d =>
        follows b d &&
        ((W 3).any fun e =>
          follows d e && (follows e a && g (a,b,d,e))))

def close3 (f t c rel : Packed) : Bool :=
  !(walk3 f t c rel (down3 t c))

theorem not_top3 {f t c : Packed} {m : MMap} (hm : Middle3 (decode f) (readT t) (readC c) m)
    (a : Ax) (h : Mark) (d : Fin 2) :
    (tmask (coord t a)).testBit (3*code (m a h d)) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨j, hj⟩ := (tmask_hit _ _ _).mp he
  exact hm.disj a h d j hj.symm

theorem chart3_pick {f t c : Packed} {m : MMap}
    (hm : Middle3 (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (q : Mark) (h₀ : MarkHit f m a h 0 (v.val+36*q.val))
    (h₁ : MarkHit f m a h 1 (v.val+36*(q+2).val)) :
    encPair m a h ∈ chart3 f t c a h.val v.val := by
  apply List.mem_filterMap.mpr
  refine ⟨q.val, List.mem_range.mpr q.isLt, ?_⟩
  have hx := box_hit h₀
  have hy := box_hit h₁
  have h0 : colorAt (coord c a) (code (m a h 0)) = s0Val h.val := by
    rw [s0_eq]; exact hm.tint a h 0
  have h1 : colorAt (coord c a) (code (m a h 1)) = s1Val h.val := by
    rw [s1_eq]; exact hm.tint a h 1
  have hl := not_top3 hm a h 0
  have hr := not_top3 hm a h 1
  have pq : Nat.mod (q.val+2) 4 = (q+2).val := rfl
  simp only [pq, hx, hy, h0, h1, hl, hr, Bool.not_false, Bool.and_true,
    Nat.beq_refl, Bool.cond_true, encPair]

theorem chart3_meet {f t c : Packed} {m : MMap}
    (hm : Middle3 (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (hv : Meet f m a h v.val) :
    encPair m a h ∈ chart3 f t c a h.val v.val := by
  obtain ⟨k, hk, hq⟩ := hv
  let q : Mark := ⟨k, by omega⟩
  have hh : (q+2).val = k+2 := by change (k+2) % 4 = k+2; omega
  rcases hq with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · apply chart3_pick hm a h v q
    · exact h₀
    · rw [hh, show v.val+36*(k+2)=v.val+36*k+72 by omega]; exact h₁
  · have hh' : (q+2+2).val = k := by change ((k+2) % 4+2) % 4 = k; omega
    apply chart3_pick hm a h v (q+2)
    · rw [hh, show v.val+36*(k+2)=v.val+36*k+72 by omega]; exact h₀
    · rwa [hh']

theorem menu3_mem {f t c rel : Packed} {m : MMap} (hf : Legal (decode f))
    (hm : Middle3 (decode f) (readT t) (readC c) m) (hr : Supports f m rel) (h : Mark) :
    encTri m h ∈ menu3 f t c rel h.val := by
  obtain ⟨x, y, z, hx, hy, hz, H0, H1, H2⟩ := split3_sound f (readT t) (readC c) m hf hm h
  have h0 : 6*x+y < 36 := by omega
  have h1 : 6*y+z < 36 := by omega
  have h2 : 6*x+z < 36 := by omega
  have g0 := row_keep h0 (hr 0 h _ h0 H0)
  have g1 := row_keep h1 (hr 1 h _ h1 H1)
  have g2 := row_keep h2 (hr 2 h _ h2 H2)
  have g0' := scan_keep (w:=36) (Nat.lt_succ_of_le Nat.and_le_right : rowBits rel.1 h.val < 2^36)
    (by decide) g0
  have g1' := scan_keep (w:=6)
    (Nat.lt_succ_of_le Nat.and_le_right : sext (rowBits rel.2.1 h.val) y < 2^6)
    (by decide) (sext_keep hz g1)
  apply List.mem_flatMap.mpr
  refine ⟨6*x+y, g0', ?_⟩
  have E0 : Nat.div (6*x+y) 6 = x := by change (6*x+y)/6=x; omega
  have E1 : Nat.mod (6*x+y) 6 = y := by change (6*x+y) % 6=y; omega
  simp only [E0, E1]
  refine List.mem_flatMap.mpr ⟨z, List.mem_filter.mpr ⟨g1', g2⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 0 h, chart3_meet hm 0 h ⟨_, h0⟩ H0, ?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 1 h, chart3_meet hm 1 h ⟨_, h1⟩ H1, ?_⟩
  exact List.mem_map.mpr ⟨encPair m 2 h, chart3_meet hm 2 h ⟨_, h2⟩ H2, rfl⟩

theorem follows3_ok {f t c : Packed} {m : MMap}
    (hm : Middle3 (decode f) (readT t) (readC c) m) (h k : Mark) :
    follows (encTri m h) (encTri m k) = true := by
  have hb (a : Ax) : code (m a h 0) ≠ code (m a k 1) := by
    intro e
    have ex : ((h, 0) : Mark × Fin 2) = ((k, 1) : Mark × Fin 2) :=
      hm.inject a (code_inj e)
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd ex)
  have he (a : Ax) : Nat.beq (code (m a h 0)) (code (m a k 1)) = false :=
    Bool.eq_false_iff.mpr fun hx => hb a (Nat.eq_of_beq_eq_true hx)
  simp [follows, encTri, encPair, he 0, he 1, he 2]

theorem walk3_ok {f t c rel : Packed} {m : MMap} (hf : Legal (decode f))
    (hm : Middle3 (decode f) (readT t) (readC c) m) (hr : Supports f m rel) {g : Hs → Bool}
    (hg : g (encHs m) = true) : walk3 f t c rel g = true := by
  exact List.any_eq_true.mpr ⟨_, menu3_mem hf hm hr 0, List.any_eq_true.mpr ⟨_, menu3_mem hf hm hr 1,
    both ⟨follows3_ok hm 0 1, List.any_eq_true.mpr ⟨_, menu3_mem hf hm hr 2,
      both ⟨follows3_ok hm 1 2, List.any_eq_true.mpr ⟨_, menu3_mem hf hm hr 3,
        both ⟨follows3_ok hm 2 3, both ⟨follows3_ok hm 3 0, hg⟩⟩⟩⟩⟩⟩⟩⟩

theorem close3_sound (f t c rel : Packed) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle3 (decode f) (readT t) (readC c) m)
    (hl : Low3 (readT t) (readC c) m) (hr : Supports f m rel)
    (hc : close3 f t c rel = true) : False := by
  simp [close3, walk3_ok hf hm hr (down3_ok hl)] at hc

theorem tail3 (f t : Packed) (m : MMap) (c : ColMap) (p q s x y z : Nat)
    (hf : Legal (decode f))
    (hm : Middle3 (decode f) (readT t) c m) (hl : Low3 (readT t) c m)
    (hp : edgeAt p = c 0) (hq : edgeAt q = c 1) (hs : edgeAt s = c 2)
    (hx : ∀ h w, w < 36 → Meet f m 0 h w → x.testBit (36*h.val+w) = true)
    (hy : ∀ h w, w < 36 → Meet f m 1 h w → y.testBit (36*h.val+w) = true)
    (hz : ∀ h w, w < 36 → Meet f m 2 h w → z.testBit (36*h.val+w) = true)
    (hc : close3 f t (p,q,s) (x,y,z) = true) : False := by
  have e : readC (p,q,s) = c := by
    funext a; fin_cases a
    · exact hp
    · exact hq
    · exact hs
  have hR : Supports f m (x,y,z) := by
    intro a; fin_cases a
    · exact hx
    · exact hy
    · exact hz
  exact close3_sound f t (p,q,s) (x,y,z) m hf (by rwa [e]) (by rwa [e]) hR hc

end KThree.RunnerS3
