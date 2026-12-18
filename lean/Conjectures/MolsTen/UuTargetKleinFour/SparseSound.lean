import Conjectures.MolsTen.UuTargetKleinFour.Close
import Conjectures.MolsTen.UuTargetKleinFour.Split
import Conjectures.MolsTen.UuTargetKleinFour.Sparse



namespace KTen.RunnerS
open KTen.Cl
open KTen.Front

set_option maxRecDepth 4000 in
set_option maxHeartbeats 50000000 in
theorem tile_inv :
    ∀ (a : Ax) (j : Fin 16) (v : Fin 36) (q : Fin 4),
      ((tiles (dir a)).getD j.val 0).testBit (v.val+36*q.val) = true →
        quadCell (dir a) v.val q.val = j.val := by
  decide +kernel

theorem box_hit {f : Packed} {m : MMap} {a : Ax} {h : Mark} {d : Fin 2}
    {v : Fin 36} {q : Mark} (hh : MarkHit f m a h d (v.val+36*q.val)) :
    box (coord f (a+1)) (coord f (a+2)) h.val (quadCell (dir a) v.val q.val) =
      code (m a h d) := by
  obtain ⟨i,w,hi,hj,he,hw⟩ := hh
  have heq := tile_inv a ⟨i,hi⟩ v q (by simpa [List.getD_eq_getElem?_getD,hj] using hw)
  rw [show quadCell (dir a) v.val q.val = i from heq]
  exact he

theorem not_top {f t c : Packed} {m : MMap} (hm : Middle (decode f) (readT t) (readC c) m)
    (a : Ax) (h : Mark) (d : Fin 2) :
    (tmask (coord t a)).testBit (3*code (m a h d)) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨j,hj⟩ := (tmask_hit _ _ _).mp he
  exact hm.disj a h d j hj.symm

theorem chart_pick {f t c : Packed} {m : MMap}
    (hm : Middle (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (q : Mark) (h₀ : MarkHit f m a h 0 (v.val+36*q.val))
    (h₁ : MarkHit f m a h 1 (v.val+36*(q+2).val)) :
    encPair m a h ∈ chart f t c a h.val v.val := by
  apply List.mem_filterMap.mpr
  refine ⟨q.val,List.mem_range.mpr q.isLt,?_⟩
  have hx := box_hit h₀
  have hy := box_hit h₁
  have h0 : colorAt (coord c a) (code (m a h 0)) = h.val := hm.tint a h 0
  have h1 : colorAt (coord c a) (code (m a h 1)) = Nat.mod (h.val+3) 4 := hm.tint a h 1
  have hl := not_top hm a h 0
  have hr := not_top hm a h 1
  have pq : Nat.mod (q.val+2) 4 = (q+2).val := rfl
  simp only [pq,hx,hy,h0,h1,hl,hr,Bool.not_false,Bool.and_true,
    Nat.beq_refl,Bool.cond_true,encPair]

theorem chart_meet {f t c : Packed} {m : MMap}
    (hm : Middle (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (hv : Meet f m a h v.val) :
    encPair m a h ∈ chart f t c a h.val v.val := by
  obtain ⟨k,hk,hq⟩ := hv
  let q : Mark := ⟨k,by omega⟩
  have hh : (q+2).val = k+2 := by change (k+2) % 4 = k+2; omega
  rcases hq with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
  · apply chart_pick hm a h v q
    · exact h₀
    · rw [hh,show v.val+36*(k+2)=v.val+36*k+72 by omega]
      exact h₁
  · have hh' : (q+2+2).val = k := by change ((k+2) % 4+2) % 4 = k; omega
    apply chart_pick hm a h v (q+2)
    · rw [hh,show v.val+36*(k+2)=v.val+36*k+72 by omega]
      exact h₀
    · rwa [hh']

theorem fits_n {r n : Nat} (h : r < 2^n) : Fits r n := by
  intro i hi
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem scan_aux {r n i w : Nat} (hw : w ≤ 108) (hr : Fits r w)
    (hs : ∀ j, r.testBit j = true → w ≤ j+n) (hi : r.testBit i = true) :
    i ∈ scan n r := by
  induction n generalizing r with
  | zero => simp [hr i (by have := hs i hi; omega)] at hi
  | succ n ih =>
    have hn : r ≠ 0 := by intro e; simp [e] at hi
    have hb : Nat.beq r 0 = false := by
      change (r == 0) = false
      simp [hn]
    obtain ⟨k,hk,he,hkt,hl⟩ := first_spec r hn (fun j hj => hr j (by omega))
    have hlo : loc (one k) = k := loc_ok ⟨k,hk⟩
    simp only [scan,hb,Bool.cond_false,he,hlo,List.mem_cons]
    by_cases eq : i = k
    · exact Or.inl eq
    right
    have hkw : k < w := by by_contra! h; rw [hr k h] at hkt; contradiction
    apply ih
    · intro j hj
      simp [Nat.testBit_xor,one_bit,hr j hj,show k ≠ j by omega]
    · intro j hj
      by_cases hkj : k = j
      · subst j; simp [Nat.testBit_xor,one_bit,hkt] at hj
      · simp [Nat.testBit_xor,one_bit,hkj] at hj
        have := hl j hj
        have h0 := hs k hkt
        omega
    · simp [Nat.testBit_xor,one_bit,hi,Ne.symm eq]

theorem scan_keep {r w i : Nat} (hb : r < 2^w) (hw : w ≤ 108) (hi : r.testBit i = true) :
    i ∈ scan w r := scan_aux hw (fits_n hb) (fun _ _ => by omega) hi

theorem row_keep {u h p : Nat} (hp : p < 36) (he : u.testBit (36*h+p) = true) :
    (rowBits u h).testBit p = true := by
  change ((u >>> (36*h)) &&& (2^36-1)).testBit p = true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true hp,he]
  rfl

theorem sext_keep {u i j : Nat} (hj : j < 6) (he : u.testBit (6*i+j) = true) :
    (sext u i).testBit j = true := by
  change ((u >>> (6*i)) &&& (2^6-1)).testBit j = true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true hj,he]
  rfl

def Supports (f : Packed) (m : MMap) (rel : Packed) : Prop :=
  ∀ a h w, w < 36 → Meet f m a h w → (coord rel a).testBit (36*h.val+w) = true

theorem menu_mem {f t c rel : Packed} {m : MMap} (hf : Legal (decode f))
    (hm : Middle (decode f) (readT t) (readC c) m) (hr : Supports f m rel) (h : Mark) :
    encTri m h ∈ menu f t c rel h.val := by
  obtain ⟨x,y,z,hx,hy,hz,H0,H1,H2⟩ := split_sound f (readT t) (readC c) m hf hm h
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
  refine ⟨6*x+y,g0',?_⟩
  have E0 : Nat.div (6*x+y) 6 = x := by change (6*x+y)/6=x; omega
  have E1 : Nat.mod (6*x+y) 6 = y := by change (6*x+y) % 6=y; omega
  simp only [E0,E1]
  refine List.mem_flatMap.mpr ⟨z,List.mem_filter.mpr ⟨g1',g2⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 0 h,chart_meet hm 0 h ⟨_,h0⟩ H0,?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 1 h,chart_meet hm 1 h ⟨_,h1⟩ H1,?_⟩
  exact List.mem_map.mpr ⟨encPair m 2 h,chart_meet hm 2 h ⟨_,h2⟩ H2,rfl⟩

theorem follows_ok {f t c : Packed} {m : MMap}
    (hm : Middle (decode f) (readT t) (readC c) m) (h k : Mark) :
    follows (encTri m h) (encTri m k) = true := by
  have hb (a : Ax) : code (m a h 0) ≠ code (m a k 1) := by
    intro e
    have ex : ((h,0) : Mark × Fin 2) = ((k,1) : Mark × Fin 2) :=
      hm.inject a (code_inj e)
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd ex)
  have he (a : Ax) : Nat.beq (code (m a h 0)) (code (m a k 1)) = false :=
    Bool.eq_false_iff.mpr fun hx => hb a (Nat.eq_of_beq_eq_true hx)
  simp [follows,encTri,encPair,he 0,he 1,he 2]

theorem walk_ok {f t c rel : Packed} {m : MMap} (hf : Legal (decode f))
    (hm : Middle (decode f) (readT t) (readC c) m) (hr : Supports f m rel) {g : Hs → Bool}
    (hg : g (encHs m) = true) : walk f t c rel g = true := by
  exact List.any_eq_true.mpr ⟨_,menu_mem hf hm hr 0,List.any_eq_true.mpr ⟨_,menu_mem hf hm hr 1,
    both ⟨follows_ok hm 0 1,List.any_eq_true.mpr ⟨_,menu_mem hf hm hr 2,
      both ⟨follows_ok hm 1 2,List.any_eq_true.mpr ⟨_,menu_mem hf hm hr 3,
        both ⟨follows_ok hm 2 3,both ⟨follows_ok hm 3 0,hg⟩⟩⟩⟩⟩⟩⟩⟩

end KTen.RunnerS

namespace KTen.RunnerS

theorem close_sound (f t c rel : Packed) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle (decode f) (readT t) (readC c) m)
    (hl : Low (readT t) (readC c) m) (hr : Supports f m rel)
    (hc : close f t c rel = true) : False := by
  simp [close,walk_ok hf hm hr (Cl.down_ok hl)] at hc

theorem tail (f t : Packed) (m : MMap) (c : ColMap) (p q s x y z : Nat)
    (hf : Legal (decode f))
    (hm : Middle (decode f) (readT t) c m) (hl : Low (readT t) c m)
    (hp : edgeAt p = c 0) (hq : edgeAt q = c 1) (hs : edgeAt s = c 2)
    (hx : ∀ h w, w < 36 → Front.Meet f m 0 h w → x.testBit (36*h.val+w) = true)
    (hy : ∀ h w, w < 36 → Front.Meet f m 1 h w → y.testBit (36*h.val+w) = true)
    (hz : ∀ h w, w < 36 → Front.Meet f m 2 h w → z.testBit (36*h.val+w) = true)
    (hc : close f t (p,q,s) (x,y,z) = true) : False := by
  have e : readC (p,q,s) = c := by
    funext a
    fin_cases a
    · exact hp
    · exact hq
    · exact hs
  have hR : Supports f m (x,y,z) := by
    intro a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  exact close_sound f t (p,q,s) (x,y,z) m hf (by rwa [e]) (by rwa [e]) hR hc

end KTen.RunnerS
