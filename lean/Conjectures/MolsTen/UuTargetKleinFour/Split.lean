import Conjectures.MolsTen.UuTargetKleinFour.Cuts

namespace KTen.Front

private def leftFar : Mark → Place := ![8,2,10,3]
private def rightFar : Mark → Place := ![9,6,11,7]

private theorem line_mid (h : Mark) (p : Place) :
    onLine h true p ↔ p = leftFar h ∨ p = rightFar h := by
  unfold onLine
  revert h p; decide

private theorem line_rowcol (h : Mark) :
    row (leftFar h) = row (rightFar h) ∨ column (leftFar h) = column (rightFar h) := by
  revert h; decide

private theorem far_pair_ne (f : FMap) (hf : Legal f) (a : Ax) (h : Mark) :
    f a (leftFar h) ≠ f a (rightFar h) := by
  intro he
  have bounds : ∀ j : Mark, leftFar j ≠ rightFar j := by decide
  have hne := bounds h
  obtain ⟨hr,hc⟩ := hf.2.1 a _ _ hne he
  exact (line_rowcol h).elim hr hc

private def available4 (u v : Un) (k : Fin 4) : Nat :=
  cell3 (get near (Nat.mul 12 (ix u.val v.val)) 4095) k.val

private theorem available4_cover (u v w : Un) (h : u ≠ v) (hu : w ≠ u) (hv : w ≠ v) :
    ∃ x : Fin 4, available4 u v x = w.val := by
  revert u v w h hu hv; decide

private theorem open_eq (f : Packed) (a : Ax) (h : Mark) (k : Fin 4) :
    cell3 (openSet (coord f a) h.val) k.val =
      available4 (decode f a (leftFar h)) (decode f a (rightFar h)) k := by
  fin_cases h <;> rfl

private theorem slot_covered (f : Packed) (hf : Legal (decode f)) (a : Ax) (h : Mark)
    (u : Un) (hu : Fresh (decode f) a h true u) :
    ∃ x : Fin 4, cell3 (openSet (coord f a) h.val) x.val = u.val := by
  have h := available4_cover (decode f a (leftFar h)) (decode f a (rightFar h)) u
    (far_pair_ne (decode f) hf a h)
    (hu _ ((line_mid h (leftFar h)).2 (Or.inl rfl)))
    (hu _ ((line_mid h (rightFar h)).2 (Or.inr rfl)))
  simpa only [open_eq] using h

private def choose2 : Fin 6 → Fin 2 → Fin 4 :=
  ![![0,1],![0,2],![1,2],![0,3],![1,3],![2,3]]

private def complement (s : Fin 6) : Fin 6 := ⟨5 - s.val, by omega⟩

private theorem split4 (u v x y : Fin 4) (h₁ : u ≠ v) (h₂ : x ≠ y)
    (h₃ : u ≠ x) (h₄ : u ≠ y) (h₅ : v ≠ x) (h₆ : v ≠ y) :
    ∃ s : Fin 6, ∃ b d : Fin 2,
      choose2 s b = u ∧ choose2 s (b+1) = v ∧
      choose2 (complement s) d = x ∧ choose2 (complement s) (d+1) = y := by
  revert u v x y h₁ h₂ h₃ h₄ h₅ h₆; decide

private def tilePos (a : Ax) (s t : Fin 6) : Nat :=
  if a = 2 then 6*t.val + s.val else 6*s.val + t.val

private def tileCoord (s t : Fin 6) (b d : Fin 2) : Nat :=
  4 * (choose2 s b).val + (choose2 (complement t) d).val

private def quadrant (b d : Fin 2) : Fin 4 := if b = 0 then if d = 0 then 0 else 1
  else if d = 0 then 3 else 2

private theorem quad_flip (b d : Fin 2) : (quadrant (b+1) (d+1)).val = ((quadrant b d).val + 2) % 4 := by
  revert b d; decide

private theorem tile_index_recover (x y : Fin 4) :
    (4*x.val+y.val)/4 = x.val ∧ Nat.mod (4*x.val+y.val) 4 = y.val := by
  have e : (4*x.val+y.val) % 4 = y.val := by have hy := y.isLt; omega
  exact ⟨by have hy := y.isLt; omega,e⟩

private theorem tile_exists (a : Ax) (s t : Fin 6) (b d : Fin 2) :
    ∃ w : Nat, (tiles (dir a))[tileCoord s t b d]? = some w ∧
      w.testBit (tilePos a s t + 36*(quadrant b d).val) = true := by
  revert a s t b d; decide

private theorem hit_of_pair (f : Packed) (m : MMap) (a : Ax) (h : Mark) (md : Fin 2)
    (s t : Fin 6) (b d : Fin 2)
    (h₁ : cell3 (openSet (coord f (a+1)) h.val) (choose2 s b).val = (m a h md).1.val)
    (h₂ : cell3 (openSet (coord f (a+2)) h.val) (choose2 (complement t) d).val = (m a h md).2.val) :
    MarkHit f m a h md (tilePos a s t + 36*(quadrant b d).val) := by
  obtain ⟨w,hw,hb⟩ := tile_exists a s t b d
  refine ⟨tileCoord s t b d,w,?_,hw,?_,hb⟩
  · unfold tileCoord
    have hx := (choose2 s b).isLt
    have hy := (choose2 (complement t) d).isLt
    omega
  · unfold box subEdge tileCoord index
    rw [(tile_index_recover _ _).1,(tile_index_recover _ _).2,h₁,h₂]

private theorem tile_meet (f : Packed) (m : MMap) (a : Ax) (h : Mark)
    (s t : Fin 6) (b d : Fin 2)
    (h₁ : ∀ v : Fin 2, cell3 (openSet (coord f (a+1)) h.val) (choose2 s (b+v)).val =
      (m a h v).1.val)
    (h₂ : ∀ v : Fin 2, cell3 (openSet (coord f (a+2)) h.val) (choose2 (complement t) (d+v)).val =
      (m a h v).2.val) : Meet f m a h (tilePos a s t) := by
  have e₁ : b + 0 = b := Fin.add_zero b
  have e₂ : d + 0 = d := Fin.add_zero d
  have A := hit_of_pair f m a h 0 s t b d (by simpa only [e₁] using h₁ 0)
    (by simpa only [e₂] using h₂ 0)
  have B := hit_of_pair f m a h 1 s t (b+1) (d+1) (h₁ 1) (h₂ 1)
  rw [quad_flip] at B
  let q := (quadrant b d).val
  have hq : q < 4 := (quadrant b d).isLt
  refine ⟨q % 2, Nat.mod_lt _ (by decide),?_⟩
  by_cases hp : q < 2
  · left
    have e₁ : q % 2 = q := Nat.mod_eq_of_lt hp
    have e₂ : (q+2) % 4 = q+2 := Nat.mod_eq_of_lt (by omega)
    rw [e₁, ← show (quadrant b d).val = q from rfl] at *
    exact ⟨A, by rw [e₂] at B; convert B using 1⟩
  · right
    have e₁ : q % 2 = q-2 := by omega
    have e₂ : (q+2) % 4 = q-2 := by omega
    exact ⟨by rw [e₁]; exact e₂ ▸ B, by rw [e₁]; convert A using 1; omega⟩

private theorem split_at (f : Packed) (t : TMap) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle (decode f) t c m) (h : Mark) (a : Ax) :
    ∃ s : Fin 6, ∃ b d : Fin 2,
      (∀ v : Fin 2, cell3 (openSet (coord f (a+1)) h.val) (choose2 s (b+v)).val =
        (m a h v).1.val) ∧
      (∀ v : Fin 2, cell3 (openSet (coord f (a+1)) h.val) (choose2 (complement s) (d+v)).val =
        (m (a+2) h v).2.val) := by
  have cyc : a+2+2 = a+1 := by revert a; decide
  obtain ⟨p,hp⟩ := slot_covered f hf (a+1) h _ (hm.left a h 0)
  obtain ⟨q,hq⟩ := slot_covered f hf (a+1) h _ (hm.left a h 1)
  obtain ⟨r,hr⟩ := slot_covered f hf (a+1) h _ (by simpa only [cyc] using hm.right (a+2) h 0)
  obtain ⟨s,hs⟩ := slot_covered f hf (a+1) h _ (by simpa only [cyc] using hm.right (a+2) h 1)
  have valNe (x y : Fin 4) (u v : Un)
      (hx : cell3 (openSet (coord f (a+1)) h.val) x.val = u.val)
      (hy : cell3 (openSet (coord f (a+1)) h.val) y.val = v.val)
      (hne : u ≠ v) : x ≠ y := by
    rintro rfl
    exact hne (Fin.ext (hx.symm.trans hy))
  have cycle : ∀ j : Ax, j+2+1 = j := by decide
  have cyc' := cycle a
  have hap (i j : Fin 2) : (m a h i).1 ≠ (m (a+2) h j).2 := by
    simpa only [cyc'] using (hm.apart (a+2) h j i).symm
  obtain ⟨j,b,d,j₀,j₁,j₂,j₃⟩ := split4 p q r s (valNe p q _ _ hp hq (hm.leftNe a h))
    (valNe r s _ _ hr hs (hm.rightNe (a+2) h))
    (valNe p r _ _ hp hr (hap 0 0)) (valNe p s _ _ hp hs (hap 0 1))
    (valNe q r _ _ hq hr (hap 1 0)) (valNe q s _ _ hq hs (hap 1 1))
  refine ⟨j,b,d,?_,?_⟩
  · intro v
    have vcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases vcases v with rfl | rfl
    · simpa only [← j₀, Fin.add_zero] using hp
    · rw [j₁]; exact hq
  · intro v
    have vcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases vcases v with rfl | rfl
    · simpa only [← j₂, Fin.add_zero] using hr
    · rw [j₃]; exact hs

theorem split_sound (f : Packed) (t : TMap) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle (decode f) t c m) (h : Mark) :
    ∃ x y z : Nat, x<6 ∧ y<6 ∧ z<6 ∧
      Meet f m 0 h (6*x+y) ∧ Meet f m 1 h (6*y+z) ∧ Meet f m 2 h (6*x+z) := by
  obtain ⟨x,bx,dx,Lx,Rx⟩ := split_at f t c m hf hm h 0
  obtain ⟨y,byy,dy,Ly,Ry⟩ := split_at f t c m hf hm h 1
  obtain ⟨z,bz,dz,Lz,Rz⟩ := split_at f t c m hf hm h 2
  exact ⟨x.val,y.val,z.val,x.isLt,y.isLt,z.isLt,
    tile_meet f m 0 h x y bx dy Lx Ry,
    tile_meet f m 1 h y z byy dz Ly Rz,
    tile_meet f m 2 h z x bz dx Lz Rx⟩

end KTen.Front

