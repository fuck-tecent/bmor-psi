import Conjectures.BenGreen.OrchardDensity.Proof04A

noncomputable section
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 600000 in
theorem curve_cubes (k d C : ℕ) : ∃ R N : ℕ, 0 < R ∧
    ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve}, N ≤ A.card →
      Energy.Planar A k L → S ⊆ L.T → A.card^2 ≤ C*S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) →
      A.card^5 ≤ R * L.cubes.card := by
  obtain ⟨R,N,rp,good⟩ := guided_cubes k d (C*2^d*2^d)
  refine ⟨R,N,rp,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  obtain ⟨f',e,T,ts,a,reg⟩ := regularize (fun t : Triple => t.1) d f df
    (S := S) (fun _ g => (vanish _ g).1)
  obtain ⟨h',j,U,ut,b,rr⟩ := regularize (fun t : Triple => t.2.2) d h dh
    (S := T) (fun _ g => (vanish _ (ts g)).2)
  refine good (S := U) (F := f') (H := h') big planar (ut.trans (ts.trans sub)) ?_ e j (fun _ g => ⟨reg _ (ut g),rr _ g⟩)
  rw [mul_assoc,mul_assoc]
  exact mass.trans (Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_left _ b)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma capture_of_failure {A : Finset P} {K : ℕ} (kp : 0 < K)
    (h : ¬ avoids A A.card K 3) :
    ∃ T ⊆ A, (K:ℝ)⁻¹ * A.card ≤ T.card ∧ Green69.OnCubic T := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast kp
  unfold avoids at h
  push Not at h
  obtain ⟨F,nf,fd,e⟩ := h
  exact ⟨A.filter fun p => value F p = 0,filter_subset ..,
    (inv_mul_le_iff₀ pos).mpr (by exact_mod_cast e.le),F,nf,fd,fun _ m => (mem_filter.mp m).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma no_guides (k d C : ℕ) (hk : 0 < k) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      S ⊆ L.T → A.card^2 ≤ C*S.card → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2) → False := by
  obtain ⟨R,M,rp,force⟩ := guided_cubes k d C
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) R rp
  refine ⟨K,max M N,kp,?_⟩
  intro A L S F H big planar av sub mass df dh reg
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact (few ((le_max_right ..).trans big) planar av fit).not_ge
    ((force ((le_max_left ..).trans big) planar sub mass df dh reg).trans (Nat.mul_le_mul_left _ l))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_curves (k d : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {A : Finset P} {L : Latin}
      {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → S ⊆ L.T → δ*(A.card:ℝ)^2 ≤ S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) →
      ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,_,cost⟩ := reciprocal_budget δ hd
  obtain ⟨R,M,rp,force⟩ := curve_cubes k d C
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max M N,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  apply capture_of_failure kp
  intro av
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact (few ((le_max_right ..).trans big) planar av fit).not_ge
    ((force ((le_max_left ..).trans big) planar sub (cost _ _ mass) f h df dh vanish).trans
      (Nat.mul_le_mul_left _ l))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
variable {F G : Curve} {S : Finset P} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma linear_bound (cap : Capped S k) (hk : 0 < k) (nf : F ≠ 0) (fd : F.totalDegree ≤ 1)
    (van : ∀ a ∈ S, value F a = 0) : S.card ≤ k := by
  by_cases h : 1 < S.card
  · obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp h
    obtain ⟨t,nt,rfl⟩ := unique_line ne nf fd (van x hx) (van z hz)
    refine cap S Subset.rfl x (z-x) fun a ha => det_line ne ?_
    rw [← edge_value]
    have e := van a ha
    unfold value at *
    rw [map_mul,eval_C] at e
    exact (mul_eq_zero.mp e).resolve_left nt
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma const_unit (nf : F ≠ 0) (fd : F.totalDegree = 0) : IsUnit F := by
  have e : F = C (F.coeff 0) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [e]
    next h =>
      by_contra ne
      have w := (totalDegree_eq_zero_iff _ F).mp fd m (mem_support_iff.mpr ne)
      exact h (by ext i; simp [w i])
  have nz : F.coeff 0 ≠ 0 := fun h => nf (e.trans (by rw [h,map_zero]))
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr nz).map (C : ℝ →+* Curve)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cap_subset (cap : Capped S k) {T : Finset P} (sub : T ⊆ S) : Capped T k :=
  fun U h => cap U (h.trans sub)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_conic (cap : Capped S k) (hk : 0 < k) (nf : F ≠ 0) (fd : F.totalDegree ≤ 2)
    (van : ∀ a ∈ S, value F a = 0) (many : 2*k < S.card) : Irreducible F := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    intro u
    exact (u.map (eval (atPt p))).ne_zero (van _ hp)
  intro L R e
  subst F
  have nl := left_ne_zero_of_mul nf
  have nr := right_ne_zero_of_mul nf
  by_cases a : L.totalDegree = 0
  · exact Or.inl (const_unit nl a)
  by_cases b : R.totalDegree = 0
  · exact Or.inr (const_unit nr b)
  rw [totalDegree_mul_of_isDomain nl nr] at fd
  have c : S.card ≤ k+k := by
    apply two_cases (fun p => value L p = 0)
    · exact fun T t h => linear_bound (cap_subset cap t) hk nl (by omega) h
    intro T t h
    apply linear_bound (cap_subset cap t) hk nr (by omega)
    intro p hp
    have v := van p (t hp)
    unfold value at v
    rw [map_mul] at v
    exact (mul_eq_zero.mp v).resolve_left (h p hp)
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma through_fixed (cap : Capped S k) (hk : 0 < k) (fd : F.totalDegree ≤ 2)
    (gd : G.totalDegree ≤ 6) (fv : ∀ y ∈ S, value F y = 0)
    (gv : ∀ y ∈ S, value G y = 0) (n : 2*k+12 < S.card)
    {x : P} (fx : value F x = 0) (gx : value G x ≠ 0) : F = 0 := by
  by_contra nf
  have irr := many_conic cap hk nf fd fv (by omega)
  have bad : ¬ F ∣ G := fun d => gx (value_of_dvd d fx)
  have h := (bezout irr bad fv gv).trans (Nat.mul_le_mul fd gd)
  omega
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι : Type} {x u v : ι → P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Enough {r : ℕ} (G : Curve) (a : P) (k : ℕ) (Y : Fin r → P) : Prop :=
  Capped (univ.image Y) k ∧ 2*k+12 < (univ.image Y).card ∧ value G a ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma no_motion {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) {k : ℕ} (hk : 0 < k) (gd : G.totalDegree ≤ 6)
    (zero : Enough G (x i) k Y) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    refine through_fixed zero.1 hk (quad_degree ..) gd ?_ ?_ zero.2.1
      (quad_zero_left ..) zero.2.2
    · intro q hq
      obtain ⟨h,_,rfl⟩ := mem_image.mp hq
      obtain ⟨reg,_,o⟩ := fr h
      exact vanishes o reg.2 (a h) (c h) i t
    intro q hq
    obtain ⟨h,_,rfl⟩ := mem_image.mp hq
    exact (fr h).1.1
  obtain ⟨_,_,o⟩ := fr 0
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv (gone j)
  obtain ⟨lu,lv⟩ := frozen (o.distinct.ne il) du dv (gone l)
  have h := silent o (a 0) i j l jl ju lu
  have g := silent o (c 0) i j l jl jv lv
  rw [du] at h
  rw [dv] at g
  change wedge (x i-Y 0) _ = _ at h g
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at h g
  exact o.apart ij (sub_eq_zero.mp (Prod.ext g h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_guide [Finite ι] (r k : ℕ) (hk : 0 < k) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ 6 → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → Enough G (x i) k Y → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ Enough (G n) (x i) k Y}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧
    Enough (G (cost s)) (x s i) k Y at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact no_motion i j l ij il jl (fr s) hk (deg _) (eq s) a c e f
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P} {y : I → P}
  {s : I → ι → ℝ} {K n r : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fresh (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (big : 2*K*r ≤ n) (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        p (x a) ∉ univ.image (Y (x a)) := by
  let keep := fun a => y a ∉ univ.image (Y (x a))
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ big
    apply Nat.mul_le_mul_left
    apply le_trans _ (show (univ.image (Y w)).card ≤ r by
      simpa using card_image_le (s := univ) (f := Y w))
    refine card_le_card_of_injOn y ?_
      ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
    intro a ha
    obtain ⟨h,e⟩ := mem_filter.mp ha
    rw [← (row_mem.mp h).2]
    exact not_not.mp e
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma img_push {Y : Fin r → P} {p : P} :
    univ.image (push p Y) = insert p (univ.image Y) := by
  ext a
  simp only [mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j,(push_tail p Y j).symm⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨j.succ,push_tail p Y j⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_distinct (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (big : 2*price K r*r ≤ n) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧
        univ.image (Y (x a)) ⊆ A ∧ (univ.image (Y (x a))).card = r := by
  induction r with
  | zero =>
    exact ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,by simp⟩⟩
  | succ r ih =>
    have big' : 2*price K r*r ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (price_up K r)) (Nat.le_succ r)).trans big
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih big'
    obtain ⟨c,p,U,ut,du,u⟩ := fresh (o.sub ts) i an hn dt big' Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,sub,size⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        simp only [push_head,← ex,← ez]
        rw [show p (x e) = y e by rw [ex,ey]]
        exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
      | succ j =>
        simp only [push_tail]
        exact fr j
    rw [img_push,card_insert_of_notMem de,size]
    exact ⟨insert_subset (ey ▸ o.my e (ts he)) sub,rfl⟩
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem specified_endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := off_guide (2*k+12) k hk i j l ij il jl
  let r := 2*k+12+1
  let R := price B r
  refine ⟨max d (6+D),max B (R*2^(6+D)),max (N+1) (2*R*r),bp.trans_le (le_max_left ..),?_⟩
  intro I n A S x z y s hn an cap o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  obtain ⟨b,Y,U,ut,du,frame⟩ := many_distinct (o.sub ts) i an (by omega) dt G reg r (le_of_max_le_right hn)
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have gn : G ≠ 0 := by
    obtain ⟨a,ha⟩ := dense_nonempty (by omega : 0 < n) dt
    intro e
    exact (reg a ha).2 (by simp [e,mark,value])
  have all (a : I) (ha : a ∈ U) : value (G*F) (x a i) = 0 := by
    obtain ⟨fr,sub,size⟩ := frame a ha
    by_cases hz : value G (x a i) = 0
    · exact value_of_dvd (dvd_mul_right ..) hz
    have many : 2*k+12 < (univ.image (Y (x a))).card := by
      rw [size]; exact Nat.lt_succ_self _
    exact value_of_dvd (dvd_mul_left ..)
      (van _ _ fr ⟨cap_subset cap sub,many,hz⟩)
  have small : (G*F).totalDegree ≤ 6+D := (totalDegree_mul ..).trans (Nat.add_le_add gd fd)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) (6+D) (mul_ne_zero gn nf) small all
  refine ⟨H,hd.trans (le_max_right ..),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^(6+D)*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^(6+D)*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I J : Type} {n m k K : ℕ} {A : Finset P} {B : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def full (G : Curve) (a : Triple) := AllOn G a.1 a.2.1 a.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Rare (B : Finset Triple) (n K : ℕ) :=
  ∀ G : Curve, G ≠ 0 → G.totalDegree ≤ 3 → K * (B.filter (full G)).card ≤ n^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Rare.mono {B' : Finset Triple} {K' : ℕ} (av : Rare B n K) (sub : B' ⊆ B) (le : K' ≤ K) :
    Rare B' n K' := fun G g d =>
  (Nat.mul_le_mul le (card_le_card (filter_subset_filter _ sub))).trans (av G g d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem JointCover.count {S : Finset J} {T : Set I}
    {p q r : I → P} (h : JointCover m T p q r)
    (cap : Capped A k) (an : A.card ≤ n) (av : Rare B n K)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (realized : ∀ a ∈ S, (p (f a), q (f a), r (f a)) ∈ B)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,C,bl,good,cover⟩ := h
  let pair := fun a => (p (f a),r (f a))
  let U := S.filter fun a => pair a ∈ gridPairs A F
  let V := S.filter fun a => pair a ∉ gridPairs A F
  have u : U.card ≤ m*n*k^2 :=
    (card_le_card_of_injOn pair (show Set.MapsTo pair (↑U) (↑(gridPairs A F))
      from fun a ha => (mem_filter.mp ha).2)
      (inj.mono (coe_subset.mpr (filter_subset ..)))).trans (grid_count cap an nf df)
  let g := fun a => (p (f a), q (f a), r (f a))
  have subV : V ⊆ S := filter_subset ..
  have maps : Set.MapsTo g (↑V) (↑(C.biUnion fun G => B.filter (full G))) := by
    intro a ha
    obtain ⟨as',notin⟩ := mem_filter.mp ha
    rcases cover _ (sub _ as') with h|⟨G,hg,e⟩
    · exact False.elim (notin (mem_filter.mpr ⟨mem_product.mpr (mem a as'),h⟩))
    exact mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨realized _ as',e⟩⟩
  have vi : Set.InjOn g (↑V) := by
    intro a ha b hb e
    exact inj (subV ha) (subV hb) (congrArg (fun t : Triple => (t.1,t.2.2)) e)
  have v : K * V.card ≤ m*n^2 := by
    refine (Nat.mul_le_mul_left _ ((card_le_card_of_injOn _ maps vi).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ => n^2)
      (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ bl
  rw [← show U.card + V.card = S.card from
    card_filter_add_card_filter_not (fun a => pair a ∈ gridPairs A F),mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ u) v
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_local {k : ℕ} (hk : 0 < k) :
  ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,N,bp,finish⟩ := specified_endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),max M N,by positivity,?_⟩
  intro A L S big planar g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_face {k : ℕ} (hk : 0 < k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,0,cp,?_⟩
    intro A L S _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,n,bp,step⟩ := ih C cp
    obtain ⟨D,B,N,Bp,more⟩ := first_local hk b bp
    refine ⟨max d D,B,max n N,Bp,?_⟩
    intro A L S hn g good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm sub tb
    let U := T.filter fun a => f a ∈ V
    have ut : U ⊆ T := filter_subset ..
    have vu : V ⊆ U.image f := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (vt ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,ha⟩)
    refine ⟨Function.update F i G,?_,U,ut.trans ts,
      vb.trans (Nat.mul_le_mul_left _ ((card_le_card vu).trans card_image_le)),?_⟩
    · intro j
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact gd.trans (le_max_right ..)
      rw [Function.update_of_ne e]
      exact (fd j).trans (le_max_left ..)
    intro a ha j hj
    rcases mem_insert.mp hj with e|l
    · rw [e,Function.update_self,← eq]
      exact vreg _ (mem_filter.mp ha).2
    rw [Function.update_of_ne (show j ≠ i from by
      intro e
      subst j
      exact ni l)]
    exact reg _ (ut ha) _ l
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_actual (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k K : ℕ}
    {F : Curves} {S : Finset Diagram} {B : Finset Triple}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → (∀ a ∈ S, a.base ∈ B) → Rare B n K →
    (∀ a ∈ S, Sound F a) → K*S.card ≤ n^3 * (K*(m*n*k^2)+m*n^2) := by
  obtain ⟨m,lim⟩ := three_corners D
  refine ⟨m,?_⟩
  intro L A n k K F S B inA le cap size g ok f sub av good
  apply count_scaled Diagram.key _ _ _ (key_size inA le g)
  intro c hc T ts same
  have h := lim (F 0) (F 1) (F 2) (F 3) (F 4) (size 0) (size 1) (size 2) (size 3) (size 4)
    (sign F c 6) (sign F c 7) (step (sign F c 6) (sign F c 5) (sign F c 7)) 1
  refine h.count cap le av (tipOf F) ?_ ?_ (fun _ ha => sub _ (ts ha)) ?_
  · exact fun _ ha => good_tip (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (good _ (ts ha))
  · intro a ha
    have z := inA (g a (ts ha)).near₀
    exact ⟨z.1,z.2.2⟩
  intro a ha b hb e
  exact (g _ (ts ha)).by_key (g _ (ts hb))
    ((same _ ha).trans (same _ hb).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_drawn (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P} {n : ℕ}
    {F : Curves} {S : Finset Diagram} {B : Finset Triple}, N ≤ n → Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → (∀ a ∈ S, a.base ∈ B) → Rare B n K → C*S.card < n^5 := by
  obtain ⟨m,good⟩ := count_actual D
  obtain ⟨b,bad⟩ := count_bad D
  let K := C*m+1
  have kp : 0 < K := by unfold K; omega
  refine ⟨K,C*K*(m*k^2+b*k)+1,kp,?_⟩
  intro L A n F S B hn inA le cap size g ok f sub av
  have n0 : 0 < n := by omega
  have tot : K*S.card ≤ n^3*(K*(m*n*k^2)+m*n^2) + K*(n^4*(b*k)) := by
    let U := S.filter fun a => Sound F a
    let V := S.filter fun a => ¬Sound F a
    have u : U ⊆ S := filter_subset ..
    have v : V ⊆ S := filter_subset ..
    rw [← show U.card + V.card = S.card from card_filter_add_card_filter_not (Sound F),mul_add]
    exact Nat.add_le_add (good inA le cap size (fun _ h => g _ (u h)) (fun _ h => ok _ (u h))
      (fun _ h => f _ (u h)) (fun _ h => sub _ (u h)) av (fun _ h => (mem_filter.mp h).2))
      (Nat.mul_le_mul_left _ (bad inA le cap size (fun _ h => g _ (v h))
        (fun _ h => ok _ (v h)) (fun _ h => f _ (v h)) (fun _ h => (mem_filter.mp h).2)))
  apply lt_of_mul_lt_mul_left (a := K) _ (by omega)
  calc
    K*(C*S.card) = C*(K*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tot
    _ = C*m*n^5 + (C*K*(m*k^2+b*k))*n^4 := by ring
    _ < C*m*n^5 + n*n^4 := Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (show C*K*(m*k^2+b*k) < n by omega) (by positivity)) _
    _ = K*n^5 := by unfold K;ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_regular (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P}
    {F : Curves} {S : Finset Diagram} {B : Finset Triple}, N ≤ A.card → Belongs A L → Capped A k → straight L →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, PreparedFace F a) → (∀ a ∈ S, a.base ∈ B) → Rare B A.card K → C*S.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := few_drawn D k (2*C)
  refine ⟨K,max N (2*C*(24*k)),kp,?_⟩
  intro L A F S B hn inA cap col size g ok sub av
  let T := S.filter fun a => Drawn F a
  let U := S.filter fun a => ¬Drawn F a
  have ts : T ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have t : 2*C*T.card < A.card^5 := few ((le_max_left ..).trans hn) inA le_rfl cap
    size (fun _ h => g _ (ts h)) (fun _ h => (ok _ (ts h)).signs)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => sub _ (ts h)) av
  have u : 2*C*U.card ≤ A.card^5 := calc
    _ ≤ 2*C*(24*k*A.card^4) := Nat.mul_le_mul_left _ (count_flat_face cap inA col
      (fun _ h => g _ (us h)) (fun _ h => ok _ (us h)) (fun _ h => (mem_filter.mp h).2))
    _ = 2*C*(24*k)*A.card^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hn)).trans_eq (by ring)
  rw [← show T.card+U.card = S.card from card_filter_add_card_filter_not (Drawn F)]
  nlinarith only [t,u]
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_selected {k : ℕ} (hk : 0 < k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram} {B : Finset Triple},
      N ≤ A.card → Energy.Planar A k L → (∀ a ∈ S, Fits L a) → (∀ a ∈ S, a.base ∈ B) →
      Rare B A.card K → C*S.card < A.card^5 := by
  obtain ⟨D,B,n,_,extract⟩ := local_face hk univ C cp
  obtain ⟨K,N,kp,sparse⟩ := few_regular D k B
  refine ⟨K,max n N,kp,?_⟩
  intro A L S T hn g good sub av
  by_contra! big
  obtain ⟨F,fd,U,us,ub,reg⟩ := extract ((le_max_left ..).trans hn) g good big
  exact ub.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (us ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) (fun _ ha => sub _ (us ha)) av)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_cubes {k : ℕ} (hk : 0 < k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Energy.Planar A k L → Rare L.T A.card K → C*L.cubes.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := few_selected hk C cp
  refine ⟨K,N,kp,?_⟩
  intro A L hn g av
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ l)
    (few hn g fit (fun _ ha => (fit _ ha).near₀) av)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Holds (S : Finset Triple) (n : ℕ) (c : ℝ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ c*(n:ℝ)^2 ≤ (S.filter (full F)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma holds_of_fail {S : Finset Triple} {n K : ℕ} (kp : 0 < K) (fail : ¬ Rare S n K) :
    Holds S n (K:ℝ)⁻¹ := by
  unfold Rare at fail
  push Not at fail
  obtain ⟨G,nz,small,many⟩ := fail
  have pos : 0 < (K:ℝ) := by exact_mod_cast kp
  exact ⟨G,nz,small,(inv_mul_le_iff₀ pos).mpr (by exact_mod_cast many.le)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma restrict_planar {A : Finset P} {L : Latin} {k : ℕ} (g : Energy.Planar A k L)
    {S : Finset Triple} (sub : S ⊆ L.T) : Energy.Planar A k (restrictTable L S sub) :=
  ⟨g.cap,g.rows,g.cols,g.out,g.one,g.two,g.three,fun t ht => g.col t (sub ht)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem same_triples (k d : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {A : Finset P} {L : Latin}
      {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → S ⊆ L.T → δ*(A.card:ℝ)^2 ≤ S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) → Holds S A.card c := by
  obtain ⟨C,_,cost⟩ := reciprocal_budget δ hd
  obtain ⟨R,M,rp,force⟩ := curve_cubes k d C
  obtain ⟨K,N,kp,few⟩ := few_cubes hk R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max M N,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  have good := restrict_planar planar sub
  exact holds_of_fail kp fun av =>
    (few ((le_max_right ..).trans big) good av).not_ge
      (force ((le_max_left ..).trans big) good (S := S) Subset.rfl (cost _ _ mass)
        f h df dh vanish)
end
end OrchardRoots.Local
end
section
namespace OrchardRoots
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def chart : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coordinates (p : (EuclideanSpace ℝ (Fin 2))) : ![(chart p).1, (chart p).2] = (fun i => p i) := by
  funext i
  fin_cases i <;> rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_chart {x y z : (EuclideanSpace ℝ (Fin 2))} (h : z ∈ line[ℝ, x, y]) :
    chart z ∈ line[ℝ, chart x, chart y] := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cap_chart {S U : Finset (EuclideanSpace ℝ (Fin 2))} (h : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (sub : U ⊆ S) :
    Green69.AtMostOnLine 4 (U.image chart) := by
  intro T hT col
  by_contra! hsize
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (show 5 ≤ T.card from hsize)
  apply h (↑(B.image chart.symm))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hT (hB hu))
    simpa using sub hv
  · exact finite_toSet _
  · rw [Set.ncard_coe_finset, card_image_of_injective _ chart.symm.injective, hb]
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨chart.symm p, chart.symm v, ?_⟩
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  obtain ⟨r, hr⟩ := hv x (hB hx)
  exact ⟨r, by rw [hr]; simp [vadd_eq_add]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rich (T : Finset (ℝ × ℝ)) :=
  (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧
    ∃ z ∈ T, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_bound (T : Finset (ℝ × ℝ)) :
    Green69.numPairsWithThird T ≤ T.card ^ 2 := by
  change (rich T).card ≤ _
  simpa only [rich, card_product, sq] using (card_le_card (filter_subset
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 ≠ p.2 ∧
      ∃ z ∈ T, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]) (T ×ˢ T)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem retained_pairs (S U : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      3 ≤ (U.filter (fun x => x ∈ L)).card) :
    A.card ≤ Green69.numPairsWithThird (U.image chart) := by
  change A.card ≤ (rich (U.image chart)).card
  apply card_le_card_of_surjOn
    (fun t : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, chart.symm t.1, chart.symm t.2])
  intro L hL
  obtain ⟨f, g⟩ := hA L hL
  obtain ⟨p, hp, q, hq, z, hz, pq, pz, qz⟩ := two_lt_card.mp g
  obtain ⟨pu, pl⟩ := mem_filter.mp hp
  obtain ⟨qu, ql⟩ := mem_filter.mp hq
  obtain ⟨zu, zl⟩ := mem_filter.mp hz
  have eq := OMA.R_Erdos101_erdos_101_R1.line_through f pl ql pq
  refine ⟨(chart p, chart q), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_image_of_mem _ pu, mem_image_of_mem _ qu⟩, chart.injective.ne pq,
    chart z, mem_image_of_mem _ zu, chart.injective.ne pz.symm, chart.injective.ne qz.symm,
    line_chart (by rwa [eq])⟩, ?_⟩
  simpa only [LinearEquiv.symm_apply_apply] using eq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def BoundedCapture (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A : Finset (ℝ × ℝ), N ≤ A.card → Green69.AtMostOnLine k A →
    δ * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter fun p => eval ![p.1,p.2] F = 0).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem from_green (green : Green69.Goal) (k : ℕ) : BoundedCapture k := by
  intro δ hd
  obtain ⟨c, hc, h⟩ := green k δ hd
  refine ⟨3, c, hc, 0, ?_⟩
  intro A _ cap dense
  obtain ⟨T, sub, mass, F, ne, deg, van⟩ := h A cap dense
  exact ⟨F, ne, deg, mass.trans (Nat.cast_le.mpr (card_le_card fun p hp =>
    mem_filter.mpr ⟨sub hp, van p hp⟩))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem size_transfer {δ n m : ℝ} (_hd : 0 < δ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (le : m ≤ n) (dense : δ * n^2 ≤ m^2) : δ * n ≤ m := by
  rcases hn.eq_or_lt with h|h
  · simpa [← h] using hm
  apply le_of_mul_le_mul_right _ h
  nlinarith [mul_le_mul_of_nonneg_left le hm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extraction (h : BoundedCapture 4) : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro δ hd
  obtain ⟨d, c, hc, N, capture⟩ := h δ hd
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
  refine ⟨d, c * δ, by positivity, M, ?_⟩
  intro S U big sub cap A many lines
  let V := U.image chart
  have vc : V.card = U.card := card_image_of_injective _ chart.injective
  have le : (V.card : ℝ) ≤ S.card := by rw [vc]; exact_mod_cast card_le_card sub
  have pairs : δ * (S.card : ℝ)^2 ≤ Green69.numPairsWithThird V :=
    many.trans (Nat.cast_le.mpr (retained_pairs S U A lines))
  have mass : δ * (S.card : ℝ) ≤ V.card := by
    apply size_transfer hd (by positivity) (by positivity) le
    exact pairs.trans (by exact_mod_cast rich_bound V)
  have large : N ≤ V.card := by
    have hnm : (N : ℝ) ≤ M * δ := ((div_lt_iff₀ hd).mp hM).le
    have hms : (M : ℝ) ≤ S.card := by exact_mod_cast big
    exact_mod_cast (hnm.trans (by nlinarith : (M : ℝ) * δ ≤ V.card))
  have inside : δ * (V.card : ℝ)^2 ≤ Green69.numPairsWithThird V :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) hd.le).trans pairs
  obtain ⟨F, hf, deg, count⟩ := capture V large (cap_chart cap sub) inside
  refine ⟨F, hf, deg, ?_⟩
  have eq : V.filter (fun p => eval ![p.1,p.2] F = 0) =
      (U.filter (fun p => eval (fun i => p i) F = 0)).image chart := by
    unfold V
    rw [filter_image]
    simp_rw [coordinates]
  rw [eq, card_image_of_injective (U.filter _) chart.injective] at count
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left mass hc.le).trans count
end
end OrchardRoots
end
section
namespace OrchardRoots
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem erdos_of_unmarked (h : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1) :
    Erdos101.Goal :=
  OMA.R_Erdos101_erdos_101_R1.main
    (OMA.R_Erdos101_erdos_101_R1_H1_R1.main h OMA.ExternalSecantsSolution)
    OMA.AllFourSolution
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem erdos_of_weak_four (h : BoundedCapture 4) : Erdos101.Goal :=
  erdos_of_unmarked (extraction h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem green_implies_erdos :
    (Green69.Goal) → (Erdos101.Goal) :=
  fun h => erdos_of_weak_four (from_green h 4)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem obstruction (bad : ¬ (Erdos101.Goal)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∀ N : ℕ,
    ∃ S U : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card ∧ U ⊆ S ∧ NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), δ*(S.card : ℝ)^2 ≤ A.card ∧
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < c*S.card := by
  have h := mt erdos_of_unmarked bad
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 at h
  push Not at h
  exact h
end OrchardRoots
end
section
namespace OrchardRoots.Secants
open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def hits (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : MvPolynomial (Fin 2) ℝ)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) P = 0)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma secant_heavy (D : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ hits S P L) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card := by
  obtain ⟨e,c,hc,N,hN⟩ := OMA.ExternalSecantsSolution D (τ/2) (half_pos hτ)
  refine ⟨max D e, min (τ/2) c, lt_min (half_pos hτ) hc, N, ?_⟩
  intro S T hn hTS hcap P hP hd ht hstars
  by_cases h : (τ/2)*S.card ≤ (T.filter (fun p => eval (fun i => p i) P = 0)).card
  · exact ⟨P,hP,hd.trans (le_max_left ..),
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans h⟩
  let W := T.filter (fun p => eval (fun i => p i) P ≠ 0)
  have hw : W ⊆ T := Finset.filter_subset ..
  have mass : (τ/2)*S.card ≤ W.card := by
    have he : ((T.filter (fun p => eval (fun i => p i) P = 0)).card : ℝ) +
        W.card = T.card := by
      dsimp only [W, Ne]
      exact_mod_cast Finset.card_filter_add_card_filter_not
        (s := T) (fun p => eval (fun i => p i) P = 0)
    linarith
  obtain ⟨G,hG,hdeg,hgood⟩ := hN S W hn (hw.trans hTS) hcap P hP hd
    (fun _ hp => (Finset.mem_filter.mp hp).2) mass (by
      intro p hp
      obtain ⟨A,hA,ha⟩ := hstars p (hw hp)
      exact ⟨A,(mul_le_mul_of_nonneg_right (half_le_self hτ.le) (Nat.cast_nonneg _)).trans hA,ha⟩)
  exact ⟨G,hG,hdeg.trans (le_max_right ..),
    ((mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)).trans hgood).trans
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hw))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma capture_mark (D : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
        (mark : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))),
        N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D → (∀ L ∈ A, hits S P L) →
        (∀ L ∈ A, mark L ∈ S ∧ mark L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, eval (fun i => mark L i) F = 0 := by
  let τ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  obtain ⟨d, c, hc, N, hinv⟩ := secant_heavy D τ hτ
  refine ⟨d, c * τ, mul_pos hc hτ, max N 1, ?_⟩
  intro S A mark hN hS hA P hP hD hon hmark hdense
  let n : ℝ := S.card
  have hn : 0 < n := by
    have := (le_max_right N 1).trans hN
    dsimp [n]
    exact_mod_cast (show 0 < S.card by omega)
  let fiber := fun p : (EuclideanSpace ℝ (Fin 2)) => A.filter (fun L => mark L = p)
  let w := fun p : (EuclideanSpace ℝ (Fin 2)) => ((fiber p).card : ℝ)
  let T := S.filter (fun p => τ * n ≤ w p)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hmaps : Set.MapsTo mark (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun L hL => (hmark L hL).1
  have hsum : ∑ p ∈ S, w p = (A.card : ℝ) := by
    dsimp [w, fiber]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcap (p) (hp : p ∈ S) : w p ≤ n := by
    have hsub : fiber p ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLA, hLp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLA, hLp ▸ (hmark L hLA).2⟩
    have hcard := Finset.card_le_card hsub
    have hpencil := pencil_bound hA hp
    dsimp only [w, n]
    exact_mod_cast (show (fiber p).card ≤ S.card by omega)
  have hhot : τ * n ≤ (T.card : ℝ) := by
    have hTsum : (∑ p ∈ T, w p) ≤ T.card * n := by
      calc
        _ ≤ ∑ _p ∈ T, n := Finset.sum_le_sum fun p hp => hcap p (hTS hp)
        _ = _ := by simp
    have hlight : (∑ p ∈ S \ T, w p) ≤ n * (τ * n) := by
      calc
        _ ≤ ∑ _p ∈ S \ T, τ * n := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          exact le_of_not_ge fun h => hp'.2 (Finset.mem_filter.mpr ⟨hp'.1, h⟩)
        _ = ((S \ T).card : ℝ) * (τ * n) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hτ.le hn.le)
          dsimp only [n]
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S) (t := T))
    have htotal := Finset.sum_sdiff hTS (f := w)
    rw [hsum] at htotal
    change δ * n^2 ≤ (A.card : ℝ) at hdense
    have htwice : δ = τ + τ := by dsimp [τ]; ring
    exact (le_of_mul_le_mul_right (a := n) (by nlinarith only [htotal, hlight, hTsum, hdense, htwice]) hn)
  have hstars (p) (hp : p ∈ T) :
      ∃ C : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ * S.card ≤ C.card ∧
        ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ hits S P L := by
    refine ⟨fiber p, (Finset.mem_filter.mp hp).2, ?_⟩
    intro L hL
    obtain ⟨hLA, heq⟩ := Finset.mem_filter.mp hL
    exact ⟨heq ▸ (hmark L hLA).2, hA L hLA, hon L hLA⟩
  obtain ⟨F, hF, hdeg, hmany⟩ :=
    hinv S T ((le_max_left N 1).trans hN) hTS hS P hP hD hhot hstars
  let G := T.filter (fun p => eval (fun i => p i) F = 0)
  let B := A.filter (fun L => mark L ∈ G)
  have hgoodmass : ∑ p ∈ G, w p = (B.card : ℝ) := by
    dsimp only [B, w, fiber]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A G mark
  refine ⟨F, hF, hdeg, B, Finset.filter_subset .., ?_, ?_⟩
  · change c * n ≤ (G.card : ℝ) at hmany
    calc
      (c * τ) * (S.card : ℝ)^2 = (c * n) * (τ * n) := by dsimp [n]; ring
      _ ≤ (G.card : ℝ) * (τ * n) := mul_le_mul_of_nonneg_right hmany (mul_nonneg hτ.le hn.le)
      _ = ∑ _p ∈ G, τ * n := by simp
      _ ≤ ∑ p ∈ G, w p := Finset.sum_le_sum fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      _ = _ := hgoodmass
  · intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).2).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma capture_list (D : ℕ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
        (mark : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))),
        N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D → (∀ L ∈ A, hits S P L) →
        (∀ i, ∀ L ∈ A, mark i L ∈ S ∧ mark i L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, ∀ i, eval (fun j => mark i L j) F = 0 := by
  induction k with
  | zero =>
    refine ⟨0, δ, hδ, 0, ?_⟩
    intro S A mark _ _ _ _ _ _ _ _ hA
    exact ⟨1, one_ne_zero, (by simp), A, Finset.Subset.rfl, hA, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨d, α, hα, N, hfirst⟩ := ih
    obtain ⟨e, β, hβ, M, hlast⟩ := capture_mark D α hα
    refine ⟨d + e, β, hβ, max N M, ?_⟩
    intro S A mark hN hS hA P hP hD hon hp hdense
    obtain ⟨F, hF, hFd, B, hBA, hB, hroots⟩ :=
      hfirst S A (fun i => mark i.castSucc) ((le_max_left N M).trans hN)
        hS hA P hP hD hon (fun i => hp i.castSucc) hdense
    obtain ⟨G, hG, hGe, C, hCB, hC, hlastroot⟩ :=
      hlast S B (mark (Fin.last k)) ((le_max_right N M).trans hN) hS
        (fun L hL => hA L (hBA hL)) P hP hD (fun L hL => hon L (hBA hL)) (fun L hL => hp _ L (hBA hL)) hB
    refine ⟨F * G, mul_ne_zero hF hG, (totalDegree_mul F G).trans (Nat.add_le_add hFd hGe),
      C, hCB.trans hBA, hC, ?_⟩
    intro L hL i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hlastroot L hL]
    · simp [hroots L (hCB hL) j]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_secants (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D →
      ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
      (∀ L ∈ A, hits S P L) → (A.card : ℝ) < ε * (S.card : ℝ)^2 := by
  obtain ⟨d, η, hη, N, hcap⟩ := capture_list D 4 ε hε
  obtain ⟨M, halg⟩ := all_degrees_bound OMA.AllFourSolution d (η / 2) (half_pos hη)
  refine ⟨max (max N M) 1, ?_⟩
  intro S hn hS P hP hD A hA hon
  have hN := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hM := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hpos : 0 < (S.card : ℝ) := by
    have hh := (le_max_right (max N M) 1).trans hn
    exact_mod_cast (show 0 < S.card by omega)
  by_contra! hlarge
  obtain ⟨mark, hpoints, hcover⟩ := enumerate_four hA
  obtain ⟨F, hF, hdeg, B, hBA, hB, hzero⟩ := hcap S A mark hN hS hA P hP hD hon hpoints hlarge
  let T := S.filter (fun p => eval (fun j => p j) F = 0)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    apply (four_lines_finite T).mem_toFinset.mpr
    apply mem_after_restriction hTS (hA L (hBA hL))
    intro p hp hpL
    obtain ⟨i, hi⟩ := hcover L (hBA hL) p hp hpL
    exact Finset.mem_filter.mpr ⟨hp, hi ▸ hzero L hL i⟩
  have hub := halg S.card hM T (Finset.card_le_card hTS) (hS.subset hTS) F hF hdeg
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hub
  have hcard : (B.card : ℝ) ≤ ((four_lines_finite T).toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have himpossible := hB.trans (hcard.trans hub)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hη) (sq_pos_of_pos hpos))) himpossible
end OrchardRoots.Secants
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R1 (four_points)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev GroundLine := AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def parent (t : Triple) : GroundLine := line[ℝ,chart.symm t.1,chart.symm t.2.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Fourth (S : Finset (EuclideanSpace ℝ (Fin 2))) (t : Triple) :=
  chart.symm t.1 ∈ S ∧ chart.symm t.2.1 ∈ S ∧
  parent t ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))
variable {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset P} {k : ℕ} {L : Latin} {B : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma back (p : P) : (fun i => (chart.symm p) i) = atPt p := by
  rw [← coordinates (chart.symm p),chart.apply_symm_apply]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma root_pair (g : Energy.Planar A k L) {t : Triple} (ht : t ∈ L.T) (q : Fourth S t)
    {G : Curve} (f : full G t) : Secants.hits S G (parent t) := by
  change 1 < _
  apply one_lt_card.mpr
  refine ⟨chart.symm t.1,mem_filter.mpr ⟨q.1,left_mem_affineSpan_pair ..,?_⟩,
    chart.symm t.2.1,mem_filter.mpr ⟨q.2.1,right_mem_affineSpan_pair ..,?_⟩,?_⟩
  · rw [back]
    exact f.1
  · rw [back]
    exact f.2.1
  intro h
  exact (g.valid t ht).1.ne (show (0 : Fin 3) ≠ 1 by decide) (chart.symm.injective h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma per_parent (sub : B ⊆ L.T) (four : ∀ t ∈ B, Fourth S t) :
    B.card ≤ (B.image parent).card*16 := by
  apply group_bound parent (B.image parent) (fun _ h => mem_image_of_mem _ h)
  intro l hl U u same
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
  let T := S.filter fun p => p ∈ parent t
  have size : T.card = 4 := four_points (four t ht).2.2
  let f (x : Triple) := (chart.symm x.1,chart.symm x.2.1)
  have m : Set.MapsTo f (↑U) (↑(T ×ˢ T)) := by
    intro v hv
    obtain ⟨a,b,_⟩ := four v (u hv)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨a,?_⟩,mem_filter.mpr ⟨b,?_⟩⟩
    · rw [← same v hv]
      exact left_mem_affineSpan_pair ..
    rw [← same v hv]
    exact right_mem_affineSpan_pair ..
  have i : Set.InjOn f (↑U) := by
    intro v hv w hw e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    have a := chart.symm.injective x
    have b := chart.symm.injective y
    have h : (v.1,v.2.1,v.2.2) ∈ L.T := sub (u hv)
    rw [a,b] at h
    exact Prod.ext a (Prod.ext b (L.xy _ _ _ _ h (sub (u hw))))
  exact (card_le_card_of_injOn f m i).trans_eq (by rw [card_product,size])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rare_four (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset P} {k : ℕ} {L : Latin} {B : Finset Triple},
      N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → Energy.Planar A k L →
      B ⊆ L.T → (∀ t ∈ B, Fourth S t) → Rare B S.card K := by
  have kp' : 0 < (K : ℝ) := by exact_mod_cast kp
  obtain ⟨N,few⟩ := Secants.few_secants 3 ((K:ℝ)*16)⁻¹ (by positivity)
  refine ⟨N,?_⟩
  intro S A k L B big cap g sub four G ng d
  let T := B.filter (full G)
  have tb : T ⊆ B := filter_subset ..
  have rich : ∀ l ∈ T.image parent, l ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact (four _ (tb ht)).2.2
  have all : ∀ l ∈ T.image parent, Secants.hits S G l := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact root_pair g (sub (tb ht)) (four _ (tb ht)) (mem_filter.mp ht).2
  have h := few S big cap G ng d _ rich all
  have lt : ((T.image parent).card:ℝ)*((K:ℝ)*16) < (S.card:ℝ)^2 := by
    rw [mul_comm]
    exact (lt_inv_mul_iff₀ (by positivity : 0 < (K:ℝ)*16)).mp h
  rw [mul_comm,mul_assoc,show (16:ℝ)*_ = _ from mul_comm _ _] at lt
  refine (Nat.mul_le_mul_left K (per_parent (tb.trans sub) (fun _ ht => four _ (tb ht)))).trans ?_
  exact_mod_cast lt.le
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
open EuclideanGeometry
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma extend {A : Finset P} {S : Finset (EuclideanSpace ℝ (Fin 2))} {d k : ℕ}
    (a : A.card ≤ d*S.card) (cap : Green69.AtMostOnLine k A)
    (h : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ U : Finset P, A ⊆ U ∧ S.card ≤ U.card ∧ U.card ≤ (d+1)*S.card ∧
      Green69.AtMostOnLine (k+4) U := by
  let B := S.image chart
  have bs : B.card = S.card := card_image_of_injective _ chart.injective
  refine ⟨A ∪ B,subset_union_left,bs.ge.trans (card_le_card subset_union_right),?_,?_⟩
  · rw [add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add a bs.le)
  intro T t col
  have sub : T ⊆ T ∩ A ∪ T ∩ B := by
    intro x hx
    rcases mem_union.mp (t hx) with j | j
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,j⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,j⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (cap _ inter_subset_right ?_) (cap_chart h Subset.rfl _ inter_subset_right ?_)))
  · exact col.subset (fun _ ht => (mem_inter.mp ht).1)
  exact col.subset (fun _ ht => (mem_inter.mp ht).1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scale_down {C d u n t e : ℕ} (dp : 0 < d) (a : u ≤ d*n)
    (lt : C*d^e*t < u^e) : C*t < n^e := by
  have b := lt.trans_le (Nat.pow_le_pow_left a e)
  rw [mul_pow,mul_comm C,mul_assoc] at b
  exact (mul_lt_mul_iff_right₀ (pow_pos dp e)).mp b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_extended (d k C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset P} {L : Latin} {D : Finset Diagram},
      N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → A.card ≤ d*S.card →
      Energy.Planar A k L → (∀ a ∈ D, Fits L a) → (∀ a ∈ D, Fourth S a.base) →
      C*D.card < S.card^5 := by
  obtain ⟨K,N,kp,few⟩ := few_selected (by omega : 0 < k+4) (C*(d+1)^5) (by positivity)
  obtain ⟨M,rare⟩ := rare_four K kp
  refine ⟨max N M,?_⟩
  intro S A L D n h a g fit q
  obtain ⟨U,au,su,du,cap⟩ := extend a g.cap h
  have plan : Energy.Planar U (k+4) L := ⟨cap,g.rows.trans au,g.cols.trans au,
    g.out.trans au,g.one,g.two,g.three,g.col⟩
  let B := L.T.filter (Fourth S)
  have r : Rare B S.card K := rare ((le_max_right ..).trans n) h g (filter_subset ..)
    (fun _ ht => (mem_filter.mp ht).2)
  refine scale_down (by omega) du (few ((le_max_left ..).trans (n.trans su))
    plan fit (B := B) (fun _ ha => mem_filter.mpr ⟨(fit _ ha).near₀,q _ ha⟩) ?_)
  exact fun G j e => (r G j e).trans (Nat.pow_le_pow_left su 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_extended_cubes (d k C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset P} {L : Latin},
      N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → A.card ≤ d*S.card →
      Energy.Planar A k L → (∀ t ∈ L.T, Fourth S t) → C*L.cubes.card < S.card^5 := by
  obtain ⟨N,few⟩ := few_extended d k C cp
  refine ⟨N,?_⟩
  intro S A L n h a g q
  obtain ⟨D,l,fit⟩ := diagrams_of_cubes L
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ l)
    (few n h a g fit (fun _ ht => q _ (fit _ ht).near₀))
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι I : Type} {S : Finset I} {A : Finset P} {k : ℕ}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j : ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma representatives {J : Type} [DecidableEq J] (S : Finset I) (f : I → J) :
    ∃ T ⊆ S, T.card = (S.image f).card ∧ Set.InjOn f (↑T) := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · exact ⟨∅,Subset.rfl,by simp,by simp⟩
  let _ : Nonempty I := ⟨h.choose⟩
  have pre (b) (m : b ∈ S.image f) : ∃ a ∈ S, f a = b := mem_image.mp m
  choose! g inside r using pre
  refine ⟨(S.image f).image g,image_subset_iff.mpr (fun _ m => inside _ m),
    card_image_of_injOn ?_,?_⟩
  · intro a ha b hb e
    exact (r a ha).symm.trans ((congrArg f e).trans (r b hb))
  intro a ha b hb e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [r u hu,r v hv] at e
  rw [e]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mirror {X Z : ι → P} {Y : P} {s : ι → ℝ} (h : Cell X Z Y s) :
    Cell Z X Y (fun i => 1-s i) := by
  refine ⟨?_,h.nt,fun i => by simpa using h.nz i,?_⟩
  · intro i
    constructor
    · linear_combination (norm := module) (h.on i).2
    linear_combination (norm := module) (h.on i).1
  intro i j ne
  have u := h.sep i j ne
  rw [(h.on i).1,(h.on j).1,wedge_smul,wedge_smul'] at u
  rw [(h.on i).2,(h.on j).2,wedge_smul,wedge_smul']
  exact mul_ne_zero (neg_ne_zero.mpr (h.nz _)) (mul_ne_zero (neg_ne_zero.mpr (h.nz _))
    (right_ne_zero_of_mul (right_ne_zero_of_mul u)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ReverseUnique (S : Finset I) (z : I → ι → P) (y : I → P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, z a = z b → y a = y b → a = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reverse_table (o : Table A S x z y s) (g : ReverseUnique S z y) :
    Table A S z x y (fun a i => 1 - s a i) :=
  ⟨o.mz,o.mx,o.my,fun a ha => mirror (o.cell a ha),o.sameZ,o.sameX,
    fun a ha b hb e f => o.pair a ha b hb f e,g⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma thin_reverse (cap : Capped A k) (o : Table A S x z y s) (ne : i ≠ j) :
    ∃ U ⊆ S, S.card ≤ k*U.card ∧ ReverseUnique U z y := by
  let f (a : I) := (z a i,y a)
  obtain ⟨U,hg,c,r⟩ := representatives S f
  refine ⟨U,hg,?_,fun a ma b mb ez ey => r ma mb (Prod.ext (congrFun ez i) ey)⟩
  rw [c,mul_comm]
  apply count_groups f _ _ le_rfl
  intro a ma T ts eq
  have inj : Set.InjOn (fun u => x u i) (↑T) := by
    intro u hu v hv h
    exact o.pivot u (ts hu) v (ts hv) (o.sameX _ (ts hu) _ (ts hv) i h)
      (congrArg Prod.snd ((eq u hu).trans (eq v hv).symm))
  rw [← card_image_of_injOn inj]
  have n : z a i ≠ y a := (mirror (o.cell _ ma)).apart ne
  refine cap _ (image_subset_iff.mpr fun u hu => o.mx u (ts hu) i) (z a i) (y a-z a i) ?_
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  apply det_line n
  have e := (o.cell _ (ts hu)).on.col i
  have u₁ : z u i = z a i := congrArg Prod.fst (eq _ hu)
  have u₂ : y u = y a := congrArg Prod.snd (eq _ hu)
  rw [u₁,u₂] at e
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination e
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Paint (A : Finset P) := ↥A → Fin 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def color {A : Finset P} (c : Paint A) (p : P) : Fin 3 :=
  if h : p ∈ A then c ⟨p,h⟩ else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rainbow {A : Finset P} (x y z : P) (c : Paint A) : Prop :=
  color c x = 0 ∧ color c y = 1 ∧ color c z = 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma single_paint {A : Finset P} {x y z : P} (mx : x ∈ A) (my : y ∈ A) (mz : z ∈ A)
    (a : x ≠ y) (b : x ≠ z) (g : y ≠ z) :
    (univ : Finset (Paint A)).card ≤ 27 * (univ.filter (rainbow (A := A) x y z)).card := by
  let redo (c : Paint A) : Paint A := fun p =>
    if p.val = x then 0 else if p.val = y then 1 else if p.val = z then 2 else c p
  let recover (c : Paint A) := ((color c x,color c y,color c z),redo c)
  let F := univ.filter (rainbow (A := A) x y z)
  have sub : Set.MapsTo recover (↑(univ : Finset (Paint A)) : Set (Paint A))
      (↑((univ : Finset (Fin 3 × Fin 3 × Fin 3)) ×ˢ F)) := by
    intro c _
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    show rainbow x y z (redo c)
    simp [rainbow,color,redo,mx,my,mz,a.symm,b.symm,g.symm]
  have inj : Function.Injective recover := by
    intro c d e
    obtain ⟨l,h⟩ := Prod.mk.inj e
    obtain ⟨l,r,s⟩ : c ⟨x,mx⟩ = d ⟨x,mx⟩ ∧ c ⟨y,my⟩ = d ⟨y,my⟩ ∧ c ⟨z,mz⟩ = d ⟨z,mz⟩ := by
      simpa [color,mx,my,mz] using l
    funext p
    by_cases u : p.val = x
    · rw [show p = ⟨x,mx⟩ from Subtype.ext u,l]
    by_cases v : p.val = y
    · rw [show p = ⟨y,my⟩ from Subtype.ext v,r]
    by_cases w : p.val = z
    · rw [show p = ⟨z,mz⟩ from Subtype.ext w,s]
    simpa [redo,u,v,w] using congrFun h p
  exact (card_le_card_of_injOn recover sub inj.injOn).trans_eq (by
    rw [card_product,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem color_roles {I : Type} {A : Finset P} {S : Finset I} (x y z : I → P)
    (ok : ∀ i ∈ S, x i ∈ A ∧ y i ∈ A ∧ z i ∈ A ∧ x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    ∃ (c : Paint A) (U : Finset I), U ⊆ S ∧ S.card ≤ 27*U.card ∧
      ∀ i ∈ U, rainbow (x i) (y i) (z i) c := by
  let T := (univ : Finset (Paint A))
  let F := fun c : Paint A => S.filter fun i => rainbow (x i) (y i) (z i) c
  obtain ⟨c,_,top⟩ := T.exists_max_image (fun c => (F c).card) univ_nonempty
  refine ⟨c,F c,filter_subset ..,?_,fun _ e => (mem_filter.mp e).2⟩
  apply le_of_mul_le_mul_right _ (card_pos.mpr (show T.Nonempty from univ_nonempty))
  calc
    _ = ∑ _ ∈ S, T.card := by simp
    _ ≤ ∑ i ∈ S, 27*(T.filter (rainbow (x i) (y i) (z i))).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h,j,k,a,b,d⟩ := ok i hi
      exact single_paint h j k a b d
    _ = 27 * ∑ c ∈ T, (F c).card := by
      rw [← mul_sum]
      exact congrArg (27*·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        fun i c => rainbow (x i) (y i) (z i) c)
    _ ≤ 27 * ∑ _ ∈ T, (F c).card := Nat.mul_le_mul_left _ (sum_le_sum top)
    _ = _ := by rw [sum_const,smul_eq_mul];ring
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι I : Type} {S : Finset I} {A : Finset P} {k : ℕ}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j : ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shade {A : Finset P} (c : Paint A) (l : Fin 3) := A.filter fun p => color c p = l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma disjoint_colors (c : Paint A) {a b : Fin 3} (ne : a ≠ b) :
    Disjoint (shade c a) (shade c b) :=
  disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_line (o : Table A S x z y s) (diff : i ≠ j) {a : I} (h : a ∈ S) :
    z a i ∈ line[ℝ,x a i,y a] := by
  have e := (o.cell a h).on.col i
  have det : wedge (x a i-z a i) (y a-z a i) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at e ⊢
    linear_combination -e
  obtain ⟨t,ht⟩ := det_line ((o.cell _ h).apart diff) det
  exact ht.symm ▸ affine_mem _ _ t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def atSlot (x z : I → ι → P) (y : I → P) (i : ι) (a : I) : Triple := (x a i,y a,z a i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_table (cap : Green69.AtMostOnLine k A) (o : Table A S x z y s)
    (rev : ReverseUnique S z y) (diff : i ≠ j) :
    ∃ U ⊆ S, S.card ≤ 27*U.card ∧ ∃ L : Latin,
      Energy.Planar A k L ∧ L.T.card = U.card ∧ L.T = U.image (atSlot x z y i) := by
  obtain ⟨c,U,us,b,role⟩ := color_roles (S := S) (fun a => x a i) y (fun a => z a i)
    (fun a h => ⟨o.mx _ h i,o.my _ h,o.mz _ h i,(o.cell _ h).apart diff,
      (o.cell _ h).separated diff,Ne.symm ((mirror (o.cell _ h)).apart diff)⟩)
  let t := atSlot x z y i
  let T := U.image t
  have rep (p q r : P) (m : (p,q,r) ∈ T) :
      ∃ a ∈ U, x a i = p ∧ y a = q ∧ z a i = r := by
    simpa only [T,mem_image,t,atSlot,Prod.mk.injEq] using m
  have ub : T ⊆ shade c 0 ×ˢ (shade c 1 ×ˢ shade c 2) := by
    intro u hu
    obtain ⟨a,h,rfl⟩ := mem_image.mp hu
    obtain ⟨l,r,k⟩ := role _ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨o.mx a (us h) i,l⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨o.my a (us h),r⟩,mem_filter.mpr ⟨o.mz a (us h) i,k⟩⟩⟩
  have xy (p q r r' : P) (a : (p,q,r) ∈ T) (b : (p,q,r') ∈ T) : r = r' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,h,j,rfl⟩ := rep _ _ _ b
    rw [o.pivot _ (us hv) _ (us hu) (o.sameX _ (us hv) _ (us hu) i h) j]
  have xz (p q q' r : P) (a : (p,q,r) ∈ T) (b : (p,q',r) ∈ T) : q = q' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,h,rfl,j⟩ := rep _ _ _ b
    rw [o.pair _ (us hv) _ (us hu) (o.sameX _ (us hv) _ (us hu) i h)
      (o.sameZ _ (us hv) _ (us hu) i j)]
  have yz (p p' q r : P) (a : (p,q,r) ∈ T) (b : (p',q,r) ∈ T) : p = p' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,rfl,j,h⟩ := rep _ _ _ b
    rw [rev _ (us hv) _ (us hu) (o.sameZ _ (us hv) _ (us hu) i h) j]
  let L : Latin := ⟨_,_,_,T,ub,xy,xz,yz⟩
  refine ⟨U,us,b,L,⟨cap,filter_subset ..,filter_subset ..,filter_subset ..,
    disjoint_colors c (by decide : (0:Fin 3) ≠ 1),disjoint_colors c (by decide : (0:Fin 3) ≠ 2),
    disjoint_colors c (by decide : (1:Fin 3) ≠ 2),?_⟩,?_,rfl⟩
  · intro u hu
    obtain ⟨a,h,rfl⟩ := mem_image.mp hu
    exact slot_line o diff (us h)
  apply card_image_of_injOn
  intro u hu v hv e
  obtain ⟨g,h⟩ := Prod.mk.inj e
  exact o.pivot _ (us hu) _ (us hv) (o.sameX _ (us hu) _ (us hv) i g) (Prod.mk.inj h).1
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem aligned_slot (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      A.card^2 ≤ C*S.card → ∃ L : Latin, Energy.Planar A k L ∧
        L.T ⊆ S.image (atSlot x z y i) ∧ A.card^5 ≤ K*L.cubes.card := by
  obtain ⟨d,B,N,bp,left⟩ := specified_endpoint ι k (C*k) i j l ij il jl hk (by positivity) m
  obtain ⟨d',B',N',_,right⟩ := specified_endpoint ι k B i j l ij il jl hk bp m
  obtain ⟨J,M,jp,finish⟩ := guided_cubes k (max d d') (B'*27)
  refine ⟨J,max (max N N') M,jp,?_⟩
  intro I A S x z y s big cap o mass
  have h := capped_of_green cap
  obtain ⟨U,us,le,rev⟩ := thin_reverse h o ij
  have mU : A.card^2 ≤ C*k*U.card :=
    mass.trans ((Nat.mul_le_mul_left _ le).trans_eq (mul_assoc ..).symm)
  obtain ⟨F,df,V,vu,mV,r⟩ :=
    left (by omega) le_rfl h (o.sub us) mU
  have hV := o.sub (vu.trans us)
  have revV : ReverseUnique V z y :=
    fun a ha b hb => rev a (vu ha) b (vu hb)
  obtain ⟨G,dg,W,wv,mW,t⟩ :=
    right (by omega) le_rfl h (reverse_table hV revV) mV
  have revW : ReverseUnique W z y :=
    fun a ha b hb => revV a (wv ha) b (wv hb)
  obtain ⟨T,tw,mt,L,planar,size,eq⟩ := slot_table cap (hV.sub wv) revW ij
  have mL : A.card^2 ≤ B'*27*L.T.card := by
    rw [size,mul_assoc]
    exact mW.trans (Nat.mul_le_mul_left _ mt)
  refine ⟨L,planar,eq.le.trans (image_mono _ (tw.trans (wv.trans (vu.trans us)))),
    finish (by omega) planar Subset.rfl mL
    (df.trans (le_max_left ..)) (dg.trans (le_max_right ..)) ?_⟩
  intro u hu
  rw [eq] at hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨r _ (wv (tw ha)),t _ (tw ha)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem covers_slot (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      A.card^2 ≤ C*S.card → Holds (S.image (atSlot x z y i)) A.card c := by
  obtain ⟨R,N,rp,slot⟩ := aligned_slot ι k C i j l ij il jl hk hc m
  obtain ⟨K,M,kp,few⟩ := few_cubes hk R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max N M,?_⟩
  intro I A S x z y s n cap o mass
  obtain ⟨L,g,t,high⟩ := slot ((le_max_left ..).trans n) cap o mass
  exact holds_of_fail kp fun av =>
    (few ((le_max_right ..).trans n) g (av.mono t le_rfl)).not_ge high
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma upper_table {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P}
    {y : I → P} {s : I → ι → ℝ} (o : Table A S x z y s) (i : ι) : S.card ≤ A.card^2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun a => (x a i,y a))
    (fun _ ha => mem_product.mpr ⟨o.mx _ ha i,o.my _ ha⟩) ?_
  intro a ha b hb e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact o.pivot a ha b hb (o.sameX a ha b hb i u) v
open EuclideanGeometry
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem no_completion (ι : Type) [Fintype ι] (k C d : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (hd : 0 < d) (m : k+3 ≤ Fintype.card ι) :
    ∃ N : ℕ, ∀ {I : Type} {V : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ V.card → NonCollinearFor 5 (V : Set (EuclideanSpace ℝ (Fin 2))) → A.card ≤ d*V.card →
      Green69.AtMostOnLine k A → Table A S x z y s →
      (∀ a ∈ S, Fourth V (atSlot x z y i a)) → C*S.card < V.card^2 := by
  obtain ⟨R,N,rp,slot⟩ := aligned_slot ι k (d^2*C) i j l ij il jl hk (by positivity) m
  obtain ⟨M,few⟩ := few_extended_cubes d k (C^5*R) (by positivity)
  refine ⟨max M (C*N),?_⟩
  intro I V A S x z y s n h a cap o q
  by_contra! mass
  have small : V.card ≤ C*A.card := by
    have t : V.card^2 ≤ (C*A.card)^2 := by
      rw [mul_pow]
      exact mass.trans (Nat.mul_le_mul (by nlinarith : C ≤ C^2) (upper_table o i))
    by_contra! lt
    exact t.not_gt (Nat.pow_lt_pow_left lt (by decide))
  have an : N ≤ A.card := Nat.le_of_mul_le_mul_left
    ((le_max_right ..).trans (n.trans small)) hc
  have large : A.card^2 ≤ d^2*C*S.card := by
    have b := Nat.pow_le_pow_left a 2
    rw [mul_pow] at b
    rw [mul_assoc]
    exact b.trans (Nat.mul_le_mul_left _ mass)
  obtain ⟨L,g,t,high⟩ := slot an cap o large
  have tiny := few ((le_max_left ..).trans n) h a g (by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (t hu)
    exact q _ hb)
  apply tiny.not_ge
  rw [mul_assoc]
  exact (Nat.pow_le_pow_left small 5).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ high)
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def observed (p : Marks) (l : Line) : Triple := (p l 1,p l 0,p l 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Scarce (T : Finset Line) (p : Marks) (b : ℕ) :=
  ∀ B : Finset P, ∀ U ⊆ T, Marked B U p →
    ∀ G : Curve, G ≠ 0 → G.totalDegree ≤ 3 →
      (U.filter fun l => full G (observed p l)).card ≤ b*B.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Scarce.sub (a : Scarce T p b) (e : W ⊆ T) : Scarce W p b :=
  fun B U u => a B U (u.trans e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Scarce.rare (a : Scarce T p b) (e : W ⊆ T) (o : Marked B W p)
    (high : K*b ≤ B.card) : Rare (W.image (observed p)) B.card K := by
  intro G nz h
  have eq : ((W.image (observed p)).filter (full G)).card ≤
      (W.filter fun l => full G (observed p l)).card := by
    refine le_trans (card_le_card ?_) (card_image_le (f := observed p)
      (s := W.filter fun l => full G (observed p l)))
    intro t h
    obtain ⟨u,y⟩ := mem_filter.mp h
    obtain ⟨l,w,rfl⟩ := mem_image.mp u
    exact mem_image_of_mem _ (mem_filter.mpr ⟨w,y⟩)
  refine (Nat.mul_le_mul_left K (eq.trans (a B W e o G nz h))).trans ?_
  rw [←mul_assoc,sq]
  exact Nat.mul_le_mul_right _ high
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def NoCopies (k C b n : ℕ) :=
  ∀ {B : Finset P} {W U : Finset Line} {p : Marks} {v : Fin (k+3) → Line → Line},
    n ≤ B.card → Green69.AtMostOnLine k B → Marked B W p → Scarce W p b →
    U ⊆ W → (∀ i, parallelLists W U p 0 (v i)) →
    (∀ l ∈ U, Function.Injective fun i => v i l) → B.card^2 ≤ C*U.card → False
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem no_copies (k C b : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N, NoCopies k C b N := by
  let i : Fin (k+3) := ⟨0, by omega⟩
  let j : Fin (k+3) := ⟨1, by omega⟩
  let l : Fin (k+3) := ⟨2, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have il : i ≠ l := by simp [i,l]
  have jl : j ≠ l := by simp [j,l]
  obtain ⟨K,N,hK,force⟩ :=
    aligned_slot (Fin (k+3)) k C i j l ij il jl kp cp (by simp)
  obtain ⟨R,M,_,few⟩ := few_cubes kp K hK
  refine ⟨max N (max M (R*b)),?_⟩
  intro B W U p v big cap o sc sub val apart mass
  obtain ⟨s,table⟩ := marked_table i o sub v val apart
  obtain ⟨L,planar,subT,dense⟩ := force (by omega) cap table mass
  have seen : L.T ⊆ W.image (observed p) := by
    refine subT.trans (image_subset_iff.mpr ?_)
    intro a g
    refine mem_image.mpr ⟨v i a,((val i).1 a g).1,?_⟩
    change (p (v i a) 1,p (v i a) 0,p (v i a) 2) =
      (p (v i a) 1,p a 0,p (v i a) 2)
    rw [((val i).1 a g).2]
  have rare := sc.rare (Subset.refl _) o (show R*b ≤ B.card by omega)
  exact dense.not_gt (few (by omega) planar (rare.mono seen le_rfl))
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
variable {ι : Type} [Fintype ι] {e : ι ↪ SectionID}
open OMA.R_Green69_green_69_R1_H2_R1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev codeLength (k m : ℕ) := (3*k+3)*m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def threshold (k C m : ℕ) := expense C k m (Finset (Word (codeLength k m)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma twins (o : Marked A T p) (d : Partition A T p g k m L)
    (mass : A.card^2 ≤ C*T.card) (pl : 0 < L) (pc : 0 < C)
    (small : ∀ a, (A.filter fun q => g q = a).card ≤ 2*m)
    (big : threshold k C m ≤ A.card) :
    ∃ (f : Line → Word (codeLength k m)) (e : Fin (k+3) ↪ SectionID),
      Names T p d.idx f ∧ Pattern T d.idx f e ∧
      ∀ i, e i ∈ rich T d.idx p m (2*L*C) := by
  obtain ⟨f,nf⟩ := names (n := codeLength k m) o d
    (fun a => (small a).trans (Nat.mul_le_mul_right _ (by omega)))
    (Nat.mul_le_mul_right _ (by omega))
  have a := many_parts (β := Finset (Word (codeLength k m))) o mass pl pc d.cost d.size big
  have s : ∀ r ∈ rich T d.idx p m (2*L*C), r.2 ∈ A.image g := by
    intro r hr
    obtain ⟨l,e⟩ := exists_part (mem_filter.mp hr).1
    obtain ⟨lt,lr⟩ := mem_filter.mp e
    rw [←lr, d.group l lt]
    exact mem_image_of_mem _ (((o l lt).2.1 0).1)
  obtain ⟨e,i,j,r⟩ := duplicates a (fun r => (part T d.idx r).image f) s
  exact ⟨f,e,nf,⟨j,r⟩,i⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def copyPrice (k R : ℕ) := ((k+3)*(3*k+1)*R)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rigid (o : Marked A T p) (cap : Green69.AtMostOnLine k A) (sc : Scarce T p b)
    (z : Partition A T p g k m L) (pl : 0 < L) (pc : 0 < C)
    (small : ∀ a, (A.filter fun q => g q = a).card ≤ 2*m)
    (big : threshold k C m ≤ A.card)
    (lo : 2*L*C*n < m) (none : NoCopies k (copyPrice k (2*L*C)) b n) :
    C*T.card < A.card^2 := by
  by_contra! mass
  obtain ⟨f,e,nf,pat,r⟩ := twins o z mass pl pc small big
  obtain ⟨v,val,apart⟩ := concurrent nf pat 0
  obtain ⟨le,dense⟩ := bounds o e 0 (r 0) z.size
  rw [Fintype.card_fin] at dense
  have st := sub_lines T z.idx e
  have low : n ≤ (support p (combined T z.idx e)).card := by
    by_contra! low
    exact lo.not_ge (le.trans (Nat.mul_le_mul_left _ low.le))
  exact none low (fun V u => cap V (u.trans (support_sub o st))) (on_support o st)
    (sc.sub st) (included _ _ e 0) val apart dense
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem depth_sparse (k C H b : ℕ) (kp : 0 < k) (cp : 0 < C) (hp : 0 < H) :
    ∃ m N : ℕ, 0 < m ∧ 2*m ≤ N ∧
      ∀ {A : Finset P} {T : Finset Line} {p : Marks} {h : ℝ} {v : Line → ℝ} {g : P → ℕ},
      N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p → Dates T h v →
      m*(A.image g).card ≤ A.card → (∀ a, (A.filter fun q => g q = a).card ≤ 2*m) →
      Depth A T p v g H → Scarce T p b → C*T.card < A.card^2 := by
  have pl : 0 < fee k H := by unfold fee; positivity
  obtain ⟨n,none⟩ := no_copies k (copyPrice k (2*fee k H*C)) b kp
    (by unfold copyPrice; positivity)
  let m := 2*fee k H*C*n+1
  have mp : 0 < m := Nat.succ_pos _
  refine ⟨m,max (2*m) (threshold k C m),mp,le_max_left ..,?_⟩
  intro A T p h v g big cap o dt cost small dep sc
  obtain ⟨z⟩ := partition o cap dt cost mp (by omega) dep
  exact rigid o cap sc z pl cp small (by omega) (Nat.lt_succ_self _) none
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rankBefore (A : Finset P) (h t : ℝ) :=
  (A.filter fun x => coord h x < t).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def band (A : Finset P) (h : ℝ) (m : ℕ) (t : ℝ) :=
  rankBefore A h t / (2*m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma band_mono (A : Finset P) (h : ℝ) (m : ℕ) : Monotone (band A h m) := by
  intro a b ab
  apply Nat.div_le_div_right
  apply card_le_card
  exact fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le ab⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rankBefore_strict (s : x ∈ A) (lt : coord h x < coord h y) :
    rankBefore A h (coord h x) < rankBefore A h (coord h y) := by
  apply card_lt_card
  refine ⟨fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,
    (mem_filter.mp e).2.trans lt⟩,fun bad => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (bad (mem_filter.mpr ⟨s,lt⟩))).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma band_size (inj : Set.InjOn (coord h) (↑A)) (mp : 0 < m) (a : ℕ) :
    (A.filter fun x => (band A h m ∘ coord h) x = a).card ≤ 2*m := by
  refine le_trans (b := (Ico (2*m*a) (2*m*a+2*m)).card) ?_ (by rw [Nat.card_Ico];omega)
  apply card_le_card_of_injOn (rankBefore A h ∘ coord h)
  · intro x ex
    obtain ⟨_,e⟩ := mem_filter.mp ex
    apply mem_Ico.mpr
    rw [←e,← Nat.mul_succ]
    exact ⟨Nat.mul_div_le ..,Nat.lt_mul_div_succ _ (by positivity : 0 < 2*m)⟩
  intro i ei j ej eq
  have pi := (mem_filter.mp ei).1
  have pj := (mem_filter.mp ej).1
  rcases lt_trichotomy (coord h i) (coord h j) with lt|s|lt
  · exact ((rankBefore_strict pi lt).ne eq).elim
  · exact inj pi pj s
  exact ((rankBefore_strict pj lt).ne eq.symm).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma band_count (h : ℝ) (lo : 2*m ≤ A.card) :
    m*(A.image (band A h m ∘ coord h)).card ≤ A.card := by
  have sub : A.image (band A h m ∘ coord h) ⊆ range (A.card/(2*m)+1) := by
    intro i e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le ..)))
  have c := Nat.mul_le_mul_left m (card_le_card sub)
  rw [card_range,Nat.mul_succ] at c
  have b := Nat.mul_div_le A.card (2*m)
  rw [mul_assoc] at b
  omega
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {b : ℝ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma line_change (o : Marked A T p) (e : Dates T h v) (s : l ∈ T) (mbr : q ∈ l)
    (u : ℝ) : val h u (p l 0) - val h u q =
      (u-v l)*(coord h (p l 0) - coord h q) := by
  have a := e _ s _ ((o _ s).2.1 0).2 _ mbr
  unfold Sweep.val at a ⊢
  linear_combination a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma span (o : Marked A T p) (e : Dates T h v) (mono : Monotone b)
    (i : a ∈ live T p v (b ∘ coord h) q u) (diff : a ≠ b (coord h q)) :
    ∃ l ∈ T, ∃ j ∈ T, b (coord h (p l 0)) = a ∧ b (coord h (p j 0)) = a ∧
      val h u (p l 0) ≤ val h u q ∧ val h u q ≤ val h u (p j 0) := by
  obtain ⟨⟨l,r,c,g,eq⟩,j,s,w,f,eq'⟩ := mem_live.mp i
  change b (coord h (p l 0)) = a at eq
  change b (coord h (p j 0)) = a at eq'
  have z := line_change o e r c u
  have t := line_change o e s w u
  rcases lt_or_gt_of_ne diff with lt|gt
  · have d := lt_of_not_ge fun h' => lt.not_ge ((mono h').trans_eq eq)
    have k := lt_of_not_ge fun h' => lt.not_ge ((mono h').trans_eq eq')
    exact ⟨l,r,j,s,eq,eq',sub_nonpos.mp
      (z.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr g) (sub_nonpos.mpr d.le))),
      sub_nonneg.mp ((mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr f)
        (sub_nonpos.mpr k.le)).trans_eq t.symm)⟩
  have d := lt_of_not_ge fun h' => gt.not_ge (eq.symm.trans_le (mono h'))
  have k := lt_of_not_ge fun h' => gt.not_ge (eq'.symm.trans_le (mono h'))
  exact ⟨j,s,l,r,eq',eq,sub_nonpos.mp
    (t.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr f) (sub_nonneg.mpr k.le))),
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr d.le)).trans_eq z.symm)⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
open Polynomial
variable {p q : Polynomial ℝ} {a b c w t : ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sg (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sg_mono : Monotone sg := by
  intro x y h
  unfold sg
  split_ifs <;> first | decide | grind
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma sg_zero : sg a = 1 ↔ a = 0 := by
  unfold sg
  split_ifs <;> simp_all
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sg_nonneg (e : 1 ≤ sg a) : 0 ≤ a := by
  by_contra! h
  simp only [sg,if_pos h] at e
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sg_nonpos (e : sg a ≤ 1) : a ≤ 0 := by
  by_contra! h
  simp only [sg,if_neg h.not_gt,if_neg h.ne'] at e
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def traceSign (p : Polynomial ℝ) (x : ℝ) := sg (p.eval x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sign_mono (ab : a ≤ b)
    (pos : ∀ x ∈ Set.Icc a b, 1 ≤ traceSign (derivative p) x) :
    traceSign p a ≤ traceSign p b := by
  apply sg_mono
  rcases ab.eq_or_lt with eq|lt
  · rw [eq]
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope _ _ lt p.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  have d := sg_nonneg (pos x ⟨hx.1.le,hx.2.le⟩)
  rw [r] at d
  have e := (le_div_iff₀ (sub_pos.mpr lt)).mp d
  rw [zero_mul] at e
  exact sub_nonneg.mp e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sign_anti (ab : a ≤ b)
    (neg : ∀ x ∈ Set.Icc a b, traceSign (derivative p) x ≤ 1) :
    traceSign p b ≤ traceSign p a := by
  apply sg_mono
  rcases ab.eq_or_lt with eq|lt
  · rw [eq]
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope _ _ lt p.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  have d := sg_nonpos (neg x ⟨hx.1.le,hx.2.le⟩)
  rw [r] at d
  have e := (div_le_iff₀ (sub_pos.mpr lt)).mp d
  rw [zero_mul] at e
  exact sub_nonpos.mp e
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
open Polynomial
variable {p q : Polynomial ℝ} {a b c w t : ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Same (p q : Polynomial ℝ) (a b c w : ℝ) :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c w, traceSign p x = traceSign q y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reverse_step (ab : a ≤ b) (cw : c ≤ w)
    (h : Same (derivative p) (derivative q) a b c w)
    (e : traceSign p a = traceSign q w) (f : traceSign p b = traceSign q c) :
    Same p q a b c w := by
  intro x hx y hy
  have left (s) (hs : s ∈ Set.Icc a b) := h s hs c (Set.left_mem_Icc.mpr cw)
  have right (s) (hs : s ∈ Set.Icc c w) :
      traceSign (derivative q) s = traceSign (derivative q) c :=
    (h a (Set.left_mem_Icc.mpr ab) s hs).symm.trans (left a (Set.left_mem_Icc.mpr ab))
  rcases le_total 1 (traceSign (derivative q) c) with pos|neg
  · have hp (s) (hs : s ∈ Set.Icc a b) := pos.trans_eq (left s hs).symm
    have hq (s) (hs : s ∈ Set.Icc c w) := pos.trans_eq (right s hs).symm
    exact le_antisymm
      ((sign_mono hx.2 (fun _ ht => hp _ ⟨hx.1.trans ht.1,ht.2⟩)).trans
        (f.le.trans (sign_mono hy.1 (fun _ ht => hq _ ⟨ht.1,ht.2.trans hy.2⟩))))
      ((sign_mono hy.2 (fun _ ht => hq _ ⟨hy.1.trans ht.1,ht.2⟩)).trans
        (e.ge.trans (sign_mono hx.1 (fun _ ht => hp _ ⟨ht.1,ht.2.trans hx.2⟩))))
  have hp (s) (hs : s ∈ Set.Icc a b) := (left s hs).trans_le neg
  have hq (s) (hs : s ∈ Set.Icc c w) := (right s hs).trans_le neg
  exact le_antisymm
    ((sign_anti hx.1 (fun _ ht => hp _ ⟨ht.1,ht.2.trans hx.2⟩)).trans
      (e.le.trans (sign_anti hy.2 (fun _ ht => hq _ ⟨hy.1.trans ht.1,ht.2⟩))))
    ((sign_anti hy.1 (fun _ ht => hq _ ⟨ht.1,ht.2.trans hy.2⟩)).trans
      (f.ge.trans (sign_anti hx.2 (fun _ ht => hp _ ⟨hx.1.trans ht.1,ht.2⟩))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def code (p : Polynomial ℝ) (x : ℝ) (d : ℕ) (i : Fin (d+1)) :=
  traceSign (derivative^[i.val] p) x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma code_zero (p : Polynomial ℝ) (x : ℝ) (d : ℕ) :
    code p x d 0 = traceSign p x := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shorten (e : code p a (d+1) = code q w (d+1)) :
    code (derivative p) a d = code (derivative q) w d := by
  funext i
  have f := congrFun e i.succ
  simpa only [code,Fin.val_succ,Function.iterate_succ_apply] using f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reverse_signs (ab : a ≤ b) (cw : c ≤ w)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (h : code p a d = code q w d) (g : code p b d = code q c d) :
    Same p q a b c w := by
  induction d generalizing p q with
  | zero =>
    have h₀ : traceSign p a = traceSign q w := congrFun h 0
    intro x _ y _
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dp),
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dq)] at h₀ ⊢
    simpa only [traceSign,eval_C] using h₀
  | succ d ih =>
    refine reverse_step ab cw (ih ?_ ?_ (shorten h) (shorten g)) (congrFun h 0) (congrFun g 0)
    · exact (natDegree_derivative_le p).trans (by omega)
    exact (natDegree_derivative_le q).trans (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma thom (ab : a < b) (cw : c ≤ w)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (nz : p ≠ 0) (zero : p.eval a = 0)
    (h : code p a d = code q w d) : code p b d ≠ code q c d := by
  intro g
  have s := reverse_signs ab.le cw dp dq h g
  apply nz
  apply eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (Set.Icc_infinite ab)
  intro x hx
  have h₀ : traceSign p a = traceSign q w := congrFun h 0
  have e := (s x hx w (Set.right_mem_Icc.mpr cw)).trans h₀.symm
  change p.eval x = 0
  exact sg_zero.mp (e.trans (sg_zero.mpr zero))
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
open MvPolynomial
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Form := MvPolynomial (Fin 2) ℝ
variable {F : Form} {d : ℕ} {h u v t : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma linear_degree (P : Form) (g : Fin 2 → Polynomial ℝ)
    (low : ∀ i, (g i).natDegree ≤ 1) :
    (aeval g P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro m hm
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq,Polynomial.natDegree_C,zero_add]
  exact (Polynomial.natDegree_prod_le ..).trans ((sum_le_sum (fun i _ =>
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (low i)).trans_eq
      (mul_one _)))).trans (le_totalDegree hm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma eval_slice (P : Form) (g : Fin 2 → Polynomial ℝ) (x : ℝ) :
    Polynomial.eval x (aeval g P) = eval (fun i => Polynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul];simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slice (h t : ℝ) (F : Form) : Polynomial ℝ :=
  aeval ![Polynomial.C t-Polynomial.C h*Polynomial.X,Polynomial.X] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def probe (h u v : ℝ) (F : Form) : Polynomial ℝ :=
  let y := Polynomial.C u-Polynomial.C v*Polynomial.X
  aeval ![Polynomial.X-Polynomial.C h*y,y] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma low_slice (h t : ℝ) (F : Form) :
    (slice h t F).natDegree ≤ F.totalDegree := by
  refine linear_degree _ _ ?_
  intro i
  fin_cases i
  · refine (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma low_probe (h u v : ℝ) (F : Form) :
    (probe h u v F).natDegree ≤ F.totalDegree := by
  let y := Polynomial.C u-Polynomial.C v*Polynomial.X
  have z : y.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le ..).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  refine linear_degree _ _ ?_
  intro i
  fin_cases i
  · refine (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using z)
  exact z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slice_value (h t y : ℝ) (F : Form) :
    (slice h t F).eval y = eval ![t-h*y,y] F := by
  unfold slice
  rw [eval_slice]
  congr 2
  funext i
  fin_cases i <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma probe_value (h u v t : ℝ) (F : Form) :
    (probe h u v F).eval t = (slice h t F).eval (u-v*t) := by
  unfold probe
  rw [eval_slice,slice_value]
  congr 2
  funext i
  fin_cases i <;> simp
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
open MvPolynomial
variable {F : Form} {d : ℕ} {h u v t : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma partial_le (i : Fin 2) (P : Form) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  have c := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at c
  have w : m + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr
    (fun z => c (by rw [z,zero_mul]))
  have add : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  exact (Nat.le_succ _).trans (add.symm.trans_le (le_totalDegree w))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def diff (h : ℝ) (F : Form) := pderiv 1 F - C h*pderiv 0 F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma diff_le (h : ℝ) (F : Form) : (diff h F).totalDegree ≤ F.totalDegree := by
  refine (totalDegree_sub ..).trans (max_le (partial_le ..) ((totalDegree_mul ..).trans ?_))
  rw [totalDegree_C,zero_add]
  exact partial_le ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma iterated_low (h : ℝ) (F : Form) (i : ℕ) :
    ((diff h)^[i] F).totalDegree ≤ F.totalDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (diff_le ..).trans ih
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma derivative_slice (h t : ℝ) (F : Form) :
    Polynomial.derivative (slice h t F) = slice h t (diff h F) := by
  unfold slice diff
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add,map_sub,map_mul] at *
    rw [hp,hq]
    ring
  | mul_X p i ih =>
    simp only [map_sub,map_mul] at ih
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.mk_one,pderiv_X_self,
        pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),Derivation.leibniz,
        smul_eq_mul,map_add,map_sub,map_mul,map_zero,map_one,Polynomial.derivative_mul,
        ih,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
        Polynomial.derivative_X,Polynomial.derivative_C,aeval_C,Polynomial.algebraMap_eq] <;>
      ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma iterated_slice (h t : ℝ) (F : Form) (i : ℕ) :
    Polynomial.derivative^[i] (slice h t F) = slice h t ((diff h)^[i] F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,derivative_slice]
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
variable {F : Form} {d : ℕ} {h u v t a b w s : ℝ} {g : ℝ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cross_sign (e : sg a ≠ sg b) : (0 : ℝ) ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  by_contra! z
  unfold sg at e
  split_ifs at e <;> grind
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma source_root {p : Polynomial ℝ} (mg : Monotone g) (eq : g a = g b)
    (ne : sg (p.eval a) ≠ sg (p.eval b)) : g a ∈ p.roots.toFinset.image g := by
  obtain ⟨r,inside,at0⟩ := intermediate_value_uIcc (a := a) (b := b)
    p.continuous.continuousOn (cross_sign ne)
  have nz : p ≠ 0 := by rintro rfl;exact ne (by simp)
  refine mem_image.mpr ⟨r,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr at0),?_⟩
  rcases Set.mem_uIcc.mp inside with e|e
  · exact le_antisymm ((mg e.2).trans_eq eq.symm) (mg e.1)
  exact le_antisymm (mg e.2) (eq.trans_le (mg e.1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def switches (F : Form) (d : ℕ) (h u v : ℝ) (g : ℝ → ℕ) :=
  (univ : Finset (Fin (d+1))).biUnion fun i =>
    (probe h u v ((diff h)^[i.val] F)).roots.toFinset.image g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma switches_card (low : F.totalDegree ≤ d) (h u v : ℝ) (g : ℝ → ℕ) :
    (switches F d h u v g).card ≤ (d+1)*d := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => d) ?_).trans_eq ?_)
  · intro i _
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((low_probe ..).trans ((iterated_low ..).trans low))))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma switch_at (low : F.totalDegree ≤ d) (mg : Monotone g) (eq : g a = g b)
    (nz : slice h a F ≠ 0) (zero : (slice h a F).eval s = 0)
    (same : code (slice h a F) s d = code (slice h b F) w d)
    (below : s < u-v*a) (above : u-v*b ≤ w) : g a ∈ switches F d h u v g := by
  have ne := thom below above ((low_slice ..).trans low) ((low_slice ..).trans low)
    nz zero same
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine mem_biUnion.mpr ⟨i,mem_univ _,source_root mg eq ?_⟩
  simpa only [code,traceSign,iterated_slice,probe_value] using hi
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section
variable {F : Form} {d : ℕ} {h u v t a b w s : ℝ} {g : ℝ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma regular_probe (nz : F ≠ 0) (h : ℝ) : ∃ c : ℝ, probe h c 0 F ≠ 0 := by
  by_contra! all
  apply nz
  apply MvPolynomial.funext
  intro x
  have z := probe_value h (x 1) 0 (x 0 + h*x 1) F
  rw [all,Polynomial.eval_zero,slice_value,zero_mul,sub_zero,add_sub_cancel_right] at z
  rw [show ![x 0,x 1] = x by funext i;fin_cases i <;> rfl] at z
  rw [map_zero]
  exact z.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cut_groups (nz : F ≠ 0) (low : F.totalDegree ≤ d) (h u v : ℝ) (mg : Monotone g) :
    ∃ R : Finset ℕ, R.card ≤ (d+2)*d ∧
      ∀ a b s w : ℝ, g a = g b → (slice h a F).eval s = 0 →
        code (slice h a F) s d = code (slice h b F) w d →
        s < u-v*a → u-v*b ≤ w → g a ∈ R := by
  obtain ⟨c,ne⟩ := regular_probe nz h
  let P := probe h c 0 F
  refine ⟨switches F d h u v g ∪ P.roots.toFinset.image g,?_,?_⟩
  · refine (card_union_le ..).trans ((Nat.add_le_add (switches_card low h u v g)
      (card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((low_probe ..).trans low))))).trans_eq ?_)
    ring
  intro a b s w eq zero same below above
  apply mem_union.mpr
  by_cases e : slice h a F = 0
  · have z : P.eval a = 0 := by unfold P;rw [probe_value,e,Polynomial.eval_zero]
    exact Or.inr (mem_image_of_mem g (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ne).mpr z)))
  exact Or.inl (switch_at low mg eq e zero same below above)
end
end OrchardRoots.OneCurve
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {b : ℝ → ℕ}
open OrchardRoots.OneCurve (slice slice_value code cut_groups)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def signs (F : Curve) (h : ℝ) (d : ℕ) (x : P) :=
  code (slice h (coord h x) F) x.2 d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sign_class (T : Finset Line) (p : Marks) (F : Curve) (h : ℝ) (d : ℕ) :
    ∃ U ⊆ T, T.card ≤ 3^(d+1)*U.card ∧
      ∀ j ∈ U, ∀ l ∈ U, signs F h d (p j 0) = signs F h d (p l 0) := by
  let I := (univ : Finset (Fin (d+1) → Fin 3))
  let f (j) := signs F h d (p j 0)
  let B (r) := T.filter fun l => f l = r
  have maps : Set.MapsTo f (↑T) (↑I) := fun _ _ => mem_univ _
  obtain ⟨c,_,best⟩ := exists_max_image I (fun r => (B r).card) univ_nonempty
  refine ⟨B c,filter_subset ..,?_,fun _ ej _ ek =>
    (mem_filter.mp ej).2.trans (mem_filter.mp ek).2.symm⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum best).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  simp only [I,card_univ,Fintype.card_fun,Fintype.card_fin]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def limit (k d : ℕ) := (d+2)*d+k+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bounded (cap : Green69.AtMostOnLine k A) (o : Marked A T p)
    (e : Dates T h v) (mono : Monotone b) (nz : F ≠ 0) (lo : F.totalDegree ≤ d)
    (onF : ∀ l ∈ T, value F (p l 0) = 0)
    (fixed : ∀ j ∈ T, ∀ l ∈ T, signs F h d (p j 0) = signs F h d (p l 0)) :
    Depth A T p v (b ∘ coord h) (limit k d) := by
  intro q _ u
  let R := (A.filter fun x => val h u x = val h u q).image (b ∘ coord h)
  have small : R.card ≤ k := card_image_le.trans (fiber_cap cap h (fun _ => u) 0 (val h u q))
  obtain ⟨D,a,must⟩ := cut_groups nz lo h (val h u q) u mono
  refine le_trans (b := (insert (b (coord h q)) (D ∪ R)).card) (card_le_card ?_)
    ((card_insert_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add a small)) _))
  intro i w
  by_cases diff : i = b (coord h q)
  · rw [diff];exact mem_insert_self ..
  obtain ⟨l,s,j,t,lg,jg,low,high⟩ := span o e mono w diff
  apply mem_insert_of_mem
  apply mem_union.mpr
  rcases low.eq_or_lt with eq|lt
  · exact Or.inr (mem_image.mpr ⟨p l 0,mem_filter.mpr ⟨((o _ s).2.1 0).1,eq⟩,lg⟩)
  have root : (slice h (coord h (p l 0)) F).eval (p l 0).2 = 0 := by
    rw [slice_value,Sweep.coord,add_sub_cancel_right]
    exact onF l s
  left
  rw [←lg]
  exact must _ _ _ _ (lg.trans jg.symm) root (fixed _ s _ t)
    (lt_sub_iff_add_lt.mpr lt) (sub_le_iff_le_add.mpr high)
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem curve_sparse (k C d b : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Line} {p : Marks} {F : Curve},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
    F ≠ 0 → F.totalDegree ≤ d → (∀ l ∈ T, value F (p l 0) = 0) →
    Scarce T p b → C*T.card < A.card^2 := by
  obtain ⟨m,N,mp,ml,force⟩ := depth_sparse k (C*3^(d+1)) (limit k d) b kp
    (by positivity) (by unfold limit; omega)
  refine ⟨N,?_⟩
  intro A T p F big cap o nz fd van sc
  obtain ⟨h,inj⟩ := shear A
  obtain ⟨U,ut,price,sign⟩ := sign_class T p F h d
  have ou : Marked A U p := fun l u => o l (ut u)
  obtain ⟨v,dt⟩ := dates ou inj
  have dep := bounded cap ou dt (band_mono A h m) nz fd (fun l a => van l (ut a)) sign
  have bound := force big cap ou dt (band_count h (ml.trans big))
    (band_size inj mp) dep (sc.sub ut)
  rw [mul_assoc] at bound
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ price) bound
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def role (W : Finset Line) (p : Marks) (i : Fin 3) := W.image fun l => p l i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma role_sub (o : Marked A T p) (s : W ⊆ T) (i : Fin 3) :
    role W p i ⊆ A := by
  intro z h
  obtain ⟨l,a,rfl⟩ := mem_image.mp h
  exact ((o l (s a)).2.1 i).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma role_count (o : Marked B U p) (s : W ⊆ U) (i : Fin 3) :
    W.card ≤ (role W p i).card*B.card := by
  rw [←card_product]
  apply card_le_card_of_injOn fun l => (p l i,p l (i+1))
  · exact fun l a => mem_product.mpr ⟨mem_image_of_mem _ a,((o l (s a)).2.1 _).1⟩
  intro l a j c e
  exact marked_pair_unique o i l (s a) j (s c) (Prod.mk.inj e).1 (Prod.mk.inj e).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pin_count (cap : Green69.AtMostOnLine k A) (kp : 0 < k) (o : Marked A T p)
    (w : W ⊆ T) (irr : Irreducible F) (lo : F.totalDegree ≤ d)
    (pin : ∀ l ∈ W, value F (p l 0) = 0)
    (away : 2 ≤ F.totalDegree → F.totalDegree ≤ 3 → ∀ l ∈ W, value F (p l 1) ≠ 0)
    (nz : G ≠ 0) (dc : G.totalDegree ≤ 3) (all : ∀ l ∈ W, full G (observed p l)) :
    ∃ i, (role W p i).card ≤ d*3+k := by
  have x : ∀ a ∈ role W p 0, value F a = 0 := by
    intro a h
    obtain ⟨l,e,rfl⟩ := mem_image.mp h
    exact pin l e
  by_cases small : F.totalDegree ≤ 1
  · exact ⟨0, (linear_bound (cap_subset (capped_of_green cap) (role_sub o w 0))
      kp irr.ne_zero small x).trans (Nat.le_add_left _ _)⟩
  by_cases div : F ∣ G
  · obtain ⟨J,rfl⟩ := div
    have jnz := right_ne_zero_of_mul nz
    rw [MvPolynomial.totalDegree_mul_of_isDomain irr.ne_zero jnz] at dc
    have y : ∀ a ∈ role W p 1, value J a = 0 := by
      intro a h
      obtain ⟨l,e,rfl⟩ := mem_image.mp h
      have eq : value (F*J) (p l 1) = 0 := (all l e).1
      rw [show value (F*J) (p l 1) = value F (p l 1) * value J (p l 1) from
        map_mul (MvPolynomial.eval (atPt (p l 1))) _ _] at eq
      exact (mul_eq_zero.mp eq).resolve_left (away (by omega) (by omega) l e)
    exact ⟨1, (linear_bound (cap_subset (capped_of_green cap) (role_sub o w 1))
      kp jnz (by omega) y).trans (Nat.le_add_left _ _)⟩
  have y : ∀ a ∈ role W p 0, value G a = 0 := by
    intro a h
    obtain ⟨l,e,rfl⟩ := mem_image.mp h
    exact (all l e).2.1
  exact ⟨0, (bezout irr div x y).trans ((Nat.mul_le_mul lo dc).trans (Nat.le_add_right _ _))⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem irreducible_sparse (k C d : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Line} {p : Marks} {F : Curve},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
    Irreducible F → F.totalDegree ≤ d → (∀ l ∈ T, value F (p l 0) = 0) →
    (2 ≤ F.totalDegree → F.totalDegree ≤ 3 → ∀ l ∈ T, value F (p l 1) ≠ 0) →
    C*T.card < A.card^2 := by
  obtain ⟨N,sparse⟩ := curve_sparse k C d (d*3+k) kp cp
  refine ⟨N,?_⟩
  intro A T p F big cap o irr lo pin away
  apply sparse big cap o irr.ne_zero lo pin
  intro B U u marked G nz dc
  let W := U.filter fun l => full G (observed p l)
  have s : W ⊆ U := filter_subset ..
  have w := s.trans u
  obtain ⟨i,b⟩ := pin_count cap kp o w irr lo (fun l a => pin l (w a))
    (fun h j l a => away h j l (w a)) nz dc (fun _ e => (mem_filter.mp e).2)
  exact (role_count marked s i).trans (Nat.mul_le_mul_right _ b)
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma on_line (a : q ∈ line[ℝ,x,y]) : value (edge x y) q = 0 := by
  rw [edge_value]
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp a
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,wedge,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma intersections (irr : Irreducible F) (hi : 2 ≤ F.totalDegree)
    (o : Marked A T p) (lt : l ∈ T) (s : ∀ x ∈ B, x ∈ l)
    (onF : ∀ x ∈ B, value F x = 0) : B.card ≤ F.totalDegree := by
  let E := edge (p l 0) (p l 1)
  have ne : p l 0 ≠ p l 1 := (o l lt).1.ne (by decide)
  have nz : E ≠ 0 := (edge_prime ne).ne_zero
  have de : E.totalDegree = 1 := edge_degree ne
  have div : ¬ F ∣ E := by
    rintro ⟨H,eq⟩
    rw [eq] at nz de
    rw [MvPolynomial.totalDegree_mul_of_isDomain irr.ne_zero (right_ne_zero_of_mul nz)] at de
    omega
  have van : ∀ x ∈ B, value E x = 0 := by
    intro x a
    exact on_line ((o l lt).2.2 ▸ s x a)
  exact (bezout irr div onF van).trans_eq (by rw [de,mul_one])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma three (irr : Irreducible F) (hi : 2 ≤ F.totalDegree)
    (o : Marked A T p) (lt : l ∈ T)
    (onF : ∀ x ∈ A, x ∈ l → value F x = 0) :
    3 ≤ F.totalDegree := by
  let B := univ.image (p l)
  have hit : ∀ x ∈ B, x ∈ A ∧ x ∈ l := by
    intro x a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact (o l lt).2.1 i
  have h := intersections irr hi o lt (fun x a => (hit x a).2)
    (fun x a => onF x (hit x a).1 (hit x a).2)
  unfold B at h
  rw [card_image_of_injective _ (o l lt).1,card_univ,Fintype.card_fin] at h
  exact h
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Meets (A : Finset P) (F : Curve) (l : Line) :=
  ∃ x ∈ A, x ∈ l ∧ value F x = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Contains (A : Finset P) (F : Curve) (l : Line) :=
  ∀ x ∈ A, x ∈ l → value F x = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Carries (A : Finset P) (F : Curve) (l : Line) :=
  ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ G.totalDegree = 3 ∧ Contains A G l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma third (o : Marked A T p) (lt : l ∈ T) (x y : P) :
    ∃ z ∈ A, z ∈ l ∧ z ≠ x ∧ z ≠ y := by
  by_contra! fail
  have sub : univ.image (p l) ⊆ ({x,y} : Finset P) := by
    intro z e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨u,v⟩ := (o l lt).2.1 i
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun a =>
      mem_singleton.mpr (fail (p l i) u v a))
  have h := card_le_card sub
  rw [card_image_of_injective _ (o l lt).1,card_univ,Fintype.card_fin] at h
  have b := card_insert_le x ({y} : Finset P)
  rw [card_singleton] at b
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma second (irr : Irreducible F) (o : Marked A T p) (lt : l ∈ T)
    (bad : ¬ Carries A F l) (x : P) (z : value F x = 0) :
    ∃ y ∈ A, y ∈ l ∧ x ≠ y ∧ (2 ≤ F.totalDegree → F.totalDegree ≤ 3 → value F y ≠ 0) := by
  by_cases h : 2 ≤ F.totalDegree ∧ F.totalDegree ≤ 3
  · have off : ¬ Contains A F l := fun all => bad ⟨F,dvd_refl _,irr,
      le_antisymm h.2 (three irr h.1 o lt all),all⟩
    unfold Contains at off
    push Not at off
    obtain ⟨y,u,v,f⟩ := off
    exact ⟨y,u,v,fun e => f (e ▸ z),fun _ _ => f⟩
  obtain ⟨y,u,v,ne,_⟩ := third o lt x x
  exact ⟨y,u,v,ne.symm,fun a b => (h ⟨a,b⟩).elim⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma remark (irr : Irreducible F) (o : Marked A T p) (hit : ∀ l ∈ T, Meets A F l)
    (bad : ∀ l ∈ T, ¬ Carries A F l) :
    ∃ q : Marks, Marked A T q ∧ (∀ l ∈ T, value F (q l 0) = 0) ∧
      (2 ≤ F.totalDegree → F.totalDegree ≤ 3 → ∀ l ∈ T, value F (q l 1) ≠ 0) := by
  have pick (l : Line) (lt : l ∈ T) :
      ∃ u : Fin 3 → P, (Function.Injective u ∧ (∀ i, u i ∈ A ∧ u i ∈ l) ∧
        l = line[ℝ,u 0,u 1]) ∧ value F (u 0) = 0 ∧
        (2 ≤ F.totalDegree → F.totalDegree ≤ 3 → value F (u 1) ≠ 0) := by
    obtain ⟨x,xa,xl,z⟩ := hit l lt
    obtain ⟨y,ya,yl,xy,off⟩ := second irr o lt (bad l lt) x z
    obtain ⟨w,wa,wl,wx,wy⟩ := third o lt x y
    refine ⟨![x,y,w],⟨?_,?_,(o.through lt xl yl xy).symm⟩,z,off⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [xy,xy.symm,wx,wx.symm,wy,wy.symm]
    · intro i
      fin_cases i <;> simp [xa,xl,ya,yl,wa,wl]
  choose! q ok a b using pick
  exact ⟨q,ok,a,fun u v l e => b l e u v⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma hit_factor (nz : F ≠ 0) (ne : T.Nonempty) (hit : ∀ l ∈ T, Meets A F l) :
    ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ G.totalDegree ≤ F.totalDegree ∧
      ∃ U ⊆ T, U.Nonempty ∧ (∀ l ∈ U, Meets A G l) ∧ T.card ≤ F.totalDegree*U.card := by
  induction F using (measure (fun H : Curve => H.totalDegree)).wf.induction generalizing T with
  | h F ih =>
    have unit : ¬ IsUnit F := by
      obtain ⟨l,a⟩ := ne
      obtain ⟨x,_,_,e⟩ := hit l a
      exact fun u => (u.map (MvPolynomial.eval (atPt x))).ne_zero e
    have pos : 0 < F.totalDegree := Nat.pos_of_ne_zero (fun e => unit (const_unit nz e))
    by_cases irr : Irreducible F
    · exact ⟨F,dvd_refl _,irr,le_rfl,T,Subset.rfl,ne,hit,Nat.le_mul_of_pos_left _ pos⟩
    have split : ∃ L R : Curve, F = L*R ∧ ¬ IsUnit L ∧ ¬ IsUnit R := by
      by_contra! bad
      exact irr ⟨unit,fun {L R} e => or_iff_not_imp_left.mpr (bad L R e)⟩
    obtain ⟨L,R,rfl,ul,ur⟩ := split
    have nl := left_ne_zero_of_mul nz
    have nr := right_ne_zero_of_mul nz
    have pl : L.totalDegree ≠ 0 := fun e => ul (const_unit nl e)
    have pr : R.totalDegree ≠ 0 := fun e => ur (const_unit nr e)
    have deg := MvPolynomial.totalDegree_mul_of_isDomain nl nr
    let V := T.filter (Meets A L)
    let W := T.filter (Meets A R)
    have add : T.card ≤ V.card + W.card := by
      apply le_trans _ (card_union_le V W)
      apply card_le_card
      intro l a
      obtain ⟨x,u,v,e⟩ := hit l a
      unfold value at e
      rw [map_mul] at e
      rcases mul_eq_zero.mp e with m|m
      · exact mem_union_left _ (mem_filter.mpr ⟨a,x,u,v,m⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨a,x,u,v,m⟩)
    have nt := card_pos.mpr ne
    by_cases c : V.card*R.totalDegree ≤ W.card*L.totalDegree
    · have w : W.Nonempty := by
        by_contra! fail
        rw [fail,card_empty,zero_mul] at c
        rw [fail,card_empty] at add
        exact (Nat.mul_pos (show 0 < V.card by omega) (Nat.pos_of_ne_zero pr)).not_ge c
      have rel : R.totalDegree < (L*R).totalDegree := by omega
      obtain ⟨G,e,i,d,U,u,n,s,b⟩ := ih R rel nr w (fun _ a => (mem_filter.mp a).2)
      refine ⟨G,dvd_mul_of_dvd_right e L,i,d.trans rel.le,U,u.trans (filter_subset ..),n,s,?_⟩
      rw [deg,add_mul]
      have a : V.card ≤ L.totalDegree*U.card := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero pr)
        exact c.trans ((Nat.mul_le_mul_right _ b).trans_eq (by ring))
      omega
    have v : V.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun e => c (by rw [e,zero_mul];omega))
    have rel : L.totalDegree < (L*R).totalDegree := by omega
    obtain ⟨G,e,i,d,U,u,n,s,b⟩ := ih L rel nl v (fun _ a => (mem_filter.mp a).2)
    refine ⟨G,dvd_mul_of_dvd_left e R,i,d.trans rel.le,U,u.trans (filter_subset ..),n,s,?_⟩
    rw [deg,add_mul]
    have a : W.card ≤ R.totalDegree*U.card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero pl)
      exact (le_of_not_ge c).trans ((Nat.mul_le_mul_right _ b).trans_eq (by ring))
    omega
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scarce_failures (k C d : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ {A : Finset P} {T : Finset Line} {p : Marks} {F : Curve},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
    Irreducible F → F.totalDegree ≤ d → (∀ l ∈ T, Meets A F l) →
    (∀ l ∈ T, ¬ Carries A F l) → C*T.card < A.card^2 := by
  obtain ⟨N,h⟩ := irreducible_sparse k C d kp cp
  refine ⟨N+1,by omega,?_⟩
  intro A T p F big cap o irr lo hit bad
  obtain ⟨q,t,pin,away⟩ := remark irr o hit bad
  exact h (by omega) cap t irr lo pin away
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exceptions (k C d : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Line} {p : Marks} {F : Curve},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
    F ≠ 0 → F.totalDegree ≤ d →
    C*(T.filter fun l => Meets A F l ∧ ¬ Carries A F l).card < A.card^2 := by
  obtain ⟨N,np,few⟩ := scarce_failures k (C*(d+1)) d kp (by positivity)
  refine ⟨N,?_⟩
  intro A T p F big cap o nz fd
  let V := T.filter fun l => Meets A F l ∧ ¬ Carries A F l
  by_cases ne : V.Nonempty
  · obtain ⟨G,dv,irr,lo,U,u,_,hit,mass⟩ := hit_factor (A := A) nz ne
      (fun _ a => (mem_filter.mp a).2.1)
    have bad (l) (a : l ∈ U) : ¬ Carries A G l := by
      rintro ⟨H,s,i,j,c⟩
      exact (mem_filter.mp (u a)).2.2 ⟨H,s.trans dv,i,j,c⟩
    have ou : Marked A U p := fun l a => o l (mem_filter.mp (u a)).1
    have bound := few big cap ou irr (lo.trans fd) hit bad
    rw [mul_assoc] at bound
    exact lt_of_le_of_lt (Nat.mul_le_mul_left C
      (mass.trans (Nat.mul_le_mul_right _ (by omega : F.totalDegree ≤ d+1)))) bound
  change C*V.card < _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact pow_pos (np.trans_le big) _
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma of_irreducible (irr : Irreducible F) (has : Carries A F l) :
    F.totalDegree = 3 ∧ Contains A F l := by
  obtain ⟨G,dv,ig,d,c⟩ := has
  refine ⟨?_,fun x a h => value_of_dvd dv (c x a h)⟩
  obtain ⟨H,eq⟩ := dv
  have u := (irr.isUnit_or_isUnit eq).resolve_left ig.not_isUnit
  have z := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
  rw [eq,MvPolynomial.totalDegree_mul_of_isDomain ig.ne_zero u.ne_zero,z,d,add_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component (k C d : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Line} {p : Marks} {F : Curve},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
    F ≠ 0 → F.totalDegree ≤ d → (∀ l ∈ T, Meets A F l) → A.card^2 ≤ C*T.card →
    ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ G.totalDegree = 3 ∧
      ∃ U ⊆ T, T.card ≤ 2*d*U.card ∧ ∀ l ∈ U, Contains A G l := by
  obtain ⟨N,np,few⟩ := scarce_failures k (2*C*(d+1)) d kp (by positivity)
  refine ⟨N,?_⟩
  intro A T p F big cap o nz fd hit mass
  have ne : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun e =>
    (pow_pos (np.trans_le big) 2).not_ge (mass.trans_eq (by rw [e,mul_zero])))
  obtain ⟨G,dv,irr,lo,V,s,n,h,b⟩ := hit_factor nz ne hit
  let U := V.filter (Carries A G)
  let W := V.filter fun l => ¬ Carries A G l
  have split : U.card + W.card = V.card := card_filter_add_card_filter_not ..
  have w : W ⊆ V := filter_subset ..
  have u : U ⊆ V := filter_subset ..
  have ow : Marked A W p := fun l a => o _ (s (w a))
  have price := few big cap ow irr (lo.trans fd)
    (fun _ a => h _ (w a)) (fun _ a => (mem_filter.mp a).2)
  have bound : T.card ≤ (d+1)*V.card := b.trans (Nat.mul_le_mul_right _ (by omega))
  have small : 2*W.card < V.card := by
    by_contra! bad
    apply price.not_ge
    calc
      _ ≤ _ := mass
      _ ≤ C*((d+1)*V.card) := Nat.mul_le_mul_left _ bound
      _ ≤ C*((d+1)*(2*W.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bad)
      _ = _ := by ring
  have all (l) (a : l ∈ U) := of_irreducible irr (A := A) (l := l) (mem_filter.mp a).2
  obtain ⟨l,a⟩ := card_pos.mp (show 0 < U.card by omega)
  refine ⟨G,dv,irr,(all l a).1,U,u.trans s,?_,fun r e => (all r e).2⟩
  exact b.trans ((Nat.mul_le_mul fd (show V.card ≤ 2*U.card by omega)).trans_eq (by ring))
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}

end
end OrchardRoots.Sections
end
end
