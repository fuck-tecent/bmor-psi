import Conjectures.Erdos.Oai14Nagell.Cubes.Split
import Conjectures.Erdos.Oai14Nagell.Cubes.Foundation

namespace NagellCubes

open C

def atom (a b : ℤ) : C := ⟨a,b,0⟩
def thue (a b : ℤ) : ℤ := a^3-3*a*b^2-b^3
def metric (a b : ℤ) : ℤ := a^2+a*b+b^2

theorem norm_atom (a b : ℤ) : C.norm (atom a b) = thue a b := by
  simp [C.norm,atom,thue]

theorem atom_linear (a b : ℤ) :
    atom a b - t*sig (atom a b) = (1-t)*sig (sig (atom a b)) := by
  apply C.ext <;> simp only [atom,t,sig,C.subDef,C.mul_def,C.prod,C.one_def] <;> ring

theorem inv_omt : (1-t)*sig (sig t) = 1 := by decide

def relative (u v : C) : S :=
  ⟨(u-t*v)*sig (sig t),(v-u)*sig (sig t)⟩

theorem relative_u (u v : C) : U (relative u v) = u := by
  simp only [U,relative]
  linear_combination u * inv_omt
theorem relative_v (u v : C) : V (relative u v) = v := by
  simp only [V,relative]
  linear_combination v * inv_omt

theorem relative_norm (u v : C) (he : u^2-t*v^2=1-t) : (relative u v).norm=1 := by
  let w := relative u v
  have h : (1-t)*w.norm = U w^2-t*V w^2 := by
    rw [norm_rel,U,V]
    ring
  unfold w at h
  rw [relative_u,relative_v,he] at h
  have hh := congrArg (fun z => z * sig (sig t)) h
  calc
    (relative u v).norm = ((1-t)*sig (sig t))*(relative u v).norm := by rw [inv_omt,one_mul]
    _ = ((1-t)*(relative u v).norm)*sig (sig t) := by ring
    _ = (1-t)*sig (sig t) := hh
    _ = 1 := inv_omt

theorem class_to_ratio (a b : ℤ) (hh : thue a b=1) (w : S) (hw : Class w)
    (he : atom a b = U w^2 * sig (sig (atom a b))) :
    metric a b = 1 ∨ metric a b = 7 := by
  rcases hw with rfl|rfl|rfl
  · rw [show U 1^2 = 1 by decide,one_mul] at he
    have h := congrArg C.y he
    simp [atom,C.sig] at h
    have hb : b=0 := by omega
    subst b
    simp [thue] at hh
    have ha : a=1 := by
      by_contra h
      rcases lt_or_gt_of_ne h with l|g
      · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (show a ≤ 0 by omega)
        nlinarith
      · have := mul_nonneg (show 0 ≤ a-1 by omega) (sq_nonneg a)
        nlinarith [sq_nonneg (a-1)]
    exact .inl (by rw [ha]; decide)
  · rw [show U (star B)^2 = ⟨4,-1,-1⟩ by decide] at he
    have h := congrArg C.y he
    simp [atom,C.sig,C.mul_def,C.prod] at h
    have ha : a = -2*b := by omega
    rw [ha] at hh
    unfold thue at hh
    have hbad : -3*b^3=1 := by linear_combination hh
    omega
  · rw [show U (-(A^2 * star B))^2 = ⟨-4,11,7⟩ by decide] at he
    have h := congrArg C.y he
    simp [atom,C.sig,C.mul_def,C.prod] at h
    have ha : a=2*b := by omega
    rw [ha] at hh
    unfold thue at hh
    have hb3 : b^3=1 := by linear_combination hh
    have hb : b=1 := by
      by_contra h
      rcases lt_or_gt_of_ne h with l|g
      · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (show b ≤ 0 by omega)
        nlinarith
      · have := mul_nonneg (show 0 ≤ b-1 by omega) (sq_nonneg b)
        nlinarith [sq_nonneg (b-1)]
    exact .inr (by rw [ha,hb]; decide)

theorem from_square (a b : ℤ) (hh : thue a b=1) (Z : C)
    (hz : Z^2=atom a b) : metric a b = 1 ∨ metric a b = 7 := by
  let X := sig Z
  let Y := sig (sig Z)
  let d := Y * (atom a b * sig (atom a b))
  have hx : X^2 = sig (atom a b) := by rw [← hz]; simp only [X,pow_two,C.sig_mul]
  have hy : Y^2 = sig (sig (atom a b)) := by rw [← hz]; simp only [Y,pow_two,C.sig_mul]
  have hd : Y*d=1 := by
    have ee := C.norm_formula (atom a b)
    rw [norm_atom,hh,Int.cast_one] at ee
    calc
      Y*d = atom a b * sig (atom a b) * Y^2 := by unfold d; ring
      _ = 1 := by rw [hy,← ee]
  have hs1 : Z * sig d = 1 := by
    have h := congrArg sig hd
    rw [C.sig_mul,C.sig_one] at h
    simpa only [Y,C.sig_three] using h
  have hs2 : X * sig (sig d) = 1 := by
    have h := congrArg sig hs1
    rw [C.sig_mul,C.sig_one] at h
    exact h
  let u := Z*d
  let v := X*d
  have hu : u^2-t*v^2 = 1-t := by
    calc
      u^2-t*v^2 = (Z^2-t*X^2)*d^2 := by unfold u v; ring
      _ = ((1-t)*Y^2)*d^2 := by rw [hz,hx,hy,atom_linear]
      _ = 1-t := by rw [mul_assoc,← mul_pow,hd,one_pow,mul_one]
  have hs : v * sig (sig u) = 1 := by
    calc
      v * sig (sig u) = X*d*(Y*sig (sig d)) := by simp only [v,u,Y,C.sig_mul]
      _ = (Y*d)*(X*sig (sig d)) := by ring
      _ = 1 := by rw [hd,hs2,one_mul]
  have ht : u * sig u = v := by
    calc
      u * sig u = Z*d*(X*sig d) := by simp only [u,X,C.sig_mul]
      _ = (Z*sig d)*v := by unfold v; ring
      _ = v := by rw [hs1,one_mul]
  have hclass := all_classes (relative u v) (relative_norm u v hu)
    (by rw [F,relative_u,relative_v,hs,sub_self])
    (by rw [G,relative_u,relative_v,ht,sub_self])
  apply class_to_ratio a b hh (relative u v) hclass
  rw [relative_u,← hy,← mul_pow,show u*Y=Z by unfold u; rw [mul_assoc,mul_comm d,hd,mul_one],hz]

theorem pair_step (a b : ℤ) :
    atom b (-a-b) = -t*sig (atom a b) ∧
    thue b (-a-b)=thue a b ∧ metric b (-a-b)=metric a b := by
  refine ⟨?_,?_,?_⟩
  · apply C.ext <;> simp only [atom,t,C.negDef,C.mul_def,C.prod,C.sig] <;> ring
  · unfold thue; ring
  · unfold metric; ring

theorem pair_pos_1 (r : C.Roots) {z : C}
    (hi : 0 < C.val r.i z) (hj : C.val r.j z < 0) (hk : C.val r.k z < 0) :
    C.Positive r (-t*sig (-t*sig z)) := by
  have t0 : C.val r.i (-t) = -r.i := by simp [C.val,C.negDef,t]
  have t1 : C.val r.j (-t) = -r.j := by simp [C.val,C.negDef,t]
  have t2 : C.val r.k (-t) = -r.k := by simp [C.val,C.negDef,t]
  have i : 0 < -r.i := by linarith [r.bi.2]
  have j : -r.j < 0 := by linarith [r.bj.1]
  have k : -r.k < 0 := by linarith [r.bk.1]
  simp only [C.Positive,C.val_mul r.ri,C.val_mul r.rj,C.val_mul r.rk,C.val_sig r.ri,
    C.val_sig r.rj,C.val_sig r.rk,r.ij,r.jk,r.ki,t0,t1,t2]
  exact ⟨mul_pos i (mul_pos_of_neg_of_neg j hk),
    mul_pos_of_neg_of_neg j (mul_neg_of_neg_of_pos k hi),
    mul_pos_of_neg_of_neg k (mul_neg_of_pos_of_neg i hj)⟩

theorem pair_pos_2 (r : C.Roots) {z : C}
    (hi : C.val r.i z < 0) (hj : 0 < C.val r.j z) (hk : C.val r.k z < 0) :
    C.Positive r (-t*sig z) := by
  have t0 : C.val r.i (-t) = -r.i := by simp [C.val,C.negDef,t]
  have t1 : C.val r.j (-t) = -r.j := by simp [C.val,C.negDef,t]
  have t2 : C.val r.k (-t) = -r.k := by simp [C.val,C.negDef,t]
  have i : 0 < -r.i := by linarith [r.bi.2]
  have j : -r.j < 0 := by linarith [r.bj.1]
  have k : -r.k < 0 := by linarith [r.bk.1]
  simp only [C.Positive,C.val_mul r.ri,C.val_mul r.rj,C.val_mul r.rk,C.val_sig r.ri,
    C.val_sig r.rj,C.val_sig r.rk,r.ij,r.jk,r.ki,t0,t1,t2]
  exact ⟨mul_pos i hj,mul_pos_of_neg_of_neg j hk,mul_pos_of_neg_of_neg k hi⟩

theorem solve_thue (a b : ℤ) (h : a^3-3*a*b^2-b^3=1) :
    a^2+a*b+b^2=1 ∨ a^2+a*b+b^2=7 := by
  obtain ⟨r⟩ := C.roots_exist
  have hp (u v : ℤ) (he : thue u v=1) (hpos : C.Positive r (atom u v)) :
      metric u v = 1 ∨ metric u v = 7 := by
    obtain ⟨Z,hz⟩ := C.positive_square r _ hpos (by rw [norm_atom,he])
    exact from_square u v he Z hz
  change thue a b = 1 at h
  change metric a b = 1 ∨ metric a b = 7
  have he : C.val r.i (atom a b) * C.val r.j (atom a b) * C.val r.k (atom a b) = 1 := by
    rw [← C.roots_norm,norm_atom,h,Int.cast_one]
  have hv := mul_pos_iff.mp (show 0 < C.val r.i (atom a b) * C.val r.j (atom a b) *
      C.val r.k (atom a b) by rw [he]; norm_num)
  obtain ⟨e1,t1,q1⟩ := pair_step a b
  obtain ⟨e2,t2,q2⟩ := pair_step b (-a-b)
  rcases hv with ⟨hij,hk⟩|⟨hij,hk⟩
  · rcases mul_pos_iff.mp hij with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact hp a b h ⟨hi,hj,hk⟩
    · simp only [C.val,atom,Int.cast_zero,zero_mul,add_zero] at hi hj hk
      have h1 : r.i < r.k := by linarith [r.bi.2,r.bk.1]
      have h2 : r.k < r.j := by linarith [r.bk.2,r.bj.1]
      rcases le_total (b:ℝ) 0 with l|l
      · linarith [mul_le_mul_of_nonpos_left h1.le l]
      · linarith [mul_le_mul_of_nonneg_left h2.le l]
  · rcases mul_neg_iff.mp hij with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [← q1,← q2]
      apply hp _ _ (t2.trans (t1.trans h))
      rw [e2,e1]
      exact pair_pos_1 r hi hj hk
    · rw [← q1]
      apply hp _ _ (t1.trans h)
      rw [e1]
      exact pair_pos_2 r hi hj hk

end NagellCubes
