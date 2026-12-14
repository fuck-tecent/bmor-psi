import Mathlib

open Finset

namespace EIDLocalSeparated

variable {M : Type*} [AddCommGroup M]

private def close (T : Module.End ℤ M) : Prop :=
  ∀ x, ∃ y, T x = x + (3 : ℕ) • y

private lemma close_pow {T : Module.End ℤ M} (h : close T) (n : ℕ) : close (T^n) := by
  intro x
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,one_apply_eq_self,smul_zero,add_zero]⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := h ((T^n) x)
    exact ⟨u+v,by rw [pow_succ',mul_apply_eq_comp,hv,hu,smul_add,add_assoc]⟩

private lemma sum_close {T : Module.End ℤ M} (h : close T) (n : ℕ) (x : M) :
    ∃ y, (∑ j ∈ range n, T^j) x = n • x + (3 : ℕ) • y := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := close_pow h n x
    refine ⟨u + v,?_⟩
    rw [sum_range_succ,LinearMap.add_apply,hu,hv,smul_add,add_smul,one_smul]
    abel

private lemma zero_of_step (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y, x = (3^n : ℕ) • y) → x = 0)
    (A : Module.End ℤ M) (step : ∀ v, A v = 0 → ∃ y, v = (3 : ℕ) • y) :
    ∀ v, A v = 0 → v = 0 := by
  intro v hv
  apply sep
  intro n
  suffices ∃ y, A y = 0 ∧ v = (3^n : ℕ) • y by
    obtain ⟨y,_,hy⟩ := this
    exact ⟨y,hy⟩
  induction n with
  | zero => exact ⟨v,hv,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,hv'⟩ := ih
    obtain ⟨z,hz⟩ := step y hy
    rw [hz,map_nsmul] at hy
    exact ⟨z,cancel _ hy,by rw [hv',hz,pow_succ,mul_smul]⟩

private lemma geom_kill (T : Module.End ℤ M) (m : ℕ) (x : M) (hx : (T^m) x = x) :
    (∑ j ∈ range m, T^j) (T x - x) = 0 := by
  have h := congrArg (fun A : Module.End ℤ M => A x) (geom_sum_mul T m)
  simpa only [mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,hx,sub_self] using h

private lemma step_three {T : Module.End ℤ M} (h : close T)
    (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (v : M) (hv : (∑ j ∈ range 3, T^j) v = 0) : ∃ y, v = (3 : ℕ) • y := by
  obtain ⟨a,ha⟩ := h v
  obtain ⟨b,hb⟩ := h a
  have he : v + T v + T (T v) = 0 := by
    simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,pow_two,
      LinearMap.zero_apply,LinearMap.add_apply,one_apply_eq_self,mul_apply_eq_comp,
      zero_add] using hv
  have hh : v + (3 : ℕ) • (a+b) = 0 := by
    apply cancel
    calc
      _ = v + T v + T (T v) := by rw [ha,map_add,map_nsmul,ha,hb]; abel
      _ = 0 := he
  exact ⟨-(a+b),by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hh⟩

private lemma step_unit {T : Module.End ℤ M} (h : close T)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (v : M) (hv : (∑ j ∈ range m, T^j) v = 0) : ∃ y, v = (3 : ℕ) • y := by
  obtain ⟨a,ha⟩ := sum_close h m v
  have he : m = 3 * (m / 3) + 1 ∨ m = 3 * (m / 3) + 2 := by omega
  rw [ha] at hv
  rcases he with h1|h2
  · rw [h1,add_smul,mul_smul,one_smul] at hv
    refine ⟨-((m / 3) • v + a),?_⟩
    calc
      v = v - ((3 : ℕ) • ((m / 3) • v) + v + (3 : ℕ) • a) := by rw [hv,sub_zero]
      _ = _ := by abel
  · rw [h2,add_smul,mul_smul] at hv
    refine ⟨v + (m / 3) • v + a,?_⟩
    calc
      v = v + ((3 : ℕ) • ((m / 3) • v) + (2 : ℕ) • v + (3 : ℕ) • a) := by
        rw [hv,add_zero]
      _ = _ := by abel

lemma periodic (T : Module.End ℤ M) (h : ∀ x, ∃ y, T x = x + (3 : ℕ) • y)
    (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y, x = (3^n : ℕ) • y) → x = 0)
    (x : M) (m : ℕ) (hm : 0 < m) (hx : (T^m) x = x) : T x = x := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hd : 3 ∣ m
    · obtain ⟨k,rfl⟩ := hd
      have hk : ((T^k)^3) x = x := by rw [← pow_mul,Nat.mul_comm k]; exact hx
      have hk' : (T^k) x = x := sub_eq_zero.mp
        (zero_of_step cancel sep _ (step_three (close_pow h k) cancel) _ (geom_kill _ 3 _ hk))
      exact ih k (by omega) (by omega) hk'
    · exact sub_eq_zero.mp
        (zero_of_step cancel sep _ (step_unit (T := T) h m hd) _ (geom_kill _ m _ hx))

end EIDLocalSeparated

namespace EIDLocalSeparated

lemma sequence_constant {M : Type*} [AddCommGroup M] {ι : Type*} (z : ι → ℕ → M)
    (dz : ∀ i, ∃ j, ∀ n : ℕ, z i (n+1) = z i n + (3 : ℕ) • z j n)
    (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y, x = (3^n : ℕ) • y) → x = 0)
    (i : ι) (m : ℕ) (hm : 0 < m) (hp : ∀ n : ℕ, z i (n+m) = z i n) :
    z i 1 = z i 0 := by
  let S := Submodule.span ℤ (Set.range z)
  have step (v : ℕ → M) (hv : v ∈ S) :
      ∃ w ∈ S, ∀ n, v (n+1) = v n + (3 : ℕ) • w n := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,rfl⟩ := hv
      obtain ⟨b,hb⟩ := dz a
      exact ⟨z b,Submodule.subset_span (Set.mem_range_self b),hb⟩
    | zero => exact ⟨0,S.zero_mem,fun n => by simp⟩
    | add v w _ _ ihv ihw =>
      obtain ⟨a,ha,ea⟩ := ihv
      obtain ⟨b,hb,eb⟩ := ihw
      refine ⟨a+b,S.add_mem ha hb,fun n => ?_⟩
      simp only [Pi.add_apply,ea n,eb n,smul_add]
      abel
    | smul c v _ ih =>
      obtain ⟨a,ha,ea⟩ := ih
      refine ⟨c • a,S.smul_mem c ha,fun n => ?_⟩
      simp only [Pi.smul_apply,ea n,smul_add,smul_comm c (3 : ℕ)]
  have hshift (v : S) : (fun n => v.1 (n+1)) ∈ S := by
    obtain ⟨w,hw,he⟩ := step _ v.2
    have hfun : (fun n => v.1 (n+1)) = v.1 + (3 : ℕ) • w := funext he
    rw [hfun]
    exact S.add_mem v.2 (S.toAddSubmonoid.nsmul_mem hw 3)
  let T : Module.End ℤ S :=
    { toFun := fun v => ⟨fun n => v.1 (n+1),hshift v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT (v : S) : ∃ w, T v = v + (3 : ℕ) • w := by
    obtain ⟨w,hw,he⟩ := step _ v.2
    exact ⟨⟨w,hw⟩,Subtype.ext (funext he)⟩
  have hc (v : S) (hv : (3 : ℕ) • v = 0) : v = 0 := by
    apply Subtype.ext
    exact funext fun n => cancel (v.1 n) (congrArg (fun a : S => a.1 n) hv)
  have hs (v : S) (hv : ∀ k : ℕ, ∃ w, v = (3^k : ℕ) • w) : v = 0 := by
    apply Subtype.ext
    refine funext fun n => sep (v.1 n) fun k => ?_
    obtain ⟨w,hw⟩ := hv k
    exact ⟨w.1 n,congrArg (fun a : S => a.1 n) hw⟩
  let v : S := ⟨z i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hiter (k n : ℕ) : ((T^k) v).1 n = z i (n+k) := by
    induction k generalizing n with
    | zero => rw [pow_zero,one_apply_eq_self,Nat.add_zero]
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change ((T^k) v).1 (n+1) = _
      rw [ih,show n+1+k = n+k.succ by omega]
  have hv : (T^m) v = v := by
    exact Subtype.ext (funext fun n => (hiter m n).trans (hp n))
  exact congrArg (fun a : S => a.1 0) (periodic T hT hc hs v m hm hv)

end EIDLocalSeparated
