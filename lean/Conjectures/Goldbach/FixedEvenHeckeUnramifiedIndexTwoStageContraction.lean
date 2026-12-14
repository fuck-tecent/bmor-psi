import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace Unramified

def Relation (L : ℕ → ℂ) (d : ℕ) := ∀ i j : ℕ, 0 < i → 0 < j →
      L i * L j = ∑ w ∈ (Nat.gcd i j).divisors.filter (fun w : ℕ => Nat.Coprime w d),
        L (i*j / (w^2))

variable {L : ℕ → ℂ} {d A : ℕ}

theorem invert (hA : 0 < A) (hc : A.Coprime d) (hL : Relation L d) (m : ℕ) (hm : 0 < m) :
    L (A*m) = ∑ z ∈ (Nat.gcd A m).divisors,
        (ArithmeticFunction.moebius z : ℂ) * L (A/z) * L (m/z) := by
  let G := Nat.gcd A m
  let X := A/G
  let Y := m/G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hA
  have hga : G ∣ A := Nat.gcd_dvd_left _ _
  have hgm : G ∣ m := Nat.gcd_dvd_right _ _
  have ha : X*G=A := Nat.div_mul_cancel hga
  have hb : Y*G=m := Nat.div_mul_cancel hgm
  have hx : 0 < X := Nat.div_pos (Nat.le_of_dvd hA hga) hG
  have hy : 0 < Y := Nat.div_pos (Nat.le_of_dvd hm hgm) hG
  have he : Nat.gcd X Y = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hA
  let f := fun n : ℕ => L (X*n*(Y*n))
  let g := fun n : ℕ => L (X*n)*L (Y*n)
  have hh (n : ℕ) (hn : 0 < n) (hd : n ∣ G) : (∑ i ∈ n.divisors, f i) = g n := by
    have he' : Nat.gcd (X*n) (Y*n) = n := by rw [Nat.gcd_mul_right,he]; simp
    have hf : n.divisors.filter (fun w => Nat.Coprime w d) = n.divisors :=
      filter_eq_self.mpr fun w hw =>
        hc.coprime_dvd_left ((Nat.dvd_of_mem_divisors hw).trans (hd.trans hga))
    unfold g; rw [hL _ _ (Nat.mul_pos hx hn) (Nat.mul_pos hy hn),he',hf,←Nat.sum_div_divisors n f]
    apply sum_congr rfl
    intro w hw
    have hw' := Nat.pos_of_mem_divisors hw
    have hw'' := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hw)
    have hh' : X*(n/w)*(Y*(n/w)) * w^2 = X*n*(Y*n) := by
      calc
        _ = X*(n/w*w)*(Y*(n/w*w)) := by ring
        _ = _ := by rw [hw'']
    unfold f; rw [←hh',Nat.mul_div_cancel _ (by positivity)]
  have hs := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f:=f) (g:=g)
    {n | n ∣ G} (fun _ _ h1 h2 => h1.trans h2)).mp hh G hG (dvd_refl _)
  rw [Nat.sum_divisorsAntidiagonal (fun z n => (ArithmeticFunction.moebius z:ℂ)*g n)] at hs
  have hf : f G = L (A*m) := by unfold f; rw [ha,hb]
  rw [←hf,←hs]
  apply sum_congr rfl
  intro z hz
  have hz' := Nat.dvd_of_mem_divisors hz
  have h1 : X*(G/z) = A/z := by rw [←Nat.mul_div_assoc _ hz',ha]
  have h2 : Y*(G/z) = m/z := by rw [←Nat.mul_div_assoc _ hz',hb]
  unfold g; rw [h1,h2,mul_assoc]

theorem multiples {z U : ℕ} (hz : 0 < z) (f : ℕ → ℂ) :
    ∑ m ∈ (Icc 1 U).filter (fun m => z ∣ m), f m =
       ∑ l ∈ Icc 1 (U/z), f (z*l) := by
  symm
  apply sum_bij (fun l _ => z*l)
  · intro l hl
    obtain ⟨hp,hq⟩ := mem_Icc.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hz hp, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hz).mp hq⟩,dvd_mul_right _ _⟩
  · intro _ _ _ _ he
    exact Nat.eq_of_mul_eq_mul_left hz he
  · intro m hm
    obtain ⟨hm,hz'⟩ := mem_filter.mp hm
    obtain ⟨hp,hq⟩ := mem_Icc.mp hm
    exact ⟨m/z,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hz') hz,
      Nat.div_le_div_right hq⟩,Nat.mul_div_cancel' hz'⟩
  · intros; rfl

def D (d : ℕ) (α β : ℕ → ℂ) (M N h : ℕ) :=
      ∑ l ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 N,
        ∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), α l * β v

theorem fiber (hL : Relation L d) {M N l v : ℕ} (hl : l ∈ Icc 1 M)
    (hv : v ∈ Icc 1 N) (c : ℂ) :
    c*L l*L v =
    ∑ h ∈ Icc 1 (M*N), (∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), c) * L h := by
  obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  let W := (Nat.gcd l v).divisors.filter (fun w => Nat.Coprime w d)
  have e (h : ℕ) : (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2) = W.filter (fun w => l*v=h*w^2) := by
    unfold W;rw [filter_filter]
  rw [mul_assoc,hL l v hl1 hv1,mul_sum]
  simp_rw [e,sum_filter,sum_mul]
  rw [←sum_filter,sum_comm]
  apply sum_congr rfl
  intro w hw
  have hwd := Nat.dvd_of_mem_divisors (mem_filter.mp hw).1
  have hw0 := Nat.pos_of_mem_divisors (mem_filter.mp hw).1
  have hw2 : 0 < w^2 := by positivity
  have hd : w^2 ∣ l*v := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.dvd_gcd_iff.mp hwd).1
      (Nat.dvd_gcd_iff.mp hwd).2
  have hm : l*v/w^2 ∈ Icc 1 (M*N) := mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hl1 hv1) hd) hw2,
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul hl2 hv2)⟩
  rw [sum_eq_single_of_mem _ hm]
  · rw [ite_eq_left (Nat.div_mul_cancel hd).symm]
  · intro h _ hn
    have he : l*v ≠ h*w^2 := fun he => hn (by rw [he,Nat.mul_div_cancel _ hw2])
    rw [ite_eq_right he,zero_mul]

theorem contraction (hL : Relation L d) (α β : ℕ → ℂ) (M N : ℕ) :
    (∑ l ∈ Icc 1 M, ∑ v ∈ Icc 1 N, α l * β v * L l * L v) =
      ∑ h ∈ Icc 1 (M*N), D d α β M N h * L h := by
  unfold D
  simp_rw [sum_mul]
  rw [sum_comm (s:=Icc 1 (M*N))]
  apply sum_congr rfl
  intro l hl
  rw [sum_comm (s:=Icc 1 (M*N))]
  apply sum_congr rfl
  intro v hv
  simpa only [sum_mul] using fiber hL hl hv (α l * β v)

theorem transpose (hA : 0 < A) (U : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ m ∈ Icc 1 U, ∑ z ∈ (Nat.gcd A m).divisors, f m z) =
    ∑ z ∈ A.divisors, ∑ l ∈ Icc 1 (U/z), f (z*l) z := by
  have he (m : ℕ) : (Nat.gcd A m).divisors =
      A.divisors.filter (fun z => z ∣ m) := by
    ext z
    rw [Nat.mem_divisors,mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,hA.ne'⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,(Nat.gcd_pos_of_pos_left m hA).ne'⟩⟩
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  exact multiples (Nat.pos_of_mem_divisors hz) (fun m => f m z)

theorem combine (hA : 0 < A) (hc : A.Coprime d) (hL : Relation L d)
    (a b : ℕ → ℂ) (U V : ℕ) :
    (∑ m ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V, a m * b v * L (A*m) * L v) =
      ∑ z ∈ A.divisors, (ArithmeticFunction.moebius z : ℂ) * L (A/z) *
        ∑ h ∈ Finset.Icc 1 (U/z*V), D d (fun l => a (z*l)) b (U/z) V h * L h := by
  let f := fun m z : ℕ => (ArithmeticFunction.moebius z : ℂ) * L (A/z) *
    ∑ v ∈ Icc 1 V, a m * b v * L (m/z) * L v
  refine Eq.trans ?_ ((transpose hA U f).trans ?_)
  · apply sum_congr rfl
    intro m hm
    simp_rw [invert hA hc hL m (mem_Icc.mp hm).1,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    unfold f
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  · apply sum_congr rfl
    intro z hz
    rw [←contraction hL]
    have hpos := Nat.pos_of_mem_divisors hz
    simp only [f,Nat.mul_div_cancel_left _ hpos,mul_sum]

end Unramified
end

theorem Conjectures.Goldbach.FixedEvenHeckeUnramifiedIndexTwoStageContraction : (by
  classical
  exact ∀ (d A U V : ℕ) (L a b : ℕ → ℂ),
    0 < d → 0 < A → Nat.Coprime A d →
    (∀ i j : ℕ, 0 < i → 0 < j →
      L i * L j = ∑ w ∈ (Nat.gcd i j).divisors.filter (fun w : ℕ => Nat.Coprime w d),
        L (i*j / (w^2))) →
    let D := fun (α β : ℕ → ℂ) (M N h : ℕ) =>
      ∑ l ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 N,
        ∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), α l * β v
    (∀ m : ℕ, 0 < m →
      L (A*m) = ∑ z ∈ (Nat.gcd A m).divisors,
        (ArithmeticFunction.moebius z : ℂ) * L (A/z) * L (m/z)) ∧
    (∑ m ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V, a m * b v * L (A*m) * L v) =
      ∑ z ∈ A.divisors, (ArithmeticFunction.moebius z : ℂ) * L (A/z) *
        ∑ h ∈ Finset.Icc 1 (U/z*V), D (fun l => a (z*l)) b (U/z) V h * L h) := by
  classical
  intro d A U V L a b _ hA hc hL D
  exact ⟨Unramified.invert hA hc hL,Unramified.combine hA hc hL a b U V⟩
