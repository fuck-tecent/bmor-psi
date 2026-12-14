import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressure
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureCoverDefs
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridCertificate

/- TwoPressureRows -/
section

/-! Certify positive and negative tilts at each direction on the upper semicircle.
For a negative tilt reflect the row associated to the mirror direction. -/

namespace Lin2.Pressure

theorem charges_bound {i : ℕ} (hi : i < 25) {r h : ℤ} (hr : (r,h) ∈ charges i) :
    Bound (net[i]!).val ((r : ℝ) / 100) ((h : ℝ) / 100000000) := by
  rcases List.mem_cons.mp hr with h0 | hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    simpa only [Int.cast_zero, zero_div] using bound_zero (net[i]!).val
  rcases List.mem_append.mp hs with hp | hn
  · obtain ⟨w, hw, he⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Row.bound (rows_ok i w hw)
  · obtain ⟨w, hw, he⟩ := List.mem_map.mp hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hb := (Row.bound (rows_ok (24-i) w hw)).reflect
    rw [← net_mirror (24-i) (by omega), show 24 - (24 - i) = i by omega] at hb
    rw [Int.cast_neg, neg_div]
    exact hb

end Lin2.Pressure

end

/- TwoPressureCover -/
section

/-! A half-plane cover for the tilted sum. The determinant locates two
successive rays bracketing the given vector. The dot product of the two
rays bounds the loss on projection onto the better of them. -/

namespace Lin2.Pressure
open scoped ComplexConjugate
noncomputable section

private def κ : ℝ := 99785298 / 100000000

private def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private def closeDir (u v : Dir) : Prop :=
  0 < u.x * v.y - u.y * v.x ∧
    2 * 99785298 ^ 2 * (u.l * v.l) ≤
      100000000 ^ 2 * (u.x * v.x + u.y * v.y + u.l * v.l)

private instance (u v : Dir) : Decidable (closeDir u v) := by
  unfold closeDir
  infer_instance

private lemma neighbors (i : Fin 24) :
    let u := (net[i.val]!).val
    let v := (net[i.val+1]!).val
    0 < det u v ∧ 2 * κ^2 - 1 ≤ (conj u * v).re := by
  have hc : ∀ j : Fin 24, closeDir net[j.val]! net[j.val+1]! := by decide +kernel
  let u := net[i.val]!
  let v := net[i.val+1]!
  obtain ⟨ha,hb⟩ := hc i
  have hu : u.ok = true := net_ok i.val (by omega)
  have hv : v.ok = true := net_ok (i.val+1) (by omega)
  have hu' : 0 < (u.l : ℝ) := by exact_mod_cast (of_decide_eq_true hu).1
  have hv' : 0 < (v.l : ℝ) := by exact_mod_cast (of_decide_eq_true hv).1
  have ha' : 0 < (u.x : ℝ) * v.y - u.y * (v.x : ℝ) := by exact_mod_cast ha
  have hb' : 2 * 99785298 ^ 2 * ((u.l : ℝ) * v.l) ≤ 100000000 ^ 2 *
      ((u.x : ℝ) * v.x + u.y * (v.y : ℝ) + u.l * (v.l : ℝ)) := by exact_mod_cast hb
  change 0 < det u.val v.val ∧ 2 * κ^2 - 1 ≤ (conj u.val * v.val).re
  constructor
  · rw [det, Dir.val_re, Dir.val_im, Dir.val_re, Dir.val_im,
      div_mul_div_comm, div_mul_div_comm, ← sub_div]
    exact div_pos ha' (mul_pos hu' hv')
  · rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      Dir.val_re, Dir.val_im, Dir.val_re, Dir.val_im, div_mul_div_comm,
      div_mul_div_comm, ← add_div, le_div_iff₀ (mul_pos hu' hv')]
    unfold κ
    linarith only [hb']

private lemma det_proj (u v w : ℂ) :
    det w v * (conj u * w).re + det u w * (conj v * w).re =
      det u v * ‖w‖^2 := by
  simp only [det, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma det_sq (u v w : ℂ) :
    (det u v * ‖w‖)^2 =
      (det w v)^2 * ‖u‖^2 + (det u w)^2 * ‖v‖^2 +
        2 * (conj u * v).re * det w v * det u w := by
  rw [mul_pow]
  simp only [det, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sector {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : 0 < det u v) (hc : 2 * κ^2 - 1 ≤ (conj u * v).re)
    (ha : 0 ≤ det w v) (hb : 0 ≤ det u w) :
    κ * ‖w‖ ≤ (conj u * w).re ∨ κ * ‖w‖ ≤ (conj v * w).re := by
  by_cases hw : w = 0
  · simp [hw]
  have hsum : 0 < det w v + det u w := by
    by_contra! h
    have ha0 : det w v = 0 := by linarith
    have hb0 : det u w = 0 := by linarith
    have h' := det_proj u v w
    rw [ha0, hb0, zero_mul, zero_mul, zero_add] at h'
    exact (mul_pos hd (pow_pos (norm_pos_iff.mpr hw) 2)).ne h'
  have hκ : 0 ≤ κ := by norm_num [κ]
  have hκ' : 0 ≤ 1 - κ^2 := by norm_num [κ]
  have hdet : κ * (det w v + det u w) ≤ det u v * ‖w‖ := by
    apply (sq_le_sq₀ (mul_nonneg hκ hsum.le) (mul_nonneg hd.le (norm_nonneg _))).mp
    rw [det_sq, hu, hv]
    linarith only [mul_nonneg hκ' (sq_nonneg (det w v - det u w)),
      mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg ha hb)]
  apply le_max_iff.mp
  refine le_of_mul_le_mul_left ?_ hsum
  calc
    _ = κ * (det w v + det u w) * ‖w‖ := by ring
    _ ≤ det u v * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hdet (norm_nonneg _)
    _ = det w v * (conj u * w).re + det u w * (conj v * w).re := by
      rw [det_proj, sq, mul_assoc]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

private lemma crossing (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (h24 : f 24 ≤ 0) :
    ∃ i : Fin 24, 0 ≤ f i.val ∧ f (i.val + 1) ≤ 0 := by
  by_contra! h
  have hr (n : ℕ) (hn : n ≤ 24) : 0 ≤ f n := by
    induction n with
    | zero => exact h0
    | succ n ih => exact (h ⟨n, hn⟩ (ih (by omega))).le
  exact h24.not_gt (h ⟨23, by decide⟩ (hr 23 (by decide)))

private lemma upper_net (w : ℂ) (hw : 0 ≤ w.im) :
    ∃ i : Fin 25, κ * ‖w‖ ≤ (conj (net[i.val]!).val * w).re := by
  have h0 : (net[0]!).val = 1 := by
    change (Dir.mk 1 0 1).val = 1
    simp [Dir.val]
  have h24 : (net[24]!).val = -1 := by
    rw [show 24 = 24 - 0 by rfl, net_mirror 0 (by decide), h0, map_one]
  let f := fun j : ℕ => det (net[j]!).val w
  obtain ⟨i, hi, hj⟩ := crossing f
    (by unfold f; rw [h0]; simp [det, hw]) (by unfold f; rw [h24]; simp [det, hw])
  have hj' : 0 ≤ det w (net[i.val+1]!).val := by
    unfold f det at hj
    unfold det
    linarith only [hj]
  obtain ⟨hd, hc⟩ := neighbors i
  rcases sector (Dir.norm_val (net_ok i.val (by omega)))
      (Dir.norm_val (net_ok (i.val+1) (by omega))) hd hc hj' hi with h | h
  · exact ⟨⟨i.val, by omega⟩, h⟩
  · exact ⟨⟨i.val+1, by omega⟩, h⟩

private lemma full_net (w : ℂ) :
    ∃ i : Fin 25, ∃ b : Bool, let u := (net[i.val]!).val
      κ * ‖w‖ ≤ (conj (if b then conj u else u) * w).re := by
  rcases le_total 0 w.im with hp | hn
  · obtain ⟨i, hi⟩ := upper_net w hp
    exact ⟨i, false, hi⟩
  obtain ⟨i,hi⟩ := upper_net (conj w) (by rw [Complex.conj_im]; exact neg_nonneg.mpr hn)
  refine ⟨i, true, ?_⟩
  simp only [ite_true, starRingEnd_apply, star_star]
  rw [Complex.norm_conj, ← map_mul, Complex.conj_re] at hi
  exact hi

theorem tilt_cover {L : ℕ} {x s : ℝ} (hs : s ≤ ‖tilt (1/50) L x‖) :
    ∃ i : Fin 25, ∃ b : Bool, let u := net[i.val]!
      let v := if b then conj u.val else u.val
      ((99785298 / 100000000)*s + (1/50)*u.val.re)/(1+1/50) ≤ (conj v * z L x).re := by
  obtain ⟨i, b, h⟩ := full_net (tilt (1/50) L x)
  refine ⟨i,b,?_⟩
  let u := (net[i.val]!).val
  let v := if b then conj u else u
  have he : v.re = u.re := by cases b <;> simp [v]
  have hh : κ * s ≤ (conj v * tilt (1/50) L x).re :=
    (mul_le_mul_of_nonneg_left hs (by norm_num [κ] : 0 ≤ κ)).trans h
  rw [tilt, mul_sub, mul_left_comm, Complex.sub_re, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.re_ofReal_mul, mul_comm (conj v) (((1/50 : ℝ) : ℂ)),
    Complex.re_ofReal_mul, Complex.conj_re, he] at hh
  change (κ*s + (1/50)*u.re)/(1+1/50) ≤ (conj v * z L x).re
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1+1/50)]
  linarith only [hh]

end
end Lin2.Pressure

end

/- TwoPressurePolyDefs -/
section

namespace Lin2.Pressure
noncomputable section
abbrev Roots := List (ℤ × ℕ)
def rt (p : ℤ × ℕ) : ℝ := (p.1 : ℝ)/40
def logAt (ps : Roots) (y : ℝ) : ℝ :=
  (ps.map fun p => (p.2 : ℝ) * Real.log |y - rt p|).sum
def tanAt (ps : Roots) (y x : ℝ) : ℝ :=
  (ps.map fun p => (p.2 : ℝ) * (x-y)/(y-rt p)).sum
def realCost (ps : Roots) (y x : ℝ) (r h : ℤ) : ℝ :=
  logAt ps y + tanAt ps y x + 10000000 * ((h:ℝ)/100000000 - (r:ℝ)/100*x)
def RealOK (i : ℕ) (ps : Roots) (H : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ l b y : ℝ, ∃ r h : ℤ, (r,h) ∈ charges i ∧
    l ≤ x ∧ x ≤ b ∧ l < y ∧ y < b ∧ (∀ p ∈ ps, rt p ≤ l ∨ b ≤ rt p) ∧
    realCost ps y l r h ≤ 10000000*H ∧ realCost ps y b r h ≤ 10000000*H

def dsq (p : ℤ × ℕ) (y : ℝ) : ℝ := 1 + rt p ^ 2 - 2 * rt p * y
def circleCost (ps : Roots) (y x : ℝ) : ℝ :=
  (ps.map fun p => (p.2:ℝ)*Real.log (dsq p y)).sum +
  (ps.map fun p => -2*rt p * (p.2:ℝ)*(x-y)/dsq p y).sum
def CircleOK (ps : Roots) (E : ℝ) : Prop :=
  ∃ y : ℝ, -1 < y ∧ y < 1 ∧ circleCost ps y (-1) ≤ 2*10000000*E ∧
    circleCost ps y 1 ≤ 2*10000000*E
def LowerOK (ps : Roots) (D x₀ : ℝ) : Prop :=
  ∃ y : ℝ, y ≤ x₀ ∧ (∀ p ∈ ps, rt p < y) ∧ 10000000*D ≤ logAt ps y

end
end Lin2.Pressure

end

/- TwoPressureLogDefs -/
section

/-!
Directed logarithms for the pressure certificates. The lookup word contains
the 513 lower endpoints for log(j / 512), in order, at scale 100000000.
TwoPressureLogTable checks these integers via the power series for the logarithm.
-/

namespace Lin2.Pressure

namespace LogGrid

def packed : ℕ :=
  0x421a89e84055ed07ab3ba0e9743c1bafc08346131062c4460b9894c15b0e0828606d04abcae0896dfc0fabf281c53870329cca05921fc09a0ea8103a6501a6462028a4dc038fbb80414f10021345ff7f63bfd78597f7e30efe9a945fc715b3f75ab77eba4a6fd12629f9602dbf136c87df599cfb889bdf64bd53eb0c7f7d301daf9fd3d1f3344abe4dbcf7c69d42f870431f01987bdea4aa7ba2bbaf6e1aa1ecfb853d867047adad28f5516ede9da3cbd222cd7a12170f3bf8e1e6b5a73cbd7fa7948876f22c041e38dbdbc5867a787e21cf096cd9e062793bf2e4177b2e48eeffe6ddd33d23b8cf4076e6cdeed674c1da01c1bb269687619dbeebccf9dd6cc40babfcab754c0ccea30ec9d393473a588fa747d5eae893201d056cdb9f0e4573adcfae6f3911cd16ccb988c7d72dd5dce5523b5c9d33cb920392720c072e3af1b1c68c15b8b73767139c9ce20a2c1c3414fb84dc187066a38e0636adbff2e2b7e3d686f9292adebad31bca0c637797556ebd950dd10609b94af2b70e9d06de7a86db640f5b5f15f36a34c76d10cacd9b5db1b29403b6378296c38fa0d805bf5af32d7b5cb3e56b60340d653b81abcdd1b55e7ea6a8676ad49fc0da864e9b4f142669abbf8d2e9d4da4f816b48388768d00c6d131f01a1874eb4154fb67f35b2cf780dd9e128a33a69706715a96cdbc2919a99be33375d26636f4ccbfe3dd971ce2b2c7a0f65573aeca3e469939bed32576146476796c87c3f19016d431e69ce6394adcc6b82218c8d8db17552862b1d5ac4f1ead890010b10380f61cdee8c329941856e52309126e60e8f5cc15f19181d848301e4316002e8cbf927457e3de82faad425f1bc52bdc3a097a9f27af36d8e5e33880bbf298d76fbfc2ec24fe5d4a2eaba1f57573545aae4d37d5c5fb68b849d6d6fa838add78f45b741ccb6721196bf78a2d6154e5a875eab4980256842442cea8735999792b2bba2d64885b2c7324c58aa698b0dced960c9c42bfb2c357ba2ccaefbdc95d0672ab829bf56c8c00ad1869d593e5aab0972855d6200ab328f95571702a8fae654e24a0a94a475519fa6aa154e053ed3a8a75f8ad4dc8f1a99a4fc52f6eeca57254149ed44a91eb2251ff634a3829c1460c92a8a2737510694ea1905cd4226ce2825921500c8049f9b8f53e3bea27a80c54f112209da42d13a4bd92729e084e1476c9baa2f136568d26ab0ce4d167b299ad8e9325bf8262b8fc4c172b897ae4452e5c0ca5ab6744b1684695ac4912a56bb252a91b4a1482093a7959264bf624a90d1491120c91a0229223bada426d7b480c5d08f95e851e25d3a3a3ef8470632a8d88df51a0a58232052c45fe9e28b78ffd15e92b229bff544f59b6896642111c23da216f3443eb26687509d90d957f21912ca42df3b285380a90962df210aa9441d1d56831c80d052a4da08367240c2f1280fdf7900ebb89ffb6423fb289e7edc664fca70f9f729e03ea09b87cb7c48f85c411ee912a3d8d2187a90094f40b3a9e5ebfd3c7817478652b4efb3eb1dd3a333b61786763721ceb563f1d47ba73a494047405e34e6f2249cbb035392f69e71d1664e287881c2d7b53813f0c6f99a10de16569b9f20136f6cfe6d5e89cd99e7c1b0fef135d80246b20168d51fe41a7fe5d34b782c68de3d0d09a7b19ef01b33954c66698f30cc0e2b995d402327159c64502e0c77ae098ca9e8314ba586203e34c2e08498371a030242a45fb4078be3f0197a2b002efae2a5d60900b99641170d5d92dcfc8a5b09714b4e62c96771ff2ca2d6c58ae9fcb02eac95dff422b7407256500fcab6fa99547d732a4353c53edb54a6a90b94aec612910b6a5187840a1dab99414bdc27dc2964f1d6fc9d049b9379bb226a5a5e4caf6b898269712ddbae256d25a4a3d6a89340929240b9d2432a2047c75fc8e527391a2b4922f6148454d3d8895c1f9103a7d21b776242cef64845d7a10639012076c00404c7c07f56678fc269d1f33eb23dc5c087a46cb0f203171deef023b3ab50752e880e7ce341ca7c7c38ab4b4700d808dd87b81b5e6a6361773c6ae3958d32f681a12d06337f1f065b0a90c8c50318c4f2030e23d860749a8be484b1774c722e40bf05b2f4a0b3b8ff162247a2b9a93455e0968a916dc14cd6b428efa9450885e09e619f1376296263ff044b267f0939902121c798238b56845bad6088bcbf10c052820d1ca440453e87dcc8e0f61ab81e133983ac594872c8260e007b41b4f914353bb2867af3a0c9cb821886bec2fa77205c817e0b3658a15b8ae42a08ac8513ea309cd52c12e54c4245f39045e65908619c8100c8441eaaef83a784e06f32b60d2e41818eba602ef42d0581f500a4a6e813213182359a1040dee60760f600d4b66817a85202970ca0471c14076a1800bdfe6011d446017cba0017d190000000

def tab (j : ℕ) (up : Bool) : ℕ :=
  ((packed >>> (27 * (j - 512))) % 134217728) + if up && !(j == 512) then 1 else 0

def base (a d : ℕ) (up : Bool) : ℕ :=
  let n := a * 512
  let j := n / d
  let v := j * d
  let w := 100000000 * (n - v)
  tab j up + if up then (w + v - 1) / v else w / n

def two (up : Bool) : ℕ := if up then 69314719 else 69314718

def code (a d : ℕ) (up : Bool) : ℤ :=
  if d ≤ a then
    let k := (a / d).log2
    ((base a (d <<< k) up + k * two up : ℕ) : ℤ)
  else
    let k := ((d - 1) / a).log2 + 1
    Int.subNatNat (base (a <<< k) d up) (k * two (!up))

end LogGrid

def logZ (a d : ℤ) (up : Bool) : ℤ := LogGrid.code a.toNat d.toNat up

def logUp (a d : ℤ) : ℤ := logZ a d true

def logLo (a d : ℤ) : ℤ := logZ a d false

end Lin2.Pressure

end

/- TwoPressureRowsCert -/
section

/-! Directed integer tangent bounds for the polynomial detectors. Adapted from
the exact checks in pointwise's round 43 checker.py. A chain of adjacent
intervals covers the real line segment. A single tangent covers the circle. -/

namespace Lin2.Pressure.Rows

def up (a d : ℤ) : ℤ := if 0 < d then -((-a) / d) else -(a / (-d))

def root (p : ℤ × ℕ) : ℤ := p.1 * 2500000

def logI (ps : Roots) (y : ℤ) : ℤ :=
  (ps.map fun p => (p.2 : ℤ) * logUp |y - root p| S).sum

def lowerI (ps : Roots) (y : ℤ) : ℤ :=
  (ps.map fun p => (p.2 : ℤ) * logLo (y - root p) S).sum

def tanI (ps : Roots) (y x : ℤ) : ℤ :=
  (ps.map fun p => up (S * (p.2 : ℤ) * (x-y)) (y-root p)).sum

def realI (ps : Roots) (y x r h : ℤ) : ℤ :=
  logI ps y + tanI ps y x + (10000000*h - 100000*r*x)

def distI (p : ℤ × ℕ) (y : ℤ) : ℤ :=
  S*S + root p * root p - 2 * root p * y

def circleI (ps : Roots) (y x : ℤ) : ℤ :=
  (ps.map fun p => (p.2 : ℤ) * logUp (distI p y) (S*S)).sum +
  (ps.map fun p => up (-2 * root p * S * (p.2 : ℤ) * (x-y)) (distI p y)).sum

structure Gap where
  b : ℤ
  y : ℤ
  r : ℤ
  h : ℤ

def Gap.check (i : ℕ) (ps : Roots) (H l : ℤ) (g : Gap) : Bool :=
  decide ((g.r,g.h) ∈ charges i) &&
  decide (l < g.y ∧ g.y < g.b) &&
  ps.all (fun p => decide (root p ≤ l ∨ g.b ≤ root p)) &&
  decide (realI ps g.y l g.r g.h ≤ H) &&
  decide (realI ps g.y g.b g.r g.h ≤ H)

def chain (i : ℕ) (ps : Roots) (H : ℤ) (l : ℤ) : List Gap → Bool
  | [] => decide (S ≤ l)
  | g :: gs => g.check i ps H l && chain i ps H g.b gs

def arc (ps : Roots) (y E : ℤ) : Bool :=
  decide (-S < y ∧ y < S) &&
  ps.all (fun p => decide (0 < distI p y)) &&
  decide (circleI ps y (-S) ≤ 2 * E) && decide (circleI ps y S ≤ 2 * E)

def abscissa (u : Dir) (R : ℕ) : ℤ :=
  (100 * (R : ℤ) * 99785298 * u.l + 2 * u.x * S * 10000) / (102 * 10000 * u.l)

def level (i : ℕ) (ps : Roots) (H E : ℤ) (t : ℕ × ℕ) : Bool :=
  let y := abscissa (net[i]!) t.2
  let D := lowerI ps y
  ps.all (fun p => decide (root p < y)) &&
    decide ((t.1 : ℤ) * 10000000 * logUp 2 1 + 240 * 4000000000 ≤ 240 * (D-H)) &&
    decide (E - D + 4000000000 ≤ D-H)

structure Witness where
  ps : Roots
  H : ℤ
  E : ℤ
  y : ℤ
  gaps : List Gap
  levels : List (ℕ × ℕ)

def Witness.check (i : ℕ) (w : Witness) : Bool :=
  decide ((w.ps.map Prod.snd).sum ≤ 30000000) &&
  chain i w.ps w.H (-S) w.gaps && arc w.ps w.y w.E &&
  w.levels.all (level i w.ps w.H w.E)

def covered (ws : List Witness) : Bool :=
  Grid.angles.all fun t => ws.any fun w => decide (t ∈ w.levels)

end Lin2.Pressure.Rows

end
