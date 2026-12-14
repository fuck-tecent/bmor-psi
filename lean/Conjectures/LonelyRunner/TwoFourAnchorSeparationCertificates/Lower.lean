import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Mask
namespace LR
noncomputable section

def flags4 (w y : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  let n := 401 * L.length
  let u := mask4 w L
  let m := taMinimum n u
  taMark n (625 * taOnes n - taSum u 401 +
    (m 201 + m 134 + m 301 + m 321 + m 67 + m 351 + m y))

end
end LR
