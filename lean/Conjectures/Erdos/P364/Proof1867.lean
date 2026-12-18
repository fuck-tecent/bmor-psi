import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice1867.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1867 : Screened 1867 1868 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1868 : Screened 1868 1870 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1870 : Screened 1870 1871 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1871 : Screened 1871 1873 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1873 : Screened 1873 1874 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1874 : Screened 1874 1877 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1877 : Screened 1877 1878 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1878 : Screened 1878 1882 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1882 : Screened 1882 1883 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1883 : Screened 1883 1884 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1884 : Screened 1884 1886 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1886 : Screened 1886 1889 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1889 : Screened 1889 1894 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1894 : Screened 1894 1895 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1895 : Screened 1895 1897 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1897 : Screened 1897 1898 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1898 : Screened 1898 1899 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1899 : Screened 1899 1903 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1903 : Screened 1903 1904 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1904 : Screened 1904 1906 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1906 : Screened 1906 1907 :=
  screenPass (by decide +kernel)

theorem slice1867 : Screened 1867 1907 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment1867 segment1868) (Screened.join segment1870 (Screened.join segment1871 segment1873))) (Screened.join (Screened.join segment1874 segment1877) (Screened.join segment1878 (Screened.join segment1882 segment1883)))) (Screened.join (Screened.join (Screened.join segment1884 segment1886) (Screened.join segment1889 (Screened.join segment1894 segment1895))) (Screened.join (Screened.join segment1897 (Screened.join segment1898 segment1899)) (Screened.join segment1903 (Screened.join segment1904 segment1906)))))

end BealWork.Sieve
end

/- Slice1907.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1907 : Screened 1907 1909 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1909 : Screened 1909 1910 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1910 : Screened 1910 1911 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1911 : Screened 1911 1915 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1915 : Screened 1915 1918 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1918 : Screened 1918 1919 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1919 : Screened 1919 1927 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1927 : Screened 1927 1930 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1930 : Screened 1930 1931 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1931 : Screened 1931 1933 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1933 : Screened 1933 1934 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1934 : Screened 1934 1937 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1937 : Screened 1937 1938 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1938 : Screened 1938 1942 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1942 : Screened 1942 1943 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1943 : Screened 1943 1944 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1944 : Screened 1944 1946 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1946 : Screened 1946 1949 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1949 : Screened 1949 1954 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1954 : Screened 1954 1955 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1955 : Screened 1955 1956 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1956 : Screened 1956 1958 :=
  screenPass (by decide +kernel)

theorem slice1907 : Screened 1907 1958 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment1907 segment1909) (Screened.join segment1910 (Screened.join segment1911 segment1915))) (Screened.join (Screened.join segment1918 (Screened.join segment1919 segment1927)) (Screened.join segment1930 (Screened.join segment1931 segment1933)))) (Screened.join (Screened.join (Screened.join segment1934 segment1937) (Screened.join segment1938 (Screened.join segment1942 segment1943))) (Screened.join (Screened.join segment1944 (Screened.join segment1946 segment1949)) (Screened.join segment1954 (Screened.join segment1955 segment1956)))))

end BealWork.Sieve
end
