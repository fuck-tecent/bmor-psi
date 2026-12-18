import Conjectures.Erdos.P364.Subdivisions

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, check the EMW lattice enumeration by kernel reduction.
-/

namespace BealWork.Packed

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9874 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9875 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9873 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s9874 s9875

theorem s9877 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9878 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9876 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s9877 s9878

theorem s9872 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s9873 s9876

theorem s9881 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9882 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9880 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s9881 s9882

theorem s9884 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9885 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9883 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s9884 s9885

theorem s9879 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s9880 s9883

theorem s9871 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s9872 s9879

theorem s9889 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9890 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9888 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s9889 s9890

theorem s9892 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9893 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9891 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s9892 s9893

theorem s9887 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s9888 s9891

theorem s9896 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9897 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9895 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s9896 s9897

theorem s9898 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9894 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s9895 s9898

theorem s9886 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s9887 s9894

theorem s9870 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s9871 s9886

theorem s9903 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9904 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9902 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s9903 s9904

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9906 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9907 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9905 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s9906 s9907

theorem s9901 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s9902 s9905

theorem s9910 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9911 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9909 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s9910 s9911

theorem s9912 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9908 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s9909 s9912

theorem s9900 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s9901 s9908

theorem s9913 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s9899 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s9900 s9913

theorem s9869 : Chip ⟨true,1,0,1⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s9870 s9899

theorem s9919 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9920 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9918 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s9919 s9920

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9922 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9923 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9921 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s9922 s9923

theorem s9917 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s9918 s9921

theorem s9926 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9927 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9925 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s9926 s9927

theorem s9929 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9930 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9928 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s9929 s9930

theorem s9924 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s9925 s9928

theorem s9916 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s9917 s9924

theorem s9934 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9935 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9933 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s9934 s9935

theorem s9937 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9938 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9936 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s9937 s9938

theorem s9932 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s9933 s9936

theorem s9941 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9942 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9940 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s9941 s9942

theorem s9943 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9939 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s9940 s9943

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9931 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s9932 s9939

theorem s9915 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s9916 s9931

theorem s9948 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9949 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9947 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s9948 s9949

theorem s9951 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9952 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9950 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s9951 s9952

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9946 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s9947 s9950

theorem s9955 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9956 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9954 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s9955 s9956

theorem s9957 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9953 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s9954 s9957

theorem s9945 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s9946 s9953

theorem s9958 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9944 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s9945 s9958

theorem s9914 : Chip ⟨true,1,0,1⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s9915 s9944

theorem s9959 : Chip ⟨true,1,0,1⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s9960 : Chip ⟨true,1,0,1⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s9868 : Ticket.Board ⟨true,1,0,1⟩ 0 0 :=
  board_join (by decide +kernel) s9869 s9914 s9959 s9960

theorem s4770 : Chip ⟨false,3,1,4⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4771 : Chip ⟨false,3,1,4⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4769 : Chip ⟨false,3,1,4⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s4770 s4771

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4772 : Chip ⟨false,3,1,4⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4774 : Chip ⟨false,3,1,4⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4775 : Chip ⟨false,3,1,4⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4773 : Chip ⟨false,3,1,4⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s4774 s4775

theorem s4776 : Chip ⟨false,3,1,4⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4768 : Ticket.Board ⟨false,3,1,4⟩ 0 0 :=
  board_join (by decide +kernel) s4769 s4772 s4773 s4776

theorem s13236 : Column true 1 0 949 962 :=
  table_pass (by decide +kernel)

theorem s3384 : Column false 1 0 1130 1142 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3380 : Column false 1 0 1081 1093 :=
  table_pass (by decide +kernel)

theorem s13938 : Column true 2 0 393 403 :=
  table_pass (by decide +kernel)

theorem s1813 : Chip ⟨false,1,0,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1815 : Chip ⟨false,1,0,6⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1816 : Chip ⟨false,1,0,6⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1814 : Chip ⟨false,1,0,6⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s1815 s1816

theorem s1818 : Chip ⟨false,1,0,6⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1819 : Chip ⟨false,1,0,6⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1817 : Chip ⟨false,1,0,6⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s1818 s1819

theorem s1820 : Chip ⟨false,1,0,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1812 : Ticket.Board ⟨false,1,0,6⟩ 2 0 :=
  board_join (by decide +kernel) s1813 s1814 s1817 s1820

theorem s2333 : Chip ⟨false,1,0,19⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2334 : Chip ⟨false,1,0,19⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2332 : Chip ⟨false,1,0,19⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s2333 s2334

theorem s2336 : Chip ⟨false,1,0,19⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2337 : Chip ⟨false,1,0,19⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2335 : Chip ⟨false,1,0,19⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s2336 s2337

theorem s2338 : Chip ⟨false,1,0,19⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2339 : Chip ⟨false,1,0,19⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2331 : Ticket.Board ⟨false,1,0,19⟩ 0 1 :=
  board_join (by decide +kernel) s2332 s2335 s2338 s2339

theorem s17663 : Column true 10 0 18 21 :=
  table_pass (by decide +kernel)

theorem s15889 : Chip ⟨true,5,1,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15890 : Chip ⟨true,5,1,6⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15891 : Chip ⟨true,5,1,6⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15892 : Chip ⟨true,5,1,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15888 : Ticket.Board ⟨true,5,1,6⟩ 2 1 :=
  board_join (by decide +kernel) s15889 s15890 s15891 s15892

theorem s18382 : Column true 13 4 90 102 :=
  table_pass (by decide +kernel)

theorem s19237 : Column true 23 3 46 61 :=
  table_pass (by decide +kernel)

theorem s19531 : Column true 29 13 39 51 :=
  table_pass (by decide +kernel)

theorem s19066 : Column true 20 7 61 80 :=
  table_pass (by decide +kernel)

theorem s18449 : Column true 13 6 106 118 :=
  table_pass (by decide +kernel)

theorem s3351 : Column false 1 0 778 785 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15377 : Column true 3 1 77 78 :=
  table_pass (by decide +kernel)

theorem s2462 : Chip ⟨false,1,0,23⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2463 : Chip ⟨false,1,0,23⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2464 : Chip ⟨false,1,0,23⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2465 : Chip ⟨false,1,0,23⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2461 : Ticket.Board ⟨false,1,0,23⟩ 2 0 :=
  board_join (by decide +kernel) s2462 s2463 s2464 s2465

theorem s19133 : Column true 21 7 59 68 :=
  table_pass (by decide +kernel)

theorem s19557 : Column true 30 11 30 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19631 : Column true 33 5 33 42 :=
  table_pass (by decide +kernel)

theorem s16052 : Column true 5 1 42 43 :=
  table_pass (by decide +kernel)

theorem s13880 : Column true 2 0 113 115 :=
  table_pass (by decide +kernel)

theorem s19236 : Column true 23 3 38 46 :=
  table_pass (by decide +kernel)

theorem s17592 : Column true 9 4 26 27 :=
  table_pass (by decide +kernel)

theorem s19241 : Column true 23 4 37 46 :=
  table_pass (by decide +kernel)

theorem s15564 : Ticket.Board ⟨true,4,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18780 : Column true 17 2 27 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19574 : Column true 31 3 31 41 :=
  table_pass (by decide +kernel)

theorem s18276 : Column true 13 0 34 37 :=
  table_pass (by decide +kernel)

theorem s18176 : Column true 11 5 88 96 :=
  table_pass (by decide +kernel)

theorem s6762 : Column false 7 0 20 23 :=
  table_pass (by decide +kernel)

theorem s13175 : Column true 1 0 505 509 :=
  table_pass (by decide +kernel)

theorem s18985 : Column true 19 4 41 47 :=
  table_pass (by decide +kernel)

theorem s19681 : Column true 35 6 35 45 :=
  table_pass (by decide +kernel)

theorem s17703 : Column true 10 1 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15473 : Column true 3 1 328 333 :=
  table_pass (by decide +kernel)

theorem s16624 : Column true 6 2 43 45 :=
  table_pass (by decide +kernel)

theorem s7912 : Column false 11 0 89 103 :=
  table_pass (by decide +kernel)

theorem s19126 : Column true 21 7 24 27 :=
  table_pass (by decide +kernel)

theorem s7005 : Column false 7 2 30 31 :=
  table_pass (by decide +kernel)

theorem s9061 : Column false 21 3 21 43 :=
  table_pass (by decide +kernel)

theorem s8678 : Column false 16 1 77 97 :=
  table_pass (by decide +kernel)

theorem s8026 : Column false 11 3 17 20 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19427 : Column true 27 4 27 31 :=
  table_pass (by decide +kernel)

theorem s17714 : Column true 10 1 75 83 :=
  table_pass (by decide +kernel)

theorem s7892 : Column false 10 5 123 153 :=
  table_pass (by decide +kernel)

theorem s19271 : Column true 23 9 37 41 :=
  table_pass (by decide +kernel)

theorem s5064 : Chip ⟨false,3,1,10⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5065 : Chip ⟨false,3,1,10⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5066 : Chip ⟨false,3,1,10⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5067 : Chip ⟨false,3,1,10⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5063 : Ticket.Board ⟨false,3,1,10⟩ 2 2 :=
  board_join (by decide +kernel) s5064 s5065 s5066 s5067

theorem s7181 : Column false 7 3 177 188 :=
  table_pass (by decide +kernel)

theorem s18442 : Column true 13 6 50 55 :=
  table_pass (by decide +kernel)

theorem s16507 : Column true 6 1 127 133 :=
  table_pass (by decide +kernel)

theorem s12560 : Ticket.Board ⟨true,1,0,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17792 : Column true 10 3 29 31 :=
  table_pass (by decide +kernel)

theorem s8232 : Column false 13 1 13 15 :=
  table_pass (by decide +kernel)

theorem s9607 : Column false 33 13 33 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19134 : Column true 21 7 68 76 :=
  table_pass (by decide +kernel)

theorem s9693 : Column false 37 17 37 50 :=
  table_pass (by decide +kernel)

theorem s8083 : Column false 11 4 70 78 :=
  table_pass (by decide +kernel)

theorem s17762 : Column true 10 2 41 45 :=
  table_pass (by decide +kernel)

theorem s4624 : Column false 2 1 219 225 :=
  table_pass (by decide +kernel)

theorem s17600 : Column true 9 4 38 39 :=
  table_pass (by decide +kernel)

theorem s9165 : Column false 22 8 45 59 :=
  table_pass (by decide +kernel)

theorem s5712 : Column false 4 1 207 221 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14723 : Column true 3 0 299 317 :=
  table_pass (by decide +kernel)

theorem s18918 : Column true 18 7 18 21 :=
  table_pass (by decide +kernel)

theorem s8208 : Column false 12 5 71 81 :=
  table_pass (by decide +kernel)

theorem s8488 : Column false 14 4 63 75 :=
  table_pass (by decide +kernel)

theorem s18963 : Column true 19 2 27 30 :=
  table_pass (by decide +kernel)

theorem s19515 : Column true 29 8 49 56 :=
  table_pass (by decide +kernel)

theorem s8470 : Column false 14 3 35 41 :=
  table_pass (by decide +kernel)

theorem s8611 : Column false 15 4 61 66 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7897 : Column false 11 0 17 19 :=
  table_pass (by decide +kernel)

theorem s6344 : Column false 5 2 141 147 :=
  table_pass (by decide +kernel)

theorem s6307 : Column false 5 2 45 46 :=
  table_pass (by decide +kernel)

theorem s8363 : Column false 13 5 18 19 :=
  table_pass (by decide +kernel)

theorem s5445 : Column false 3 1 152 154 :=
  table_pass (by decide +kernel)

theorem s8625 : Column false 15 5 32 34 :=
  table_pass (by decide +kernel)

theorem s5721 : Column false 4 1 371 385 :=
  table_pass (by decide +kernel)

theorem s2636 : Ticket.Board ⟨false,1,0,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7400 : Column false 9 1 82 86 :=
  table_pass (by decide +kernel)

theorem s8373 : Column false 13 5 38 42 :=
  table_pass (by decide +kernel)

theorem s16258 : Column true 5 2 23 27 :=
  table_pass (by decide +kernel)

theorem s18779 : Column true 17 2 25 27 :=
  table_pass (by decide +kernel)

theorem s9622 : Column false 34 6 34 47 :=
  table_pass (by decide +kernel)

theorem s9618 : Column false 34 2 34 46 :=
  table_pass (by decide +kernel)

theorem s12598 : Ticket.Board ⟨true,1,0,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18860 : Column true 17 8 21 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6191 : Ticket.Board ⟨false,5,2,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8934 : Column false 19 3 25 28 :=
  table_pass (by decide +kernel)

theorem s19010 : Column true 19 7 19 24 :=
  table_pass (by decide +kernel)

theorem s16179 : Ticket.Board ⟨true,5,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15582 : Ticket.Board ⟨true,4,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14732 : Column true 3 0 473 494 :=
  table_pass (by decide +kernel)

theorem s8838 : Column false 18 1 29 33 :=
  table_pass (by decide +kernel)

theorem s8562 : Column false 15 2 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12630 : Ticket.Board ⟨true,1,0,61⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12677 : Ticket.Board ⟨true,1,0,70⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5458 : Column false 3 1 188 190 :=
  table_pass (by decide +kernel)

theorem s9656 : Column false 35 17 46 53 :=
  table_pass (by decide +kernel)

theorem s15429 : Column true 3 1 157 158 :=
  table_pass (by decide +kernel)

theorem s7942 : Column false 11 1 24 25 :=
  table_pass (by decide +kernel)

theorem s17517 : Ticket.Board ⟨true,9,4,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18951 : Column true 19 1 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5412 : Column false 3 1 100 101 :=
  table_pass (by decide +kernel)

theorem s16115 : Ticket.Board ⟨true,5,2,5⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6706 : Column false 6 3 211 241 :=
  table_pass (by decide +kernel)

theorem s8328 : Column false 13 4 35 38 :=
  table_pass (by decide +kernel)

theorem s17691 : Column true 10 1 12 15 :=
  table_pass (by decide +kernel)

theorem s16410 : Ticket.Board ⟨true,6,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2719 : Ticket.Board ⟨false,1,0,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15159 : Ticket.Board ⟨true,3,1,26⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8198 : Column false 12 5 31 33 :=
  table_pass (by decide +kernel)

theorem s6654 : Column false 6 2 67 69 :=
  table_pass (by decide +kernel)

theorem s19717 : Column true 37 1 37 42 :=
  table_pass (by decide +kernel)

theorem s15608 : Ticket.Board ⟨true,4,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12756 : Ticket.Board ⟨true,1,0,85⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6325 : Column false 5 2 79 81 :=
  table_pass (by decide +kernel)

theorem s2810 : Ticket.Board ⟨false,1,0,70⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2291 : Ticket.Board ⟨false,1,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15620 : Ticket.Board ⟨true,4,1,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17067 : Ticket.Board ⟨true,7,3,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3826 : Ticket.Board ⟨false,2,0,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19719 : Column true 37 3 37 42 :=
  table_pass (by decide +kernel)

theorem s18331 : Column true 13 3 15 16 :=
  table_pass (by decide +kernel)

theorem s5124 : Ticket.Board ⟨false,3,1,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7791 : Column false 10 3 12 17 :=
  table_pass (by decide +kernel)

theorem s14489 : Ticket.Board ⟨true,2,1,51⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16945 : Ticket.Board ⟨true,7,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12925 : Ticket.Board ⟨true,1,0,118⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16991 : Column true 7 2 31 33 :=
  table_pass (by decide +kernel)

theorem s5115 : Ticket.Board ⟨false,3,1,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4592 : Column false 2 1 101 103 :=
  table_pass (by decide +kernel)

theorem s6556 : Ticket.Board ⟨false,6,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16825 : Ticket.Board ⟨true,7,1,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16967 : Ticket.Board ⟨true,7,2,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4600 : Column false 2 1 119 121 :=
  table_pass (by decide +kernel)

theorem s18366 : Column true 13 4 19 21 :=
  table_pass (by decide +kernel)

theorem s17564 : Ticket.Board ⟨true,9,4,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12530 : Ticket.Board ⟨true,1,0,39⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15786 : Ticket.Board ⟨true,5,0,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6439 : Ticket.Board ⟨false,6,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16057 : Column true 5 1 50 51 :=
  table_pass (by decide +kernel)

theorem s2921 : Ticket.Board ⟨false,1,0,91⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4692 : Ticket.Board ⟨false,3,0,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7734 : Ticket.Board ⟨false,10,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15296 : Ticket.Board ⟨true,3,1,46⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16568 : Ticket.Board ⟨true,6,2,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16853 : Ticket.Board ⟨true,7,1,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16270 : Ticket.Board ⟨true,5,2,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15306 : Ticket.Board ⟨true,3,1,48⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7106 : Ticket.Board ⟨false,7,3,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4416 : Ticket.Board ⟨false,2,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6949 : Ticket.Board ⟨false,7,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7206 : Ticket.Board ⟨false,8,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16735 : Ticket.Board ⟨true,7,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15339 : Ticket.Board ⟨true,3,1,52⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16287 : Ticket.Board ⟨true,5,2,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3034 : Ticket.Board ⟨false,1,0,113⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6966 : Ticket.Board ⟨false,7,2,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5307 : Ticket.Board ⟨false,3,1,45⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6749 : Ticket.Board ⟨false,7,0,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7928 : Ticket.Board ⟨false,11,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14654 : Ticket.Board ⟨true,3,0,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3084 : Ticket.Board ⟨false,1,0,127⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17528 : Ticket.Board ⟨true,9,4,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4722 : Ticket.Board ⟨false,3,0,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5239 : Ticket.Board ⟨false,3,1,36⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8237 : Column false 13 1 22 23 :=
  table_pass (by decide +kernel)

theorem s13706 : Ticket.Board ⟨true,2,0,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5317 : Ticket.Board ⟨false,3,1,46⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18239 : Ticket.Board ⟨true,12,5,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6288 : Ticket.Board ⟨false,5,2,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12536 : Ticket.Board ⟨true,1,0,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8190 : Ticket.Board ⟨false,12,5,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5322 : Ticket.Board ⟨false,3,1,48⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7330 : Ticket.Board ⟨false,9,1,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7786 : Ticket.Board ⟨false,10,3,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15221 : Ticket.Board ⟨true,3,1,36⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14369 : Ticket.Board ⟨true,2,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18423 : Ticket.Board ⟨true,13,6,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4440 : Ticket.Board ⟨false,2,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5356 : Ticket.Board ⟨false,3,1,52⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5637 : Ticket.Board ⟨false,4,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15999 : Ticket.Board ⟨true,5,1,24⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2745 : Ticket.Board ⟨false,1,0,58⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12450 : Ticket.Board ⟨true,1,0,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2764 : Ticket.Board ⟨false,1,0,61⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9699 : Column false 38 3 38 41 :=
  table_pass (by decide +kernel)

theorem s6686 : Ticket.Board ⟨false,6,3,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8532 : Column false 14 7 113 114 :=
  table_pass (by decide +kernel)

theorem s12942 : Ticket.Board ⟨true,1,0,122⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7652 : Ticket.Board ⟨false,10,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4551 : Ticket.Board ⟨false,2,1,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8387 : Ticket.Board ⟨false,13,6,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4673 : Column false 3 0 6 7 :=
  table_pass (by decide +kernel)

theorem s6606 : Column false 6 2 24 25 :=
  table_pass (by decide +kernel)

theorem s8713 : Column false 16 8 16 100 :=
  table_pass (by decide +kernel)

theorem s9736 : Column false 40 0 40 39 :=
  table_pass (by decide +kernel)

theorem s9812 : Column false 43 12 43 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12379 : Column true 1 0 27 29 :=
  table_pass (by decide +kernel)

theorem s14734 : Column true 3 1 3 4 :=
  table_pass (by decide +kernel)

theorem s16712 : Column true 7 0 12 13 :=
  table_pass (by decide +kernel)

theorem s18895 : Column true 18 3 18 86 :=
  table_pass (by decide +kernel)

theorem s19778 : Column true 40 2 40 39 :=
  table_pass (by decide +kernel)

theorem s19854 : Column true 43 14 43 41 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
