import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistCode
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks00
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks01
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks02
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks03
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks04
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks05
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks06
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks07
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks08
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks09
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks10
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks11
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks12
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks13
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks14
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Banks15

noncomputable section
namespace Ap2PowBanksAll
open Ap2PowMomentLaw Ap2PowLogShort Ap2PowBinTransfer Ap2PowResolvedCoarse Ap2PowEdges Ap2PowAtomTuples Ap2PowHistBank Ap2PowScalarChain Ap2PowHistTile Ap2PowTilesChecked

noncomputable def bankEntry (b : ℕ) : VAll b :=
  if b < 303 then
    if b < 151 then
      if b < 75 then
        if b < 37 then
          if b < 18 then
            if b < 9 then
              if b < 4 then
                if b < 2 then
                  if b < 1 then
                    asAtAll 0 Ap2PowBanks00.bk_0 b
                  else
                    asAtAll 1 Ap2PowBanks01.bk_1 b
                else
                  if b < 3 then
                    asAtAll 2 Ap2PowBanks02.bk_2 b
                  else
                    asAtAll 3 Ap2PowBanks03.bk_3 b
              else
                if b < 6 then
                  if b < 5 then
                    asAtAll 4 Ap2PowBanks04.bk_4 b
                  else
                    asAtAll 5 Ap2PowBanks05.bk_5 b
                else
                  if b < 7 then
                    asAtAll 6 Ap2PowBanks06.bk_6 b
                  else
                    if b < 8 then
                      asAtAll 7 Ap2PowBanks07.bk_7 b
                    else
                      asAtAll 8 Ap2PowBanks08.bk_8 b
            else
              if b < 13 then
                if b < 11 then
                  if b < 10 then
                    asAtAll 9 Ap2PowBanks09.bk_9 b
                  else
                    asAtAll 10 Ap2PowBanks10.bk_10 b
                else
                  if b < 12 then
                    asAtAll 11 Ap2PowBanks11.bk_11 b
                  else
                    asAtAll 12 Ap2PowBanks12.bk_12 b
              else
                if b < 15 then
                  if b < 14 then
                    asAtAll 13 Ap2PowBanks13.bk_13 b
                  else
                    asAtAll 14 Ap2PowBanks14.bk_14 b
                else
                  if b < 16 then
                    asAtAll 15 Ap2PowBanks15.bk_15 b
                  else
                    if b < 17 then
                      asAtAll 16 Ap2PowBanks00.bk_16 b
                    else
                      asAtAll 17 Ap2PowBanks01.bk_17 b
          else
            if b < 27 then
              if b < 22 then
                if b < 20 then
                  if b < 19 then
                    asAtAll 18 Ap2PowBanks02.bk_18 b
                  else
                    asAtAll 19 Ap2PowBanks03.bk_19 b
                else
                  if b < 21 then
                    asAtAll 20 Ap2PowBanks04.bk_20 b
                  else
                    asAtAll 21 Ap2PowBanks05.bk_21 b
              else
                if b < 24 then
                  if b < 23 then
                    asAtAll 22 Ap2PowBanks06.bk_22 b
                  else
                    asAtAll 23 Ap2PowBanks07.bk_23 b
                else
                  if b < 25 then
                    asAtAll 24 Ap2PowBanks08.bk_24 b
                  else
                    if b < 26 then
                      asAtAll 25 Ap2PowBanks09.bk_25 b
                    else
                      asAtAll 26 Ap2PowBanks10.bk_26 b
            else
              if b < 32 then
                if b < 29 then
                  if b < 28 then
                    asAtAll 27 Ap2PowBanks11.bk_27 b
                  else
                    asAtAll 28 Ap2PowBanks12.bk_28 b
                else
                  if b < 30 then
                    asAtAll 29 Ap2PowBanks13.bk_29 b
                  else
                    if b < 31 then
                      asAtAll 30 Ap2PowBanks14.bk_30 b
                    else
                      asAtAll 31 Ap2PowBanks15.bk_31 b
              else
                if b < 34 then
                  if b < 33 then
                    asAtAll 32 Ap2PowBanks00.bk_32 b
                  else
                    asAtAll 33 Ap2PowBanks01.bk_33 b
                else
                  if b < 35 then
                    asAtAll 34 Ap2PowBanks02.bk_34 b
                  else
                    if b < 36 then
                      asAtAll 35 Ap2PowBanks03.bk_35 b
                    else
                      asAtAll 36 Ap2PowBanks04.bk_36 b
        else
          if b < 56 then
            if b < 46 then
              if b < 41 then
                if b < 39 then
                  if b < 38 then
                    asAtAll 37 Ap2PowBanks05.bk_37 b
                  else
                    asAtAll 38 Ap2PowBanks06.bk_38 b
                else
                  if b < 40 then
                    asAtAll 39 Ap2PowBanks07.bk_39 b
                  else
                    asAtAll 40 Ap2PowBanks08.bk_40 b
              else
                if b < 43 then
                  if b < 42 then
                    asAtAll 41 Ap2PowBanks09.bk_41 b
                  else
                    asAtAll 42 Ap2PowBanks10.bk_42 b
                else
                  if b < 44 then
                    asAtAll 43 Ap2PowBanks11.bk_43 b
                  else
                    if b < 45 then
                      asAtAll 44 Ap2PowBanks12.bk_44 b
                    else
                      asAtAll 45 Ap2PowBanks13.bk_45 b
            else
              if b < 51 then
                if b < 48 then
                  if b < 47 then
                    asAtAll 46 Ap2PowBanks14.bk_46 b
                  else
                    asAtAll 47 Ap2PowBanks15.bk_47 b
                else
                  if b < 49 then
                    asAtAll 48 Ap2PowBanks00.bk_48 b
                  else
                    if b < 50 then
                      asAtAll 49 Ap2PowBanks01.bk_49 b
                    else
                      asAtAll 50 Ap2PowBanks02.bk_50 b
              else
                if b < 53 then
                  if b < 52 then
                    asAtAll 51 Ap2PowBanks03.bk_51 b
                  else
                    asAtAll 52 Ap2PowBanks04.bk_52 b
                else
                  if b < 54 then
                    asAtAll 53 Ap2PowBanks05.bk_53 b
                  else
                    if b < 55 then
                      asAtAll 54 Ap2PowBanks06.bk_54 b
                    else
                      asAtAll 55 Ap2PowBanks07.bk_55 b
          else
            if b < 65 then
              if b < 60 then
                if b < 58 then
                  if b < 57 then
                    asAtAll 56 Ap2PowBanks08.bk_56 b
                  else
                    asAtAll 57 Ap2PowBanks09.bk_57 b
                else
                  if b < 59 then
                    asAtAll 58 Ap2PowBanks10.bk_58 b
                  else
                    asAtAll 59 Ap2PowBanks11.bk_59 b
              else
                if b < 62 then
                  if b < 61 then
                    asAtAll 60 Ap2PowBanks12.bk_60 b
                  else
                    asAtAll 61 Ap2PowBanks13.bk_61 b
                else
                  if b < 63 then
                    asAtAll 62 Ap2PowBanks14.bk_62 b
                  else
                    if b < 64 then
                      asAtAll 63 Ap2PowBanks15.bk_63 b
                    else
                      asAtAll 64 Ap2PowBanks00.bk_64 b
            else
              if b < 70 then
                if b < 67 then
                  if b < 66 then
                    asAtAll 65 Ap2PowBanks01.bk_65 b
                  else
                    asAtAll 66 Ap2PowBanks02.bk_66 b
                else
                  if b < 68 then
                    asAtAll 67 Ap2PowBanks03.bk_67 b
                  else
                    if b < 69 then
                      asAtAll 68 Ap2PowBanks04.bk_68 b
                    else
                      asAtAll 69 Ap2PowBanks05.bk_69 b
              else
                if b < 72 then
                  if b < 71 then
                    asAtAll 70 Ap2PowBanks06.bk_70 b
                  else
                    asAtAll 71 Ap2PowBanks07.bk_71 b
                else
                  if b < 73 then
                    asAtAll 72 Ap2PowBanks08.bk_72 b
                  else
                    if b < 74 then
                      asAtAll 73 Ap2PowBanks09.bk_73 b
                    else
                      asAtAll 74 Ap2PowBanks10.bk_74 b
      else
        if b < 113 then
          if b < 94 then
            if b < 84 then
              if b < 79 then
                if b < 77 then
                  if b < 76 then
                    asAtAll 75 Ap2PowBanks11.bk_75 b
                  else
                    asAtAll 76 Ap2PowBanks12.bk_76 b
                else
                  if b < 78 then
                    asAtAll 77 Ap2PowBanks13.bk_77 b
                  else
                    asAtAll 78 Ap2PowBanks14.bk_78 b
              else
                if b < 81 then
                  if b < 80 then
                    asAtAll 79 Ap2PowBanks15.bk_79 b
                  else
                    asAtAll 80 Ap2PowBanks00.bk_80 b
                else
                  if b < 82 then
                    asAtAll 81 Ap2PowBanks01.bk_81 b
                  else
                    if b < 83 then
                      asAtAll 82 Ap2PowBanks02.bk_82 b
                    else
                      asAtAll 83 Ap2PowBanks03.bk_83 b
            else
              if b < 89 then
                if b < 86 then
                  if b < 85 then
                    asAtAll 84 Ap2PowBanks04.bk_84 b
                  else
                    asAtAll 85 Ap2PowBanks05.bk_85 b
                else
                  if b < 87 then
                    asAtAll 86 Ap2PowBanks06.bk_86 b
                  else
                    if b < 88 then
                      asAtAll 87 Ap2PowBanks07.bk_87 b
                    else
                      asAtAll 88 Ap2PowBanks08.bk_88 b
              else
                if b < 91 then
                  if b < 90 then
                    asAtAll 89 Ap2PowBanks09.bk_89 b
                  else
                    asAtAll 90 Ap2PowBanks10.bk_90 b
                else
                  if b < 92 then
                    asAtAll 91 Ap2PowBanks11.bk_91 b
                  else
                    if b < 93 then
                      asAtAll 92 Ap2PowBanks12.bk_92 b
                    else
                      asAtAll 93 Ap2PowBanks13.bk_93 b
          else
            if b < 103 then
              if b < 98 then
                if b < 96 then
                  if b < 95 then
                    asAtAll 94 Ap2PowBanks14.bk_94 b
                  else
                    asAtAll 95 Ap2PowBanks15.bk_95 b
                else
                  if b < 97 then
                    asAtAll 96 Ap2PowBanks00.bk_96 b
                  else
                    asAtAll 97 Ap2PowBanks01.bk_97 b
              else
                if b < 100 then
                  if b < 99 then
                    asAtAll 98 Ap2PowBanks02.bk_98 b
                  else
                    asAtAll 99 Ap2PowBanks03.bk_99 b
                else
                  if b < 101 then
                    asAtAll 100 Ap2PowBanks04.bk_100 b
                  else
                    if b < 102 then
                      asAtAll 101 Ap2PowBanks05.bk_101 b
                    else
                      asAtAll 102 Ap2PowBanks06.bk_102 b
            else
              if b < 108 then
                if b < 105 then
                  if b < 104 then
                    asAtAll 103 Ap2PowBanks07.bk_103 b
                  else
                    asAtAll 104 Ap2PowBanks08.bk_104 b
                else
                  if b < 106 then
                    asAtAll 105 Ap2PowBanks09.bk_105 b
                  else
                    if b < 107 then
                      asAtAll 106 Ap2PowBanks10.bk_106 b
                    else
                      asAtAll 107 Ap2PowBanks11.bk_107 b
              else
                if b < 110 then
                  if b < 109 then
                    asAtAll 108 Ap2PowBanks12.bk_108 b
                  else
                    asAtAll 109 Ap2PowBanks13.bk_109 b
                else
                  if b < 111 then
                    asAtAll 110 Ap2PowBanks14.bk_110 b
                  else
                    if b < 112 then
                      asAtAll 111 Ap2PowBanks15.bk_111 b
                    else
                      asAtAll 112 Ap2PowBanks00.bk_112 b
        else
          if b < 132 then
            if b < 122 then
              if b < 117 then
                if b < 115 then
                  if b < 114 then
                    asAtAll 113 Ap2PowBanks01.bk_113 b
                  else
                    asAtAll 114 Ap2PowBanks02.bk_114 b
                else
                  if b < 116 then
                    asAtAll 115 Ap2PowBanks03.bk_115 b
                  else
                    asAtAll 116 Ap2PowBanks04.bk_116 b
              else
                if b < 119 then
                  if b < 118 then
                    asAtAll 117 Ap2PowBanks05.bk_117 b
                  else
                    asAtAll 118 Ap2PowBanks06.bk_118 b
                else
                  if b < 120 then
                    asAtAll 119 Ap2PowBanks07.bk_119 b
                  else
                    if b < 121 then
                      asAtAll 120 Ap2PowBanks08.bk_120 b
                    else
                      asAtAll 121 Ap2PowBanks09.bk_121 b
            else
              if b < 127 then
                if b < 124 then
                  if b < 123 then
                    asAtAll 122 Ap2PowBanks10.bk_122 b
                  else
                    asAtAll 123 Ap2PowBanks11.bk_123 b
                else
                  if b < 125 then
                    asAtAll 124 Ap2PowBanks12.bk_124 b
                  else
                    if b < 126 then
                      asAtAll 125 Ap2PowBanks13.bk_125 b
                    else
                      asAtAll 126 Ap2PowBanks14.bk_126 b
              else
                if b < 129 then
                  if b < 128 then
                    asAtAll 127 Ap2PowBanks15.bk_127 b
                  else
                    asAtAll 128 Ap2PowBanks00.bk_128 b
                else
                  if b < 130 then
                    asAtAll 129 Ap2PowBanks01.bk_129 b
                  else
                    if b < 131 then
                      asAtAll 130 Ap2PowBanks02.bk_130 b
                    else
                      asAtAll 131 Ap2PowBanks03.bk_131 b
          else
            if b < 141 then
              if b < 136 then
                if b < 134 then
                  if b < 133 then
                    asAtAll 132 Ap2PowBanks04.bk_132 b
                  else
                    asAtAll 133 Ap2PowBanks05.bk_133 b
                else
                  if b < 135 then
                    asAtAll 134 Ap2PowBanks06.bk_134 b
                  else
                    asAtAll 135 Ap2PowBanks07.bk_135 b
              else
                if b < 138 then
                  if b < 137 then
                    asAtAll 136 Ap2PowBanks08.bk_136 b
                  else
                    asAtAll 137 Ap2PowBanks09.bk_137 b
                else
                  if b < 139 then
                    asAtAll 138 Ap2PowBanks10.bk_138 b
                  else
                    if b < 140 then
                      asAtAll 139 Ap2PowBanks11.bk_139 b
                    else
                      asAtAll 140 Ap2PowBanks12.bk_140 b
            else
              if b < 146 then
                if b < 143 then
                  if b < 142 then
                    asAtAll 141 Ap2PowBanks13.bk_141 b
                  else
                    asAtAll 142 Ap2PowBanks14.bk_142 b
                else
                  if b < 144 then
                    asAtAll 143 Ap2PowBanks15.bk_143 b
                  else
                    if b < 145 then
                      asAtAll 144 Ap2PowBanks00.bk_144 b
                    else
                      asAtAll 145 Ap2PowBanks01.bk_145 b
              else
                if b < 148 then
                  if b < 147 then
                    asAtAll 146 Ap2PowBanks02.bk_146 b
                  else
                    asAtAll 147 Ap2PowBanks03.bk_147 b
                else
                  if b < 149 then
                    asAtAll 148 Ap2PowBanks04.bk_148 b
                  else
                    if b < 150 then
                      asAtAll 149 Ap2PowBanks05.bk_149 b
                    else
                      asAtAll 150 Ap2PowBanks06.bk_150 b
    else
      if b < 227 then
        if b < 189 then
          if b < 170 then
            if b < 160 then
              if b < 155 then
                if b < 153 then
                  if b < 152 then
                    asAtAll 151 Ap2PowBanks07.bk_151 b
                  else
                    asAtAll 152 Ap2PowBanks08.bk_152 b
                else
                  if b < 154 then
                    asAtAll 153 Ap2PowBanks09.bk_153 b
                  else
                    asAtAll 154 Ap2PowBanks10.bk_154 b
              else
                if b < 157 then
                  if b < 156 then
                    asAtAll 155 Ap2PowBanks11.bk_155 b
                  else
                    asAtAll 156 Ap2PowBanks12.bk_156 b
                else
                  if b < 158 then
                    asAtAll 157 Ap2PowBanks13.bk_157 b
                  else
                    if b < 159 then
                      asAtAll 158 Ap2PowBanks14.bk_158 b
                    else
                      asAtAll 159 Ap2PowBanks15.bk_159 b
            else
              if b < 165 then
                if b < 162 then
                  if b < 161 then
                    asAtAll 160 Ap2PowBanks00.bk_160 b
                  else
                    asAtAll 161 Ap2PowBanks01.bk_161 b
                else
                  if b < 163 then
                    asAtAll 162 Ap2PowBanks02.bk_162 b
                  else
                    if b < 164 then
                      asAtAll 163 Ap2PowBanks03.bk_163 b
                    else
                      asAtAll 164 Ap2PowBanks04.bk_164 b
              else
                if b < 167 then
                  if b < 166 then
                    asAtAll 165 Ap2PowBanks05.bk_165 b
                  else
                    asAtAll 166 Ap2PowBanks06.bk_166 b
                else
                  if b < 168 then
                    asAtAll 167 Ap2PowBanks07.bk_167 b
                  else
                    if b < 169 then
                      asAtAll 168 Ap2PowBanks08.bk_168 b
                    else
                      asAtAll 169 Ap2PowBanks09.bk_169 b
          else
            if b < 179 then
              if b < 174 then
                if b < 172 then
                  if b < 171 then
                    asAtAll 170 Ap2PowBanks10.bk_170 b
                  else
                    asAtAll 171 Ap2PowBanks11.bk_171 b
                else
                  if b < 173 then
                    asAtAll 172 Ap2PowBanks12.bk_172 b
                  else
                    asAtAll 173 Ap2PowBanks13.bk_173 b
              else
                if b < 176 then
                  if b < 175 then
                    asAtAll 174 Ap2PowBanks14.bk_174 b
                  else
                    asAtAll 175 Ap2PowBanks15.bk_175 b
                else
                  if b < 177 then
                    asAtAll 176 Ap2PowBanks00.bk_176 b
                  else
                    if b < 178 then
                      asAtAll 177 Ap2PowBanks01.bk_177 b
                    else
                      asAtAll 178 Ap2PowBanks02.bk_178 b
            else
              if b < 184 then
                if b < 181 then
                  if b < 180 then
                    asAtAll 179 Ap2PowBanks03.bk_179 b
                  else
                    asAtAll 180 Ap2PowBanks04.bk_180 b
                else
                  if b < 182 then
                    asAtAll 181 Ap2PowBanks05.bk_181 b
                  else
                    if b < 183 then
                      asAtAll 182 Ap2PowBanks06.bk_182 b
                    else
                      asAtAll 183 Ap2PowBanks07.bk_183 b
              else
                if b < 186 then
                  if b < 185 then
                    asAtAll 184 Ap2PowBanks08.bk_184 b
                  else
                    asAtAll 185 Ap2PowBanks09.bk_185 b
                else
                  if b < 187 then
                    asAtAll 186 Ap2PowBanks10.bk_186 b
                  else
                    if b < 188 then
                      asAtAll 187 Ap2PowBanks11.bk_187 b
                    else
                      asAtAll 188 Ap2PowBanks12.bk_188 b
        else
          if b < 208 then
            if b < 198 then
              if b < 193 then
                if b < 191 then
                  if b < 190 then
                    asAtAll 189 Ap2PowBanks13.bk_189 b
                  else
                    asAtAll 190 Ap2PowBanks14.bk_190 b
                else
                  if b < 192 then
                    asAtAll 191 Ap2PowBanks15.bk_191 b
                  else
                    asAtAll 192 Ap2PowBanks00.bk_192 b
              else
                if b < 195 then
                  if b < 194 then
                    asAtAll 193 Ap2PowBanks01.bk_193 b
                  else
                    asAtAll 194 Ap2PowBanks02.bk_194 b
                else
                  if b < 196 then
                    asAtAll 195 Ap2PowBanks03.bk_195 b
                  else
                    if b < 197 then
                      asAtAll 196 Ap2PowBanks04.bk_196 b
                    else
                      asAtAll 197 Ap2PowBanks05.bk_197 b
            else
              if b < 203 then
                if b < 200 then
                  if b < 199 then
                    asAtAll 198 Ap2PowBanks06.bk_198 b
                  else
                    asAtAll 199 Ap2PowBanks07.bk_199 b
                else
                  if b < 201 then
                    asAtAll 200 Ap2PowBanks08.bk_200 b
                  else
                    if b < 202 then
                      asAtAll 201 Ap2PowBanks09.bk_201 b
                    else
                      asAtAll 202 Ap2PowBanks10.bk_202 b
              else
                if b < 205 then
                  if b < 204 then
                    asAtAll 203 Ap2PowBanks11.bk_203 b
                  else
                    asAtAll 204 Ap2PowBanks12.bk_204 b
                else
                  if b < 206 then
                    asAtAll 205 Ap2PowBanks13.bk_205 b
                  else
                    if b < 207 then
                      asAtAll 206 Ap2PowBanks14.bk_206 b
                    else
                      asAtAll 207 Ap2PowBanks15.bk_207 b
          else
            if b < 217 then
              if b < 212 then
                if b < 210 then
                  if b < 209 then
                    asAtAll 208 Ap2PowBanks00.bk_208 b
                  else
                    asAtAll 209 Ap2PowBanks01.bk_209 b
                else
                  if b < 211 then
                    asAtAll 210 Ap2PowBanks02.bk_210 b
                  else
                    asAtAll 211 Ap2PowBanks03.bk_211 b
              else
                if b < 214 then
                  if b < 213 then
                    asAtAll 212 Ap2PowBanks04.bk_212 b
                  else
                    asAtAll 213 Ap2PowBanks05.bk_213 b
                else
                  if b < 215 then
                    asAtAll 214 Ap2PowBanks06.bk_214 b
                  else
                    if b < 216 then
                      asAtAll 215 Ap2PowBanks07.bk_215 b
                    else
                      asAtAll 216 Ap2PowBanks08.bk_216 b
            else
              if b < 222 then
                if b < 219 then
                  if b < 218 then
                    asAtAll 217 Ap2PowBanks09.bk_217 b
                  else
                    asAtAll 218 Ap2PowBanks10.bk_218 b
                else
                  if b < 220 then
                    asAtAll 219 Ap2PowBanks11.bk_219 b
                  else
                    if b < 221 then
                      asAtAll 220 Ap2PowBanks12.bk_220 b
                    else
                      asAtAll 221 Ap2PowBanks13.bk_221 b
              else
                if b < 224 then
                  if b < 223 then
                    asAtAll 222 Ap2PowBanks14.bk_222 b
                  else
                    asAtAll 223 Ap2PowBanks15.bk_223 b
                else
                  if b < 225 then
                    asAtAll 224 Ap2PowBanks00.bk_224 b
                  else
                    if b < 226 then
                      asAtAll 225 Ap2PowBanks01.bk_225 b
                    else
                      asAtAll 226 Ap2PowBanks02.bk_226 b
      else
        if b < 265 then
          if b < 246 then
            if b < 236 then
              if b < 231 then
                if b < 229 then
                  if b < 228 then
                    asAtAll 227 Ap2PowBanks03.bk_227 b
                  else
                    asAtAll 228 Ap2PowBanks04.bk_228 b
                else
                  if b < 230 then
                    asAtAll 229 Ap2PowBanks05.bk_229 b
                  else
                    asAtAll 230 Ap2PowBanks06.bk_230 b
              else
                if b < 233 then
                  if b < 232 then
                    asAtAll 231 Ap2PowBanks07.bk_231 b
                  else
                    asAtAll 232 Ap2PowBanks08.bk_232 b
                else
                  if b < 234 then
                    asAtAll 233 Ap2PowBanks09.bk_233 b
                  else
                    if b < 235 then
                      asAtAll 234 Ap2PowBanks10.bk_234 b
                    else
                      asAtAll 235 Ap2PowBanks11.bk_235 b
            else
              if b < 241 then
                if b < 238 then
                  if b < 237 then
                    asAtAll 236 Ap2PowBanks12.bk_236 b
                  else
                    asAtAll 237 Ap2PowBanks13.bk_237 b
                else
                  if b < 239 then
                    asAtAll 238 Ap2PowBanks14.bk_238 b
                  else
                    if b < 240 then
                      asAtAll 239 Ap2PowBanks15.bk_239 b
                    else
                      asAtAll 240 Ap2PowBanks00.bk_240 b
              else
                if b < 243 then
                  if b < 242 then
                    asAtAll 241 Ap2PowBanks01.bk_241 b
                  else
                    asAtAll 242 Ap2PowBanks02.bk_242 b
                else
                  if b < 244 then
                    asAtAll 243 Ap2PowBanks03.bk_243 b
                  else
                    if b < 245 then
                      asAtAll 244 Ap2PowBanks04.bk_244 b
                    else
                      asAtAll 245 Ap2PowBanks05.bk_245 b
          else
            if b < 255 then
              if b < 250 then
                if b < 248 then
                  if b < 247 then
                    asAtAll 246 Ap2PowBanks06.bk_246 b
                  else
                    asAtAll 247 Ap2PowBanks07.bk_247 b
                else
                  if b < 249 then
                    asAtAll 248 Ap2PowBanks08.bk_248 b
                  else
                    asAtAll 249 Ap2PowBanks09.bk_249 b
              else
                if b < 252 then
                  if b < 251 then
                    asAtAll 250 Ap2PowBanks10.bk_250 b
                  else
                    asAtAll 251 Ap2PowBanks11.bk_251 b
                else
                  if b < 253 then
                    asAtAll 252 Ap2PowBanks12.bk_252 b
                  else
                    if b < 254 then
                      asAtAll 253 Ap2PowBanks13.bk_253 b
                    else
                      asAtAll 254 Ap2PowBanks14.bk_254 b
            else
              if b < 260 then
                if b < 257 then
                  if b < 256 then
                    asAtAll 255 Ap2PowBanks15.bk_255 b
                  else
                    asAtAll 256 Ap2PowBanks00.bk_256 b
                else
                  if b < 258 then
                    asAtAll 257 Ap2PowBanks01.bk_257 b
                  else
                    if b < 259 then
                      asAtAll 258 Ap2PowBanks02.bk_258 b
                    else
                      asAtAll 259 Ap2PowBanks03.bk_259 b
              else
                if b < 262 then
                  if b < 261 then
                    asAtAll 260 Ap2PowBanks04.bk_260 b
                  else
                    asAtAll 261 Ap2PowBanks05.bk_261 b
                else
                  if b < 263 then
                    asAtAll 262 Ap2PowBanks06.bk_262 b
                  else
                    if b < 264 then
                      asAtAll 263 Ap2PowBanks07.bk_263 b
                    else
                      asAtAll 264 Ap2PowBanks08.bk_264 b
        else
          if b < 284 then
            if b < 274 then
              if b < 269 then
                if b < 267 then
                  if b < 266 then
                    asAtAll 265 Ap2PowBanks09.bk_265 b
                  else
                    asAtAll 266 Ap2PowBanks10.bk_266 b
                else
                  if b < 268 then
                    asAtAll 267 Ap2PowBanks11.bk_267 b
                  else
                    asAtAll 268 Ap2PowBanks12.bk_268 b
              else
                if b < 271 then
                  if b < 270 then
                    asAtAll 269 Ap2PowBanks13.bk_269 b
                  else
                    asAtAll 270 Ap2PowBanks14.bk_270 b
                else
                  if b < 272 then
                    asAtAll 271 Ap2PowBanks15.bk_271 b
                  else
                    if b < 273 then
                      asAtAll 272 Ap2PowBanks00.bk_272 b
                    else
                      asAtAll 273 Ap2PowBanks01.bk_273 b
            else
              if b < 279 then
                if b < 276 then
                  if b < 275 then
                    asAtAll 274 Ap2PowBanks02.bk_274 b
                  else
                    asAtAll 275 Ap2PowBanks03.bk_275 b
                else
                  if b < 277 then
                    asAtAll 276 Ap2PowBanks04.bk_276 b
                  else
                    if b < 278 then
                      asAtAll 277 Ap2PowBanks05.bk_277 b
                    else
                      asAtAll 278 Ap2PowBanks06.bk_278 b
              else
                if b < 281 then
                  if b < 280 then
                    asAtAll 279 Ap2PowBanks07.bk_279 b
                  else
                    asAtAll 280 Ap2PowBanks08.bk_280 b
                else
                  if b < 282 then
                    asAtAll 281 Ap2PowBanks09.bk_281 b
                  else
                    if b < 283 then
                      asAtAll 282 Ap2PowBanks10.bk_282 b
                    else
                      asAtAll 283 Ap2PowBanks11.bk_283 b
          else
            if b < 293 then
              if b < 288 then
                if b < 286 then
                  if b < 285 then
                    asAtAll 284 Ap2PowBanks12.bk_284 b
                  else
                    asAtAll 285 Ap2PowBanks13.bk_285 b
                else
                  if b < 287 then
                    asAtAll 286 Ap2PowBanks14.bk_286 b
                  else
                    asAtAll 287 Ap2PowBanks15.bk_287 b
              else
                if b < 290 then
                  if b < 289 then
                    asAtAll 288 Ap2PowBanks00.bk_288 b
                  else
                    asAtAll 289 Ap2PowBanks01.bk_289 b
                else
                  if b < 291 then
                    asAtAll 290 Ap2PowBanks02.bk_290 b
                  else
                    if b < 292 then
                      asAtAll 291 Ap2PowBanks03.bk_291 b
                    else
                      asAtAll 292 Ap2PowBanks04.bk_292 b
            else
              if b < 298 then
                if b < 295 then
                  if b < 294 then
                    asAtAll 293 Ap2PowBanks05.bk_293 b
                  else
                    asAtAll 294 Ap2PowBanks06.bk_294 b
                else
                  if b < 296 then
                    asAtAll 295 Ap2PowBanks07.bk_295 b
                  else
                    if b < 297 then
                      asAtAll 296 Ap2PowBanks08.bk_296 b
                    else
                      asAtAll 297 Ap2PowBanks09.bk_297 b
              else
                if b < 300 then
                  if b < 299 then
                    asAtAll 298 Ap2PowBanks10.bk_298 b
                  else
                    asAtAll 299 Ap2PowBanks11.bk_299 b
                else
                  if b < 301 then
                    asAtAll 300 Ap2PowBanks12.bk_300 b
                  else
                    if b < 302 then
                      asAtAll 301 Ap2PowBanks13.bk_301 b
                    else
                      asAtAll 302 Ap2PowBanks14.bk_302 b
  else ⟨bankRowsAll (bankM b) (bankT b), rfl⟩

private theorem small_not_coprime_wheel :
    (List.range 37).all (fun v => decide (v ≤ 1 ∨ ¬ v.Coprime wheel)) = true := by
  decide

private theorem atom_ge_37 (a : Atom capB) : 37 ≤ value a := by
  by_contra hlt
  have hmem : value a ∈ List.range 37 := List.mem_range.mpr (by omega)
  have hdec := of_decide_eq_true (List.all_eq_true.mp small_not_coprime_wheel (value a) hmem)
  rcases hdec with h1 | hnc
  · exact absurd a.prop.1 (by change ¬ (1 < value a); omega)
  · exact hnc a.prop.2

private theorem lowBin37 : 15144960 ≤ logBinMax 37 := by
  have h1 : 29580 ≤ 15144960 / Ap2PowTiles.tileSize := by decide
  have h2 : 15144960 / Ap2PowTiles.tileSize < 164089 := by decide
  rw [← sieve_edge_le_index h1 h2 (by decide : 0 < 37)]
  decide +kernel

private theorem highBinCap : logBinMax capB < 84013567 := by
  have h1 : 29580 ≤ 84013567 / Ap2PowTiles.tileSize := by decide
  have h2 : 84013567 / Ap2PowTiles.tileSize < 164089 := by decide
  apply Nat.lt_of_not_ge
  intro hle
  have hedge := (sieve_edge_le_index h1 h2 (by decide : 0 < capB)).mpr hle
  exact absurd hedge (by decide +kernel)

private theorem logBinMax_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : logBinMax m ≤ logBinMax n := by
  unfold logBinMax logBin
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) (by norm_num)

theorem atom_logBin_supp (k : ℕ) (hk : k ≤ 4) :
    ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k) := by
  intro a
  have ha37 : 37 ≤ value a := atom_ge_37 a
  have haCap : value a ≤ capB := Nat.lt_succ_iff.mp a.val.isLt
  have hlo : 15144960 ≤ logBinMax (value a) := lowBin37.trans (logBinMax_mono (by decide) ha37)
  have hhi : logBinMax (value a) < 84013567 := (logBinMax_mono (value_pos a) haCap).trans_lt highBinCap
  have hdvd : 2 ^ k ∣ 4194304 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [logBin_div (Nat.two_pow_pos k) hdvd]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> (simp only [jBase]; omega)

theorem c1ChunksFromBanks_spec {k : ℕ} (hk : k ≤ 4) :
    (c1ChunksFromBanks bankEntry k).length = c1NumChunks k ∧
    (∀ c < c1NumChunks k, ((c1ChunksFromBanks bankEntry k).getD c []).length = 2 * 2 ^ k) ∧
    (∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) ∧
    (∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      ((c1ChunksFromBanks bankEntry k).getD c []).getD u 0 =
        packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
          (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) := by
  refine ⟨c1ChunksFromBanks_len bankEntry k, fun c hc => c1ChunksFromBanks_row_len bankEntry hk hc, ?_, ?_⟩
  · intro c _ u hu i _
    have hu_lt := oddResidues_lt hk hu
    have hlt := cntQ_lt_any k ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i) hk
    simpa only [cntQ, if_pos hu_lt, show Ap2PowHistTile.bound = capB from rfl,
      show (2 ^ 8 : ℕ) = 256 by decide] using hlt
  · intro c hc u hu
    rw [c1ChunksFromBanks_get bankEntry hk hc hu]
    refine Ap2PowMomentLaw.pack_congr 8 _ fun i _ => ?_
    have hu_lt := oddResidues_lt hk hu
    simp only [cntQ, if_pos hu_lt, show Ap2PowHistTile.bound = capB from rfl]
    congr 1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [c1Tile0, c1ChunkBlks, jBase, Kchunk]; ring)

end Ap2PowBanksAll
