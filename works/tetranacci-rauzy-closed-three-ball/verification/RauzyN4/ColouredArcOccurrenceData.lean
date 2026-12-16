import RauzyN4.CommonPointClassification

/-! Positive original parent bindings, not guessed overlap exclusions. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.OccurrenceData
open Data
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
abbrev ParentId := Fin 38
abbrev OccurrenceId := Fin 204
def parentId : ParentId → StateId := ![0,1,2,3,4,5,6,8,9,10,12,13,15,16,17,19,21,22,23,26,27,28,30,31,33,34,35,37,38,40,42,44,45,46,47,50,51,53]
def parent : OccurrenceId → ParentId := ![0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5,5,6,6,6,6,6,6,6,6,6,6,7,7,7,8,8,8,8,8,8,9,9,9,9,10,10,10,10,10,10,10,10,11,11,11,11,11,11,12,12,12,12,13,13,13,13,13,13,14,14,14,14,14,15,15,15,15,16,16,16,16,16,16,17,17,17,17,18,18,18,18,18,18,19,19,19,19,19,19,19,19,20,20,20,20,21,21,21,21,22,22,22,22,22,22,22,22,22,23,23,23,23,23,23,24,24,24,24,25,25,25,25,25,25,26,26,26,26,27,27,27,27,27,28,28,28,28,29,29,30,30,30,30,30,30,31,31,31,31,32,32,32,32,32,32,32,33,33,33,33,34,34,34,35,35,35,35,36,36,36,36,37,37,37,37]
def arc : OccurrenceId → ArcData.ArcId := ![0,1,2,3,4,11,24,26,32,0,5,6,7,8,12,19,1,5,9,10,11,12,13,14,15,20,33,48,54,63,2,11,16,17,21,27,6,12,16,18,13,19,20,21,22,23,28,52,55,64,3,9,19,13,20,24,25,29,49,4,17,21,24,22,25,26,27,28,29,50,53,7,14,23,26,30,31,14,18,27,30,15,22,28,32,33,51,8,10,23,31,32,15,25,29,33,0,16,34,35,36,42,1,34,37,38,2,30,39,40,41,43,17,31,39,42,43,44,45,59,3,37,42,46,4,39,43,47,40,47,48,49,50,51,60,62,67,40,44,48,52,53,61,44,47,49,52,35,41,45,50,54,55,36,41,53,54,38,45,46,51,55,5,34,56,57,6,58,7,18,59,60,61,65,8,56,59,62,35,46,58,60,63,64,66,36,58,61,63,57,62,64,9,37,65,66,10,56,65,67,38,57,66,67]
def shift : OccurrenceId → Z4 := ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,-1,0],![0,-1,1,0],![0,-1,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,-1,0,1],![-1,1,0,0],![-1,0,1,0],![-1,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![-1,1,0,-1],![-1,0,1,0],![-1,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![-1,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![-1,1,0,0],![-1,1,0,-1],![0,0,0,0],![0,0,0,-1],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![-1,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,0,-1],![0,-1,1,0],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![0,-1,0,1],![0,-1,0,1],![0,0,0,0],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]

def ContainsParent (o : OccurrenceId) : Prop :=
  ∀ p ∈ config (parentId (parent o)),p ∈ translated (shift o) (config (ArcData.arcId (arc o)))
instance (o : OccurrenceId) : Decidable (ContainsParent o) := by unfold ContainsParent; infer_instance

private theorem parent_000 : ContainsParent 0 := by decide
private theorem parent_001 : ContainsParent 1 := by decide
private theorem parent_002 : ContainsParent 2 := by decide
private theorem parent_003 : ContainsParent 3 := by decide
private theorem parent_004 : ContainsParent 4 := by decide
private theorem parent_005 : ContainsParent 5 := by decide
private theorem parent_006 : ContainsParent 6 := by decide
private theorem parent_007 : ContainsParent 7 := by decide
private theorem parent_008 : ContainsParent 8 := by decide
private theorem parent_009 : ContainsParent 9 := by decide
private theorem parent_010 : ContainsParent 10 := by decide
private theorem parent_011 : ContainsParent 11 := by decide
private theorem parent_012 : ContainsParent 12 := by decide
private theorem parent_013 : ContainsParent 13 := by decide
private theorem parent_014 : ContainsParent 14 := by decide
private theorem parent_015 : ContainsParent 15 := by decide
private theorem parent_016 : ContainsParent 16 := by decide
private theorem parent_017 : ContainsParent 17 := by decide
private theorem parent_018 : ContainsParent 18 := by decide
private theorem parent_019 : ContainsParent 19 := by decide
private theorem parent_020 : ContainsParent 20 := by decide
private theorem parent_021 : ContainsParent 21 := by decide
private theorem parent_022 : ContainsParent 22 := by decide
private theorem parent_023 : ContainsParent 23 := by decide
private theorem parent_024 : ContainsParent 24 := by decide
private theorem parent_025 : ContainsParent 25 := by decide
private theorem parent_026 : ContainsParent 26 := by decide
private theorem parent_027 : ContainsParent 27 := by decide
private theorem parent_028 : ContainsParent 28 := by decide
private theorem parent_029 : ContainsParent 29 := by decide
private theorem parent_030 : ContainsParent 30 := by decide
private theorem parent_031 : ContainsParent 31 := by decide
private theorem parent_032 : ContainsParent 32 := by decide
private theorem parent_033 : ContainsParent 33 := by decide
private theorem parent_034 : ContainsParent 34 := by decide
private theorem parent_035 : ContainsParent 35 := by decide
private theorem parent_036 : ContainsParent 36 := by decide
private theorem parent_037 : ContainsParent 37 := by decide
private theorem parent_038 : ContainsParent 38 := by decide
private theorem parent_039 : ContainsParent 39 := by decide
private theorem parent_040 : ContainsParent 40 := by decide
private theorem parent_041 : ContainsParent 41 := by decide
private theorem parent_042 : ContainsParent 42 := by decide
private theorem parent_043 : ContainsParent 43 := by decide
private theorem parent_044 : ContainsParent 44 := by decide
private theorem parent_045 : ContainsParent 45 := by decide
private theorem parent_046 : ContainsParent 46 := by decide
private theorem parent_047 : ContainsParent 47 := by decide
private theorem parent_048 : ContainsParent 48 := by decide
private theorem parent_049 : ContainsParent 49 := by decide
private theorem parent_050 : ContainsParent 50 := by decide
private theorem parent_051 : ContainsParent 51 := by decide
private theorem parent_052 : ContainsParent 52 := by decide
private theorem parent_053 : ContainsParent 53 := by decide
private theorem parent_054 : ContainsParent 54 := by decide
private theorem parent_055 : ContainsParent 55 := by decide
private theorem parent_056 : ContainsParent 56 := by decide
private theorem parent_057 : ContainsParent 57 := by decide
private theorem parent_058 : ContainsParent 58 := by decide
private theorem parent_059 : ContainsParent 59 := by decide
private theorem parent_060 : ContainsParent 60 := by decide
private theorem parent_061 : ContainsParent 61 := by decide
private theorem parent_062 : ContainsParent 62 := by decide
private theorem parent_063 : ContainsParent 63 := by decide
private theorem parent_064 : ContainsParent 64 := by decide
private theorem parent_065 : ContainsParent 65 := by decide
private theorem parent_066 : ContainsParent 66 := by decide
private theorem parent_067 : ContainsParent 67 := by decide
private theorem parent_068 : ContainsParent 68 := by decide
private theorem parent_069 : ContainsParent 69 := by decide
private theorem parent_070 : ContainsParent 70 := by decide
private theorem parent_071 : ContainsParent 71 := by decide
private theorem parent_072 : ContainsParent 72 := by decide
private theorem parent_073 : ContainsParent 73 := by decide
private theorem parent_074 : ContainsParent 74 := by decide
private theorem parent_075 : ContainsParent 75 := by decide
private theorem parent_076 : ContainsParent 76 := by decide
private theorem parent_077 : ContainsParent 77 := by decide
private theorem parent_078 : ContainsParent 78 := by decide
private theorem parent_079 : ContainsParent 79 := by decide
private theorem parent_080 : ContainsParent 80 := by decide
private theorem parent_081 : ContainsParent 81 := by decide
private theorem parent_082 : ContainsParent 82 := by decide
private theorem parent_083 : ContainsParent 83 := by decide
private theorem parent_084 : ContainsParent 84 := by decide
private theorem parent_085 : ContainsParent 85 := by decide
private theorem parent_086 : ContainsParent 86 := by decide
private theorem parent_087 : ContainsParent 87 := by decide
private theorem parent_088 : ContainsParent 88 := by decide
private theorem parent_089 : ContainsParent 89 := by decide
private theorem parent_090 : ContainsParent 90 := by decide
private theorem parent_091 : ContainsParent 91 := by decide
private theorem parent_092 : ContainsParent 92 := by decide
private theorem parent_093 : ContainsParent 93 := by decide
private theorem parent_094 : ContainsParent 94 := by decide
private theorem parent_095 : ContainsParent 95 := by decide
private theorem parent_096 : ContainsParent 96 := by decide
private theorem parent_097 : ContainsParent 97 := by decide
private theorem parent_098 : ContainsParent 98 := by decide
private theorem parent_099 : ContainsParent 99 := by decide
private theorem parent_100 : ContainsParent 100 := by decide
private theorem parent_101 : ContainsParent 101 := by decide
private theorem parent_102 : ContainsParent 102 := by decide
private theorem parent_103 : ContainsParent 103 := by decide
private theorem parent_104 : ContainsParent 104 := by decide
private theorem parent_105 : ContainsParent 105 := by decide
private theorem parent_106 : ContainsParent 106 := by decide
private theorem parent_107 : ContainsParent 107 := by decide
private theorem parent_108 : ContainsParent 108 := by decide
private theorem parent_109 : ContainsParent 109 := by decide
private theorem parent_110 : ContainsParent 110 := by decide
private theorem parent_111 : ContainsParent 111 := by decide
private theorem parent_112 : ContainsParent 112 := by decide
private theorem parent_113 : ContainsParent 113 := by decide
private theorem parent_114 : ContainsParent 114 := by decide
private theorem parent_115 : ContainsParent 115 := by decide
private theorem parent_116 : ContainsParent 116 := by decide
private theorem parent_117 : ContainsParent 117 := by decide
private theorem parent_118 : ContainsParent 118 := by decide
private theorem parent_119 : ContainsParent 119 := by decide
private theorem parent_120 : ContainsParent 120 := by decide
private theorem parent_121 : ContainsParent 121 := by decide
private theorem parent_122 : ContainsParent 122 := by decide
private theorem parent_123 : ContainsParent 123 := by decide
private theorem parent_124 : ContainsParent 124 := by decide
private theorem parent_125 : ContainsParent 125 := by decide
private theorem parent_126 : ContainsParent 126 := by decide
private theorem parent_127 : ContainsParent 127 := by decide
private theorem parent_128 : ContainsParent 128 := by decide
private theorem parent_129 : ContainsParent 129 := by decide
private theorem parent_130 : ContainsParent 130 := by decide
private theorem parent_131 : ContainsParent 131 := by decide
private theorem parent_132 : ContainsParent 132 := by decide
private theorem parent_133 : ContainsParent 133 := by decide
private theorem parent_134 : ContainsParent 134 := by decide
private theorem parent_135 : ContainsParent 135 := by decide
private theorem parent_136 : ContainsParent 136 := by decide
private theorem parent_137 : ContainsParent 137 := by decide
private theorem parent_138 : ContainsParent 138 := by decide
private theorem parent_139 : ContainsParent 139 := by decide
private theorem parent_140 : ContainsParent 140 := by decide
private theorem parent_141 : ContainsParent 141 := by decide
private theorem parent_142 : ContainsParent 142 := by decide
private theorem parent_143 : ContainsParent 143 := by decide
private theorem parent_144 : ContainsParent 144 := by decide
private theorem parent_145 : ContainsParent 145 := by decide
private theorem parent_146 : ContainsParent 146 := by decide
private theorem parent_147 : ContainsParent 147 := by decide
private theorem parent_148 : ContainsParent 148 := by decide
private theorem parent_149 : ContainsParent 149 := by decide
private theorem parent_150 : ContainsParent 150 := by decide
private theorem parent_151 : ContainsParent 151 := by decide
private theorem parent_152 : ContainsParent 152 := by decide
private theorem parent_153 : ContainsParent 153 := by decide
private theorem parent_154 : ContainsParent 154 := by decide
private theorem parent_155 : ContainsParent 155 := by decide
private theorem parent_156 : ContainsParent 156 := by decide
private theorem parent_157 : ContainsParent 157 := by decide
private theorem parent_158 : ContainsParent 158 := by decide
private theorem parent_159 : ContainsParent 159 := by decide
private theorem parent_160 : ContainsParent 160 := by decide
private theorem parent_161 : ContainsParent 161 := by decide
private theorem parent_162 : ContainsParent 162 := by decide
private theorem parent_163 : ContainsParent 163 := by decide
private theorem parent_164 : ContainsParent 164 := by decide
private theorem parent_165 : ContainsParent 165 := by decide
private theorem parent_166 : ContainsParent 166 := by decide
private theorem parent_167 : ContainsParent 167 := by decide
private theorem parent_168 : ContainsParent 168 := by decide
private theorem parent_169 : ContainsParent 169 := by decide
private theorem parent_170 : ContainsParent 170 := by decide
private theorem parent_171 : ContainsParent 171 := by decide
private theorem parent_172 : ContainsParent 172 := by decide
private theorem parent_173 : ContainsParent 173 := by decide
private theorem parent_174 : ContainsParent 174 := by decide
private theorem parent_175 : ContainsParent 175 := by decide
private theorem parent_176 : ContainsParent 176 := by decide
private theorem parent_177 : ContainsParent 177 := by decide
private theorem parent_178 : ContainsParent 178 := by decide
private theorem parent_179 : ContainsParent 179 := by decide
private theorem parent_180 : ContainsParent 180 := by decide
private theorem parent_181 : ContainsParent 181 := by decide
private theorem parent_182 : ContainsParent 182 := by decide
private theorem parent_183 : ContainsParent 183 := by decide
private theorem parent_184 : ContainsParent 184 := by decide
private theorem parent_185 : ContainsParent 185 := by decide
private theorem parent_186 : ContainsParent 186 := by decide
private theorem parent_187 : ContainsParent 187 := by decide
private theorem parent_188 : ContainsParent 188 := by decide
private theorem parent_189 : ContainsParent 189 := by decide
private theorem parent_190 : ContainsParent 190 := by decide
private theorem parent_191 : ContainsParent 191 := by decide
private theorem parent_192 : ContainsParent 192 := by decide
private theorem parent_193 : ContainsParent 193 := by decide
private theorem parent_194 : ContainsParent 194 := by decide
private theorem parent_195 : ContainsParent 195 := by decide
private theorem parent_196 : ContainsParent 196 := by decide
private theorem parent_197 : ContainsParent 197 := by decide
private theorem parent_198 : ContainsParent 198 := by decide
private theorem parent_199 : ContainsParent 199 := by decide
private theorem parent_200 : ContainsParent 200 := by decide
private theorem parent_201 : ContainsParent 201 := by decide
private theorem parent_202 : ContainsParent 202 := by decide
private theorem parent_203 : ContainsParent 203 := by decide

theorem contains_parent (o : OccurrenceId) : ContainsParent o := by
  fin_cases o
  · exact parent_000
  · exact parent_001
  · exact parent_002
  · exact parent_003
  · exact parent_004
  · exact parent_005
  · exact parent_006
  · exact parent_007
  · exact parent_008
  · exact parent_009
  · exact parent_010
  · exact parent_011
  · exact parent_012
  · exact parent_013
  · exact parent_014
  · exact parent_015
  · exact parent_016
  · exact parent_017
  · exact parent_018
  · exact parent_019
  · exact parent_020
  · exact parent_021
  · exact parent_022
  · exact parent_023
  · exact parent_024
  · exact parent_025
  · exact parent_026
  · exact parent_027
  · exact parent_028
  · exact parent_029
  · exact parent_030
  · exact parent_031
  · exact parent_032
  · exact parent_033
  · exact parent_034
  · exact parent_035
  · exact parent_036
  · exact parent_037
  · exact parent_038
  · exact parent_039
  · exact parent_040
  · exact parent_041
  · exact parent_042
  · exact parent_043
  · exact parent_044
  · exact parent_045
  · exact parent_046
  · exact parent_047
  · exact parent_048
  · exact parent_049
  · exact parent_050
  · exact parent_051
  · exact parent_052
  · exact parent_053
  · exact parent_054
  · exact parent_055
  · exact parent_056
  · exact parent_057
  · exact parent_058
  · exact parent_059
  · exact parent_060
  · exact parent_061
  · exact parent_062
  · exact parent_063
  · exact parent_064
  · exact parent_065
  · exact parent_066
  · exact parent_067
  · exact parent_068
  · exact parent_069
  · exact parent_070
  · exact parent_071
  · exact parent_072
  · exact parent_073
  · exact parent_074
  · exact parent_075
  · exact parent_076
  · exact parent_077
  · exact parent_078
  · exact parent_079
  · exact parent_080
  · exact parent_081
  · exact parent_082
  · exact parent_083
  · exact parent_084
  · exact parent_085
  · exact parent_086
  · exact parent_087
  · exact parent_088
  · exact parent_089
  · exact parent_090
  · exact parent_091
  · exact parent_092
  · exact parent_093
  · exact parent_094
  · exact parent_095
  · exact parent_096
  · exact parent_097
  · exact parent_098
  · exact parent_099
  · exact parent_100
  · exact parent_101
  · exact parent_102
  · exact parent_103
  · exact parent_104
  · exact parent_105
  · exact parent_106
  · exact parent_107
  · exact parent_108
  · exact parent_109
  · exact parent_110
  · exact parent_111
  · exact parent_112
  · exact parent_113
  · exact parent_114
  · exact parent_115
  · exact parent_116
  · exact parent_117
  · exact parent_118
  · exact parent_119
  · exact parent_120
  · exact parent_121
  · exact parent_122
  · exact parent_123
  · exact parent_124
  · exact parent_125
  · exact parent_126
  · exact parent_127
  · exact parent_128
  · exact parent_129
  · exact parent_130
  · exact parent_131
  · exact parent_132
  · exact parent_133
  · exact parent_134
  · exact parent_135
  · exact parent_136
  · exact parent_137
  · exact parent_138
  · exact parent_139
  · exact parent_140
  · exact parent_141
  · exact parent_142
  · exact parent_143
  · exact parent_144
  · exact parent_145
  · exact parent_146
  · exact parent_147
  · exact parent_148
  · exact parent_149
  · exact parent_150
  · exact parent_151
  · exact parent_152
  · exact parent_153
  · exact parent_154
  · exact parent_155
  · exact parent_156
  · exact parent_157
  · exact parent_158
  · exact parent_159
  · exact parent_160
  · exact parent_161
  · exact parent_162
  · exact parent_163
  · exact parent_164
  · exact parent_165
  · exact parent_166
  · exact parent_167
  · exact parent_168
  · exact parent_169
  · exact parent_170
  · exact parent_171
  · exact parent_172
  · exact parent_173
  · exact parent_174
  · exact parent_175
  · exact parent_176
  · exact parent_177
  · exact parent_178
  · exact parent_179
  · exact parent_180
  · exact parent_181
  · exact parent_182
  · exact parent_183
  · exact parent_184
  · exact parent_185
  · exact parent_186
  · exact parent_187
  · exact parent_188
  · exact parent_189
  · exact parent_190
  · exact parent_191
  · exact parent_192
  · exact parent_193
  · exact parent_194
  · exact parent_195
  · exact parent_196
  · exact parent_197
  · exact parent_198
  · exact parent_199
  · exact parent_200
  · exact parent_201
  · exact parent_202
  · exact parent_203

theorem parents_are_pairs : ∀ p : ParentId,parentId p ∈ Classification.pairIds := by decide
theorem parent_ids_injective : Function.Injective parentId := by decide
theorem occurrence_bindings_injective : Function.Injective (fun o : OccurrenceId => (parent o,arc o,shift o)) := by decide
theorem every_parent_has_an_arc : ∀ p : ParentId,∃ o : OccurrenceId,parent o=p := by decide
end RauzyN4.Coloured.Common.OccurrenceData
