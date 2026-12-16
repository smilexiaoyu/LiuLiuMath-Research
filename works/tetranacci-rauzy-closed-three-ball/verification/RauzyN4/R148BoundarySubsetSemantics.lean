import RauzyN4.R148BoundarySubsetData

/-! Kernel semantics for the frozen 236-state boundary subset DFA.

state_tables.json SHA256: c081c750b159674433a027a3b3cacf4dae5e4b41e6ab41f53419d38b4bf9c475
native R148BoundaryObserverData SHA256: 62ff2f66ee81e43347537ceac1e07d99fc023bbdba178eb47c5d0dfaf906960a
Each concrete row check below computes both leftPost transitions.
The checks are grouped in chunks of at most 32 rows only to keep
kernel reduction units small; no finite-word approximation is used.
-/
noncomputable section
open Set
namespace RauzyN4.R148BoundarySubsetSemantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open RauzyN4.R148BoundaryObserver
open RauzyN4.R148BoundarySubsetData

def transitionCheck (q : BoundaryId) : Prop :=
  leftPost (boundarySubset q) false = boundarySubset (boundaryTransition q false) ∧
  leftPost (boundarySubset q) true = boundarySubset (boundaryTransition q true)

instance transitionCheck_decidable (q : BoundaryId) : Decidable (transitionCheck q) := by
  unfold transitionCheck
  infer_instance

theorem boundary_subset_transition_000 :
    transitionCheck 0 := by decide +kernel

theorem boundary_subset_transition_001 :
    transitionCheck 1 := by decide +kernel

theorem boundary_subset_transition_002 :
    transitionCheck 2 := by decide +kernel

theorem boundary_subset_transition_003 :
    transitionCheck 3 := by decide +kernel

theorem boundary_subset_transition_004 :
    transitionCheck 4 := by decide +kernel

theorem boundary_subset_transition_005 :
    transitionCheck 5 := by decide +kernel

theorem boundary_subset_transition_006 :
    transitionCheck 6 := by decide +kernel

theorem boundary_subset_transition_007 :
    transitionCheck 7 := by decide +kernel

theorem boundary_subset_transition_008 :
    transitionCheck 8 := by decide +kernel

theorem boundary_subset_transition_009 :
    transitionCheck 9 := by decide +kernel

theorem boundary_subset_transition_010 :
    transitionCheck 10 := by decide +kernel

theorem boundary_subset_transition_011 :
    transitionCheck 11 := by decide +kernel

theorem boundary_subset_transition_012 :
    transitionCheck 12 := by decide +kernel

theorem boundary_subset_transition_013 :
    transitionCheck 13 := by decide +kernel

theorem boundary_subset_transition_014 :
    transitionCheck 14 := by decide +kernel

theorem boundary_subset_transition_015 :
    transitionCheck 15 := by decide +kernel

theorem boundary_subset_transition_016 :
    transitionCheck 16 := by decide +kernel

theorem boundary_subset_transition_017 :
    transitionCheck 17 := by decide +kernel

theorem boundary_subset_transition_018 :
    transitionCheck 18 := by decide +kernel

theorem boundary_subset_transition_019 :
    transitionCheck 19 := by decide +kernel

theorem boundary_subset_transition_020 :
    transitionCheck 20 := by decide +kernel

theorem boundary_subset_transition_021 :
    transitionCheck 21 := by decide +kernel

theorem boundary_subset_transition_022 :
    transitionCheck 22 := by decide +kernel

theorem boundary_subset_transition_023 :
    transitionCheck 23 := by decide +kernel

theorem boundary_subset_transition_024 :
    transitionCheck 24 := by decide +kernel

theorem boundary_subset_transition_025 :
    transitionCheck 25 := by decide +kernel

theorem boundary_subset_transition_026 :
    transitionCheck 26 := by decide +kernel

theorem boundary_subset_transition_027 :
    transitionCheck 27 := by decide +kernel

theorem boundary_subset_transition_028 :
    transitionCheck 28 := by decide +kernel

theorem boundary_subset_transition_029 :
    transitionCheck 29 := by decide +kernel

theorem boundary_subset_transition_030 :
    transitionCheck 30 := by decide +kernel

theorem boundary_subset_transition_031 :
    transitionCheck 31 := by decide +kernel

theorem boundary_subset_transition_032 :
    transitionCheck 32 := by decide +kernel

theorem boundary_subset_transition_033 :
    transitionCheck 33 := by decide +kernel

theorem boundary_subset_transition_034 :
    transitionCheck 34 := by decide +kernel

theorem boundary_subset_transition_035 :
    transitionCheck 35 := by decide +kernel

theorem boundary_subset_transition_036 :
    transitionCheck 36 := by decide +kernel

theorem boundary_subset_transition_037 :
    transitionCheck 37 := by decide +kernel

theorem boundary_subset_transition_038 :
    transitionCheck 38 := by decide +kernel

theorem boundary_subset_transition_039 :
    transitionCheck 39 := by decide +kernel

theorem boundary_subset_transition_040 :
    transitionCheck 40 := by decide +kernel

theorem boundary_subset_transition_041 :
    transitionCheck 41 := by decide +kernel

theorem boundary_subset_transition_042 :
    transitionCheck 42 := by decide +kernel

theorem boundary_subset_transition_043 :
    transitionCheck 43 := by decide +kernel

theorem boundary_subset_transition_044 :
    transitionCheck 44 := by decide +kernel

theorem boundary_subset_transition_045 :
    transitionCheck 45 := by decide +kernel

theorem boundary_subset_transition_046 :
    transitionCheck 46 := by decide +kernel

theorem boundary_subset_transition_047 :
    transitionCheck 47 := by decide +kernel

theorem boundary_subset_transition_048 :
    transitionCheck 48 := by decide +kernel

theorem boundary_subset_transition_049 :
    transitionCheck 49 := by decide +kernel

theorem boundary_subset_transition_050 :
    transitionCheck 50 := by decide +kernel

theorem boundary_subset_transition_051 :
    transitionCheck 51 := by decide +kernel

theorem boundary_subset_transition_052 :
    transitionCheck 52 := by decide +kernel

theorem boundary_subset_transition_053 :
    transitionCheck 53 := by decide +kernel

theorem boundary_subset_transition_054 :
    transitionCheck 54 := by decide +kernel

theorem boundary_subset_transition_055 :
    transitionCheck 55 := by decide +kernel

theorem boundary_subset_transition_056 :
    transitionCheck 56 := by decide +kernel

theorem boundary_subset_transition_057 :
    transitionCheck 57 := by decide +kernel

theorem boundary_subset_transition_058 :
    transitionCheck 58 := by decide +kernel

theorem boundary_subset_transition_059 :
    transitionCheck 59 := by decide +kernel

theorem boundary_subset_transition_060 :
    transitionCheck 60 := by decide +kernel

theorem boundary_subset_transition_061 :
    transitionCheck 61 := by decide +kernel

theorem boundary_subset_transition_062 :
    transitionCheck 62 := by decide +kernel

theorem boundary_subset_transition_063 :
    transitionCheck 63 := by decide +kernel

theorem boundary_subset_transition_064 :
    transitionCheck 64 := by decide +kernel

theorem boundary_subset_transition_065 :
    transitionCheck 65 := by decide +kernel

theorem boundary_subset_transition_066 :
    transitionCheck 66 := by decide +kernel

theorem boundary_subset_transition_067 :
    transitionCheck 67 := by decide +kernel

theorem boundary_subset_transition_068 :
    transitionCheck 68 := by decide +kernel

theorem boundary_subset_transition_069 :
    transitionCheck 69 := by decide +kernel

theorem boundary_subset_transition_070 :
    transitionCheck 70 := by decide +kernel

theorem boundary_subset_transition_071 :
    transitionCheck 71 := by decide +kernel

theorem boundary_subset_transition_072 :
    transitionCheck 72 := by decide +kernel

theorem boundary_subset_transition_073 :
    transitionCheck 73 := by decide +kernel

theorem boundary_subset_transition_074 :
    transitionCheck 74 := by decide +kernel

theorem boundary_subset_transition_075 :
    transitionCheck 75 := by decide +kernel

theorem boundary_subset_transition_076 :
    transitionCheck 76 := by decide +kernel

theorem boundary_subset_transition_077 :
    transitionCheck 77 := by decide +kernel

theorem boundary_subset_transition_078 :
    transitionCheck 78 := by decide +kernel

theorem boundary_subset_transition_079 :
    transitionCheck 79 := by decide +kernel

theorem boundary_subset_transition_080 :
    transitionCheck 80 := by decide +kernel

theorem boundary_subset_transition_081 :
    transitionCheck 81 := by decide +kernel

theorem boundary_subset_transition_082 :
    transitionCheck 82 := by decide +kernel

theorem boundary_subset_transition_083 :
    transitionCheck 83 := by decide +kernel

theorem boundary_subset_transition_084 :
    transitionCheck 84 := by decide +kernel

theorem boundary_subset_transition_085 :
    transitionCheck 85 := by decide +kernel

theorem boundary_subset_transition_086 :
    transitionCheck 86 := by decide +kernel

theorem boundary_subset_transition_087 :
    transitionCheck 87 := by decide +kernel

theorem boundary_subset_transition_088 :
    transitionCheck 88 := by decide +kernel

theorem boundary_subset_transition_089 :
    transitionCheck 89 := by decide +kernel

theorem boundary_subset_transition_090 :
    transitionCheck 90 := by decide +kernel

theorem boundary_subset_transition_091 :
    transitionCheck 91 := by decide +kernel

theorem boundary_subset_transition_092 :
    transitionCheck 92 := by decide +kernel

theorem boundary_subset_transition_093 :
    transitionCheck 93 := by decide +kernel

theorem boundary_subset_transition_094 :
    transitionCheck 94 := by decide +kernel

theorem boundary_subset_transition_095 :
    transitionCheck 95 := by decide +kernel

theorem boundary_subset_transition_096 :
    transitionCheck 96 := by decide +kernel

theorem boundary_subset_transition_097 :
    transitionCheck 97 := by decide +kernel

theorem boundary_subset_transition_098 :
    transitionCheck 98 := by decide +kernel

theorem boundary_subset_transition_099 :
    transitionCheck 99 := by decide +kernel

theorem boundary_subset_transition_100 :
    transitionCheck 100 := by decide +kernel

theorem boundary_subset_transition_101 :
    transitionCheck 101 := by decide +kernel

theorem boundary_subset_transition_102 :
    transitionCheck 102 := by decide +kernel

theorem boundary_subset_transition_103 :
    transitionCheck 103 := by decide +kernel

theorem boundary_subset_transition_104 :
    transitionCheck 104 := by decide +kernel

theorem boundary_subset_transition_105 :
    transitionCheck 105 := by decide +kernel

theorem boundary_subset_transition_106 :
    transitionCheck 106 := by decide +kernel

theorem boundary_subset_transition_107 :
    transitionCheck 107 := by decide +kernel

theorem boundary_subset_transition_108 :
    transitionCheck 108 := by decide +kernel

theorem boundary_subset_transition_109 :
    transitionCheck 109 := by decide +kernel

theorem boundary_subset_transition_110 :
    transitionCheck 110 := by decide +kernel

theorem boundary_subset_transition_111 :
    transitionCheck 111 := by decide +kernel

theorem boundary_subset_transition_112 :
    transitionCheck 112 := by decide +kernel

theorem boundary_subset_transition_113 :
    transitionCheck 113 := by decide +kernel

theorem boundary_subset_transition_114 :
    transitionCheck 114 := by decide +kernel

theorem boundary_subset_transition_115 :
    transitionCheck 115 := by decide +kernel

theorem boundary_subset_transition_116 :
    transitionCheck 116 := by decide +kernel

theorem boundary_subset_transition_117 :
    transitionCheck 117 := by decide +kernel

theorem boundary_subset_transition_118 :
    transitionCheck 118 := by decide +kernel

theorem boundary_subset_transition_119 :
    transitionCheck 119 := by decide +kernel

theorem boundary_subset_transition_120 :
    transitionCheck 120 := by decide +kernel

theorem boundary_subset_transition_121 :
    transitionCheck 121 := by decide +kernel

theorem boundary_subset_transition_122 :
    transitionCheck 122 := by decide +kernel

theorem boundary_subset_transition_123 :
    transitionCheck 123 := by decide +kernel

theorem boundary_subset_transition_124 :
    transitionCheck 124 := by decide +kernel

theorem boundary_subset_transition_125 :
    transitionCheck 125 := by decide +kernel

theorem boundary_subset_transition_126 :
    transitionCheck 126 := by decide +kernel

theorem boundary_subset_transition_127 :
    transitionCheck 127 := by decide +kernel

theorem boundary_subset_transition_128 :
    transitionCheck 128 := by decide +kernel

theorem boundary_subset_transition_129 :
    transitionCheck 129 := by decide +kernel

theorem boundary_subset_transition_130 :
    transitionCheck 130 := by decide +kernel

theorem boundary_subset_transition_131 :
    transitionCheck 131 := by decide +kernel

theorem boundary_subset_transition_132 :
    transitionCheck 132 := by decide +kernel

theorem boundary_subset_transition_133 :
    transitionCheck 133 := by decide +kernel

theorem boundary_subset_transition_134 :
    transitionCheck 134 := by decide +kernel

theorem boundary_subset_transition_135 :
    transitionCheck 135 := by decide +kernel

theorem boundary_subset_transition_136 :
    transitionCheck 136 := by decide +kernel

theorem boundary_subset_transition_137 :
    transitionCheck 137 := by decide +kernel

theorem boundary_subset_transition_138 :
    transitionCheck 138 := by decide +kernel

theorem boundary_subset_transition_139 :
    transitionCheck 139 := by decide +kernel

theorem boundary_subset_transition_140 :
    transitionCheck 140 := by decide +kernel

theorem boundary_subset_transition_141 :
    transitionCheck 141 := by decide +kernel

theorem boundary_subset_transition_142 :
    transitionCheck 142 := by decide +kernel

theorem boundary_subset_transition_143 :
    transitionCheck 143 := by decide +kernel

theorem boundary_subset_transition_144 :
    transitionCheck 144 := by decide +kernel

theorem boundary_subset_transition_145 :
    transitionCheck 145 := by decide +kernel

theorem boundary_subset_transition_146 :
    transitionCheck 146 := by decide +kernel

theorem boundary_subset_transition_147 :
    transitionCheck 147 := by decide +kernel

theorem boundary_subset_transition_148 :
    transitionCheck 148 := by decide +kernel

theorem boundary_subset_transition_149 :
    transitionCheck 149 := by decide +kernel

theorem boundary_subset_transition_150 :
    transitionCheck 150 := by decide +kernel

theorem boundary_subset_transition_151 :
    transitionCheck 151 := by decide +kernel

theorem boundary_subset_transition_152 :
    transitionCheck 152 := by decide +kernel

theorem boundary_subset_transition_153 :
    transitionCheck 153 := by decide +kernel

theorem boundary_subset_transition_154 :
    transitionCheck 154 := by decide +kernel

theorem boundary_subset_transition_155 :
    transitionCheck 155 := by decide +kernel

theorem boundary_subset_transition_156 :
    transitionCheck 156 := by decide +kernel

theorem boundary_subset_transition_157 :
    transitionCheck 157 := by decide +kernel

theorem boundary_subset_transition_158 :
    transitionCheck 158 := by decide +kernel

theorem boundary_subset_transition_159 :
    transitionCheck 159 := by decide +kernel

theorem boundary_subset_transition_160 :
    transitionCheck 160 := by decide +kernel

theorem boundary_subset_transition_161 :
    transitionCheck 161 := by decide +kernel

theorem boundary_subset_transition_162 :
    transitionCheck 162 := by decide +kernel

theorem boundary_subset_transition_163 :
    transitionCheck 163 := by decide +kernel

theorem boundary_subset_transition_164 :
    transitionCheck 164 := by decide +kernel

theorem boundary_subset_transition_165 :
    transitionCheck 165 := by decide +kernel

theorem boundary_subset_transition_166 :
    transitionCheck 166 := by decide +kernel

theorem boundary_subset_transition_167 :
    transitionCheck 167 := by decide +kernel

theorem boundary_subset_transition_168 :
    transitionCheck 168 := by decide +kernel

theorem boundary_subset_transition_169 :
    transitionCheck 169 := by decide +kernel

theorem boundary_subset_transition_170 :
    transitionCheck 170 := by decide +kernel

theorem boundary_subset_transition_171 :
    transitionCheck 171 := by decide +kernel

theorem boundary_subset_transition_172 :
    transitionCheck 172 := by decide +kernel

theorem boundary_subset_transition_173 :
    transitionCheck 173 := by decide +kernel

theorem boundary_subset_transition_174 :
    transitionCheck 174 := by decide +kernel

theorem boundary_subset_transition_175 :
    transitionCheck 175 := by decide +kernel

theorem boundary_subset_transition_176 :
    transitionCheck 176 := by decide +kernel

theorem boundary_subset_transition_177 :
    transitionCheck 177 := by decide +kernel

theorem boundary_subset_transition_178 :
    transitionCheck 178 := by decide +kernel

theorem boundary_subset_transition_179 :
    transitionCheck 179 := by decide +kernel

theorem boundary_subset_transition_180 :
    transitionCheck 180 := by decide +kernel

theorem boundary_subset_transition_181 :
    transitionCheck 181 := by decide +kernel

theorem boundary_subset_transition_182 :
    transitionCheck 182 := by decide +kernel

theorem boundary_subset_transition_183 :
    transitionCheck 183 := by decide +kernel

theorem boundary_subset_transition_184 :
    transitionCheck 184 := by decide +kernel

theorem boundary_subset_transition_185 :
    transitionCheck 185 := by decide +kernel

theorem boundary_subset_transition_186 :
    transitionCheck 186 := by decide +kernel

theorem boundary_subset_transition_187 :
    transitionCheck 187 := by decide +kernel

theorem boundary_subset_transition_188 :
    transitionCheck 188 := by decide +kernel

theorem boundary_subset_transition_189 :
    transitionCheck 189 := by decide +kernel

theorem boundary_subset_transition_190 :
    transitionCheck 190 := by decide +kernel

theorem boundary_subset_transition_191 :
    transitionCheck 191 := by decide +kernel

theorem boundary_subset_transition_192 :
    transitionCheck 192 := by decide +kernel

theorem boundary_subset_transition_193 :
    transitionCheck 193 := by decide +kernel

theorem boundary_subset_transition_194 :
    transitionCheck 194 := by decide +kernel

theorem boundary_subset_transition_195 :
    transitionCheck 195 := by decide +kernel

theorem boundary_subset_transition_196 :
    transitionCheck 196 := by decide +kernel

theorem boundary_subset_transition_197 :
    transitionCheck 197 := by decide +kernel

theorem boundary_subset_transition_198 :
    transitionCheck 198 := by decide +kernel

theorem boundary_subset_transition_199 :
    transitionCheck 199 := by decide +kernel

theorem boundary_subset_transition_200 :
    transitionCheck 200 := by decide +kernel

theorem boundary_subset_transition_201 :
    transitionCheck 201 := by decide +kernel

theorem boundary_subset_transition_202 :
    transitionCheck 202 := by decide +kernel

theorem boundary_subset_transition_203 :
    transitionCheck 203 := by decide +kernel

theorem boundary_subset_transition_204 :
    transitionCheck 204 := by decide +kernel

theorem boundary_subset_transition_205 :
    transitionCheck 205 := by decide +kernel

theorem boundary_subset_transition_206 :
    transitionCheck 206 := by decide +kernel

theorem boundary_subset_transition_207 :
    transitionCheck 207 := by decide +kernel

theorem boundary_subset_transition_208 :
    transitionCheck 208 := by decide +kernel

theorem boundary_subset_transition_209 :
    transitionCheck 209 := by decide +kernel

theorem boundary_subset_transition_210 :
    transitionCheck 210 := by decide +kernel

theorem boundary_subset_transition_211 :
    transitionCheck 211 := by decide +kernel

theorem boundary_subset_transition_212 :
    transitionCheck 212 := by decide +kernel

theorem boundary_subset_transition_213 :
    transitionCheck 213 := by decide +kernel

theorem boundary_subset_transition_214 :
    transitionCheck 214 := by decide +kernel

theorem boundary_subset_transition_215 :
    transitionCheck 215 := by decide +kernel

theorem boundary_subset_transition_216 :
    transitionCheck 216 := by decide +kernel

theorem boundary_subset_transition_217 :
    transitionCheck 217 := by decide +kernel

theorem boundary_subset_transition_218 :
    transitionCheck 218 := by decide +kernel

theorem boundary_subset_transition_219 :
    transitionCheck 219 := by decide +kernel

theorem boundary_subset_transition_220 :
    transitionCheck 220 := by decide +kernel

theorem boundary_subset_transition_221 :
    transitionCheck 221 := by decide +kernel

theorem boundary_subset_transition_222 :
    transitionCheck 222 := by decide +kernel

theorem boundary_subset_transition_223 :
    transitionCheck 223 := by decide +kernel

theorem boundary_subset_transition_224 :
    transitionCheck 224 := by decide +kernel

theorem boundary_subset_transition_225 :
    transitionCheck 225 := by decide +kernel

theorem boundary_subset_transition_226 :
    transitionCheck 226 := by decide +kernel

theorem boundary_subset_transition_227 :
    transitionCheck 227 := by decide +kernel

theorem boundary_subset_transition_228 :
    transitionCheck 228 := by decide +kernel

theorem boundary_subset_transition_229 :
    transitionCheck 229 := by decide +kernel

theorem boundary_subset_transition_230 :
    transitionCheck 230 := by decide +kernel

theorem boundary_subset_transition_231 :
    transitionCheck 231 := by decide +kernel

theorem boundary_subset_transition_232 :
    transitionCheck 232 := by decide +kernel

theorem boundary_subset_transition_233 :
    transitionCheck 233 := by decide +kernel

theorem boundary_subset_transition_234 :
    transitionCheck 234 := by decide +kernel

theorem boundary_subset_transition_235 :
    transitionCheck 235 := by decide +kernel

def chunkIndex_000_031 (j : Fin 32) : BoundaryId :=
  ⟨0 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_000_031 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_000_031 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_000
  · exact boundary_subset_transition_001
  · exact boundary_subset_transition_002
  · exact boundary_subset_transition_003
  · exact boundary_subset_transition_004
  · exact boundary_subset_transition_005
  · exact boundary_subset_transition_006
  · exact boundary_subset_transition_007
  · exact boundary_subset_transition_008
  · exact boundary_subset_transition_009
  · exact boundary_subset_transition_010
  · exact boundary_subset_transition_011
  · exact boundary_subset_transition_012
  · exact boundary_subset_transition_013
  · exact boundary_subset_transition_014
  · exact boundary_subset_transition_015
  · exact boundary_subset_transition_016
  · exact boundary_subset_transition_017
  · exact boundary_subset_transition_018
  · exact boundary_subset_transition_019
  · exact boundary_subset_transition_020
  · exact boundary_subset_transition_021
  · exact boundary_subset_transition_022
  · exact boundary_subset_transition_023
  · exact boundary_subset_transition_024
  · exact boundary_subset_transition_025
  · exact boundary_subset_transition_026
  · exact boundary_subset_transition_027
  · exact boundary_subset_transition_028
  · exact boundary_subset_transition_029
  · exact boundary_subset_transition_030
  · exact boundary_subset_transition_031

def chunkIndex_032_063 (j : Fin 32) : BoundaryId :=
  ⟨32 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_032_063 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_032_063 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_032
  · exact boundary_subset_transition_033
  · exact boundary_subset_transition_034
  · exact boundary_subset_transition_035
  · exact boundary_subset_transition_036
  · exact boundary_subset_transition_037
  · exact boundary_subset_transition_038
  · exact boundary_subset_transition_039
  · exact boundary_subset_transition_040
  · exact boundary_subset_transition_041
  · exact boundary_subset_transition_042
  · exact boundary_subset_transition_043
  · exact boundary_subset_transition_044
  · exact boundary_subset_transition_045
  · exact boundary_subset_transition_046
  · exact boundary_subset_transition_047
  · exact boundary_subset_transition_048
  · exact boundary_subset_transition_049
  · exact boundary_subset_transition_050
  · exact boundary_subset_transition_051
  · exact boundary_subset_transition_052
  · exact boundary_subset_transition_053
  · exact boundary_subset_transition_054
  · exact boundary_subset_transition_055
  · exact boundary_subset_transition_056
  · exact boundary_subset_transition_057
  · exact boundary_subset_transition_058
  · exact boundary_subset_transition_059
  · exact boundary_subset_transition_060
  · exact boundary_subset_transition_061
  · exact boundary_subset_transition_062
  · exact boundary_subset_transition_063

def chunkIndex_064_095 (j : Fin 32) : BoundaryId :=
  ⟨64 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_064_095 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_064_095 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_064
  · exact boundary_subset_transition_065
  · exact boundary_subset_transition_066
  · exact boundary_subset_transition_067
  · exact boundary_subset_transition_068
  · exact boundary_subset_transition_069
  · exact boundary_subset_transition_070
  · exact boundary_subset_transition_071
  · exact boundary_subset_transition_072
  · exact boundary_subset_transition_073
  · exact boundary_subset_transition_074
  · exact boundary_subset_transition_075
  · exact boundary_subset_transition_076
  · exact boundary_subset_transition_077
  · exact boundary_subset_transition_078
  · exact boundary_subset_transition_079
  · exact boundary_subset_transition_080
  · exact boundary_subset_transition_081
  · exact boundary_subset_transition_082
  · exact boundary_subset_transition_083
  · exact boundary_subset_transition_084
  · exact boundary_subset_transition_085
  · exact boundary_subset_transition_086
  · exact boundary_subset_transition_087
  · exact boundary_subset_transition_088
  · exact boundary_subset_transition_089
  · exact boundary_subset_transition_090
  · exact boundary_subset_transition_091
  · exact boundary_subset_transition_092
  · exact boundary_subset_transition_093
  · exact boundary_subset_transition_094
  · exact boundary_subset_transition_095

def chunkIndex_096_127 (j : Fin 32) : BoundaryId :=
  ⟨96 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_096_127 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_096_127 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_096
  · exact boundary_subset_transition_097
  · exact boundary_subset_transition_098
  · exact boundary_subset_transition_099
  · exact boundary_subset_transition_100
  · exact boundary_subset_transition_101
  · exact boundary_subset_transition_102
  · exact boundary_subset_transition_103
  · exact boundary_subset_transition_104
  · exact boundary_subset_transition_105
  · exact boundary_subset_transition_106
  · exact boundary_subset_transition_107
  · exact boundary_subset_transition_108
  · exact boundary_subset_transition_109
  · exact boundary_subset_transition_110
  · exact boundary_subset_transition_111
  · exact boundary_subset_transition_112
  · exact boundary_subset_transition_113
  · exact boundary_subset_transition_114
  · exact boundary_subset_transition_115
  · exact boundary_subset_transition_116
  · exact boundary_subset_transition_117
  · exact boundary_subset_transition_118
  · exact boundary_subset_transition_119
  · exact boundary_subset_transition_120
  · exact boundary_subset_transition_121
  · exact boundary_subset_transition_122
  · exact boundary_subset_transition_123
  · exact boundary_subset_transition_124
  · exact boundary_subset_transition_125
  · exact boundary_subset_transition_126
  · exact boundary_subset_transition_127

def chunkIndex_128_159 (j : Fin 32) : BoundaryId :=
  ⟨128 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_128_159 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_128_159 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_128
  · exact boundary_subset_transition_129
  · exact boundary_subset_transition_130
  · exact boundary_subset_transition_131
  · exact boundary_subset_transition_132
  · exact boundary_subset_transition_133
  · exact boundary_subset_transition_134
  · exact boundary_subset_transition_135
  · exact boundary_subset_transition_136
  · exact boundary_subset_transition_137
  · exact boundary_subset_transition_138
  · exact boundary_subset_transition_139
  · exact boundary_subset_transition_140
  · exact boundary_subset_transition_141
  · exact boundary_subset_transition_142
  · exact boundary_subset_transition_143
  · exact boundary_subset_transition_144
  · exact boundary_subset_transition_145
  · exact boundary_subset_transition_146
  · exact boundary_subset_transition_147
  · exact boundary_subset_transition_148
  · exact boundary_subset_transition_149
  · exact boundary_subset_transition_150
  · exact boundary_subset_transition_151
  · exact boundary_subset_transition_152
  · exact boundary_subset_transition_153
  · exact boundary_subset_transition_154
  · exact boundary_subset_transition_155
  · exact boundary_subset_transition_156
  · exact boundary_subset_transition_157
  · exact boundary_subset_transition_158
  · exact boundary_subset_transition_159

def chunkIndex_160_191 (j : Fin 32) : BoundaryId :=
  ⟨160 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_160_191 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_160_191 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_160
  · exact boundary_subset_transition_161
  · exact boundary_subset_transition_162
  · exact boundary_subset_transition_163
  · exact boundary_subset_transition_164
  · exact boundary_subset_transition_165
  · exact boundary_subset_transition_166
  · exact boundary_subset_transition_167
  · exact boundary_subset_transition_168
  · exact boundary_subset_transition_169
  · exact boundary_subset_transition_170
  · exact boundary_subset_transition_171
  · exact boundary_subset_transition_172
  · exact boundary_subset_transition_173
  · exact boundary_subset_transition_174
  · exact boundary_subset_transition_175
  · exact boundary_subset_transition_176
  · exact boundary_subset_transition_177
  · exact boundary_subset_transition_178
  · exact boundary_subset_transition_179
  · exact boundary_subset_transition_180
  · exact boundary_subset_transition_181
  · exact boundary_subset_transition_182
  · exact boundary_subset_transition_183
  · exact boundary_subset_transition_184
  · exact boundary_subset_transition_185
  · exact boundary_subset_transition_186
  · exact boundary_subset_transition_187
  · exact boundary_subset_transition_188
  · exact boundary_subset_transition_189
  · exact boundary_subset_transition_190
  · exact boundary_subset_transition_191

def chunkIndex_192_223 (j : Fin 32) : BoundaryId :=
  ⟨192 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_192_223 :
    ∀ j : Fin 32, transitionCheck (chunkIndex_192_223 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_192
  · exact boundary_subset_transition_193
  · exact boundary_subset_transition_194
  · exact boundary_subset_transition_195
  · exact boundary_subset_transition_196
  · exact boundary_subset_transition_197
  · exact boundary_subset_transition_198
  · exact boundary_subset_transition_199
  · exact boundary_subset_transition_200
  · exact boundary_subset_transition_201
  · exact boundary_subset_transition_202
  · exact boundary_subset_transition_203
  · exact boundary_subset_transition_204
  · exact boundary_subset_transition_205
  · exact boundary_subset_transition_206
  · exact boundary_subset_transition_207
  · exact boundary_subset_transition_208
  · exact boundary_subset_transition_209
  · exact boundary_subset_transition_210
  · exact boundary_subset_transition_211
  · exact boundary_subset_transition_212
  · exact boundary_subset_transition_213
  · exact boundary_subset_transition_214
  · exact boundary_subset_transition_215
  · exact boundary_subset_transition_216
  · exact boundary_subset_transition_217
  · exact boundary_subset_transition_218
  · exact boundary_subset_transition_219
  · exact boundary_subset_transition_220
  · exact boundary_subset_transition_221
  · exact boundary_subset_transition_222
  · exact boundary_subset_transition_223

def chunkIndex_224_235 (j : Fin 12) : BoundaryId :=
  ⟨224 + j.val, by omega⟩

theorem boundary_subset_transition_chunk_224_235 :
    ∀ j : Fin 12, transitionCheck (chunkIndex_224_235 j) := by
  intro j
  fin_cases j
  · exact boundary_subset_transition_224
  · exact boundary_subset_transition_225
  · exact boundary_subset_transition_226
  · exact boundary_subset_transition_227
  · exact boundary_subset_transition_228
  · exact boundary_subset_transition_229
  · exact boundary_subset_transition_230
  · exact boundary_subset_transition_231
  · exact boundary_subset_transition_232
  · exact boundary_subset_transition_233
  · exact boundary_subset_transition_234
  · exact boundary_subset_transition_235

theorem transitionCheck_all (q : BoundaryId) : transitionCheck q := by
  fin_cases q
  · exact boundary_subset_transition_000
  · exact boundary_subset_transition_001
  · exact boundary_subset_transition_002
  · exact boundary_subset_transition_003
  · exact boundary_subset_transition_004
  · exact boundary_subset_transition_005
  · exact boundary_subset_transition_006
  · exact boundary_subset_transition_007
  · exact boundary_subset_transition_008
  · exact boundary_subset_transition_009
  · exact boundary_subset_transition_010
  · exact boundary_subset_transition_011
  · exact boundary_subset_transition_012
  · exact boundary_subset_transition_013
  · exact boundary_subset_transition_014
  · exact boundary_subset_transition_015
  · exact boundary_subset_transition_016
  · exact boundary_subset_transition_017
  · exact boundary_subset_transition_018
  · exact boundary_subset_transition_019
  · exact boundary_subset_transition_020
  · exact boundary_subset_transition_021
  · exact boundary_subset_transition_022
  · exact boundary_subset_transition_023
  · exact boundary_subset_transition_024
  · exact boundary_subset_transition_025
  · exact boundary_subset_transition_026
  · exact boundary_subset_transition_027
  · exact boundary_subset_transition_028
  · exact boundary_subset_transition_029
  · exact boundary_subset_transition_030
  · exact boundary_subset_transition_031
  · exact boundary_subset_transition_032
  · exact boundary_subset_transition_033
  · exact boundary_subset_transition_034
  · exact boundary_subset_transition_035
  · exact boundary_subset_transition_036
  · exact boundary_subset_transition_037
  · exact boundary_subset_transition_038
  · exact boundary_subset_transition_039
  · exact boundary_subset_transition_040
  · exact boundary_subset_transition_041
  · exact boundary_subset_transition_042
  · exact boundary_subset_transition_043
  · exact boundary_subset_transition_044
  · exact boundary_subset_transition_045
  · exact boundary_subset_transition_046
  · exact boundary_subset_transition_047
  · exact boundary_subset_transition_048
  · exact boundary_subset_transition_049
  · exact boundary_subset_transition_050
  · exact boundary_subset_transition_051
  · exact boundary_subset_transition_052
  · exact boundary_subset_transition_053
  · exact boundary_subset_transition_054
  · exact boundary_subset_transition_055
  · exact boundary_subset_transition_056
  · exact boundary_subset_transition_057
  · exact boundary_subset_transition_058
  · exact boundary_subset_transition_059
  · exact boundary_subset_transition_060
  · exact boundary_subset_transition_061
  · exact boundary_subset_transition_062
  · exact boundary_subset_transition_063
  · exact boundary_subset_transition_064
  · exact boundary_subset_transition_065
  · exact boundary_subset_transition_066
  · exact boundary_subset_transition_067
  · exact boundary_subset_transition_068
  · exact boundary_subset_transition_069
  · exact boundary_subset_transition_070
  · exact boundary_subset_transition_071
  · exact boundary_subset_transition_072
  · exact boundary_subset_transition_073
  · exact boundary_subset_transition_074
  · exact boundary_subset_transition_075
  · exact boundary_subset_transition_076
  · exact boundary_subset_transition_077
  · exact boundary_subset_transition_078
  · exact boundary_subset_transition_079
  · exact boundary_subset_transition_080
  · exact boundary_subset_transition_081
  · exact boundary_subset_transition_082
  · exact boundary_subset_transition_083
  · exact boundary_subset_transition_084
  · exact boundary_subset_transition_085
  · exact boundary_subset_transition_086
  · exact boundary_subset_transition_087
  · exact boundary_subset_transition_088
  · exact boundary_subset_transition_089
  · exact boundary_subset_transition_090
  · exact boundary_subset_transition_091
  · exact boundary_subset_transition_092
  · exact boundary_subset_transition_093
  · exact boundary_subset_transition_094
  · exact boundary_subset_transition_095
  · exact boundary_subset_transition_096
  · exact boundary_subset_transition_097
  · exact boundary_subset_transition_098
  · exact boundary_subset_transition_099
  · exact boundary_subset_transition_100
  · exact boundary_subset_transition_101
  · exact boundary_subset_transition_102
  · exact boundary_subset_transition_103
  · exact boundary_subset_transition_104
  · exact boundary_subset_transition_105
  · exact boundary_subset_transition_106
  · exact boundary_subset_transition_107
  · exact boundary_subset_transition_108
  · exact boundary_subset_transition_109
  · exact boundary_subset_transition_110
  · exact boundary_subset_transition_111
  · exact boundary_subset_transition_112
  · exact boundary_subset_transition_113
  · exact boundary_subset_transition_114
  · exact boundary_subset_transition_115
  · exact boundary_subset_transition_116
  · exact boundary_subset_transition_117
  · exact boundary_subset_transition_118
  · exact boundary_subset_transition_119
  · exact boundary_subset_transition_120
  · exact boundary_subset_transition_121
  · exact boundary_subset_transition_122
  · exact boundary_subset_transition_123
  · exact boundary_subset_transition_124
  · exact boundary_subset_transition_125
  · exact boundary_subset_transition_126
  · exact boundary_subset_transition_127
  · exact boundary_subset_transition_128
  · exact boundary_subset_transition_129
  · exact boundary_subset_transition_130
  · exact boundary_subset_transition_131
  · exact boundary_subset_transition_132
  · exact boundary_subset_transition_133
  · exact boundary_subset_transition_134
  · exact boundary_subset_transition_135
  · exact boundary_subset_transition_136
  · exact boundary_subset_transition_137
  · exact boundary_subset_transition_138
  · exact boundary_subset_transition_139
  · exact boundary_subset_transition_140
  · exact boundary_subset_transition_141
  · exact boundary_subset_transition_142
  · exact boundary_subset_transition_143
  · exact boundary_subset_transition_144
  · exact boundary_subset_transition_145
  · exact boundary_subset_transition_146
  · exact boundary_subset_transition_147
  · exact boundary_subset_transition_148
  · exact boundary_subset_transition_149
  · exact boundary_subset_transition_150
  · exact boundary_subset_transition_151
  · exact boundary_subset_transition_152
  · exact boundary_subset_transition_153
  · exact boundary_subset_transition_154
  · exact boundary_subset_transition_155
  · exact boundary_subset_transition_156
  · exact boundary_subset_transition_157
  · exact boundary_subset_transition_158
  · exact boundary_subset_transition_159
  · exact boundary_subset_transition_160
  · exact boundary_subset_transition_161
  · exact boundary_subset_transition_162
  · exact boundary_subset_transition_163
  · exact boundary_subset_transition_164
  · exact boundary_subset_transition_165
  · exact boundary_subset_transition_166
  · exact boundary_subset_transition_167
  · exact boundary_subset_transition_168
  · exact boundary_subset_transition_169
  · exact boundary_subset_transition_170
  · exact boundary_subset_transition_171
  · exact boundary_subset_transition_172
  · exact boundary_subset_transition_173
  · exact boundary_subset_transition_174
  · exact boundary_subset_transition_175
  · exact boundary_subset_transition_176
  · exact boundary_subset_transition_177
  · exact boundary_subset_transition_178
  · exact boundary_subset_transition_179
  · exact boundary_subset_transition_180
  · exact boundary_subset_transition_181
  · exact boundary_subset_transition_182
  · exact boundary_subset_transition_183
  · exact boundary_subset_transition_184
  · exact boundary_subset_transition_185
  · exact boundary_subset_transition_186
  · exact boundary_subset_transition_187
  · exact boundary_subset_transition_188
  · exact boundary_subset_transition_189
  · exact boundary_subset_transition_190
  · exact boundary_subset_transition_191
  · exact boundary_subset_transition_192
  · exact boundary_subset_transition_193
  · exact boundary_subset_transition_194
  · exact boundary_subset_transition_195
  · exact boundary_subset_transition_196
  · exact boundary_subset_transition_197
  · exact boundary_subset_transition_198
  · exact boundary_subset_transition_199
  · exact boundary_subset_transition_200
  · exact boundary_subset_transition_201
  · exact boundary_subset_transition_202
  · exact boundary_subset_transition_203
  · exact boundary_subset_transition_204
  · exact boundary_subset_transition_205
  · exact boundary_subset_transition_206
  · exact boundary_subset_transition_207
  · exact boundary_subset_transition_208
  · exact boundary_subset_transition_209
  · exact boundary_subset_transition_210
  · exact boundary_subset_transition_211
  · exact boundary_subset_transition_212
  · exact boundary_subset_transition_213
  · exact boundary_subset_transition_214
  · exact boundary_subset_transition_215
  · exact boundary_subset_transition_216
  · exact boundary_subset_transition_217
  · exact boundary_subset_transition_218
  · exact boundary_subset_transition_219
  · exact boundary_subset_transition_220
  · exact boundary_subset_transition_221
  · exact boundary_subset_transition_222
  · exact boundary_subset_transition_223
  · exact boundary_subset_transition_224
  · exact boundary_subset_transition_225
  · exact boundary_subset_transition_226
  · exact boundary_subset_transition_227
  · exact boundary_subset_transition_228
  · exact boundary_subset_transition_229
  · exact boundary_subset_transition_230
  · exact boundary_subset_transition_231
  · exact boundary_subset_transition_232
  · exact boundary_subset_transition_233
  · exact boundary_subset_transition_234
  · exact boundary_subset_transition_235

theorem boundarySubset_step (q : BoundaryId) (a : Bool) :
    leftPost (boundarySubset q) a = boundarySubset (boundaryTransition q a) := by
  have hq := transitionCheck_all q
  cases a
  · exact hq.1
  · exact hq.2

theorem initial_subset_eq_root :
    boundarySubset initialBoundaryId = rootSubset := by decide +kernel

theorem empty_subset_eq_empty :
    boundarySubset emptyBoundaryId = (∅ : Finset BoundaryState) := by decide +kernel

def dfaRun (w : List Bool) : BoundaryId :=
  w.foldl (fun q a => boundaryTransition q a) initialBoundaryId

def dfaRunAt (d : Digits) : ℕ → BoundaryId
  | 0 => initialBoundaryId
  | n + 1 => boundaryTransition (dfaRunAt d n) (d n)

theorem fold_boundary_subset_eq
    (q : BoundaryId) (S : Finset BoundaryState)
    (hS : boundarySubset q = S) (w : List Bool) :
    boundarySubset (w.foldl (fun q a => boundaryTransition q a) q) =
      w.foldl (fun S a => leftPost S a) S := by
  induction w generalizing q S with
  | nil => simpa
  | cons a w ih =>
    simp only [List.foldl]
    apply ih
    rw [← boundarySubset_step, hS]

theorem dfaRun_leftRun (w : List Bool) :
    boundarySubset (dfaRun w) = leftRun w := by
  unfold dfaRun RauzyN4.R148BoundaryObserver.leftRun
  exact fold_boundary_subset_eq initialBoundaryId rootSubset
    initial_subset_eq_root w

theorem dfaRunAt_leftRunAt (d : Digits) : ∀ n : ℕ,
    boundarySubset (dfaRunAt d n) = leftRunAt d n := by
  intro n
  induction n with
  | zero =>
      simpa [dfaRunAt, RauzyN4.R148BoundaryObserver.leftRunAt] using
        initial_subset_eq_root
  | succ n ih =>
      change boundarySubset (boundaryTransition (dfaRunAt d n) (d n)) =
        leftPost (leftRunAt d n) (d n)
      rw [← boundarySubset_step, ih]

theorem dfaRun_empty_implies_leftRun_empty
    (w : List Bool) (h : dfaRun w = emptyBoundaryId) :
    leftRun w = (∅ : Finset BoundaryState) := by
  have hEq := dfaRun_leftRun w
  rw [h, empty_subset_eq_empty] at hEq
  exact hEq.symm

theorem dfaRunAt_empty_implies_leftRunAt_empty
    (d : Digits) (n : ℕ) (h : dfaRunAt d n = emptyBoundaryId) :
    leftRunAt d n = (∅ : Finset BoundaryState) := by
  have hEq := dfaRunAt_leftRunAt d n
  rw [h, empty_subset_eq_empty] at hEq
  exact hEq.symm

end RauzyN4.R148BoundarySubsetSemantics
