import RauzyN4.ColouredArcHomeomorphs

/-! Exact type partition of the declared common-point catalogue. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Classification
open Data FiniteData
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def pairIds : Finset StateId := {0,1,2,3,4,5,6,8,9,10,12,13,15,16,17,19,21,22,23,26,27,28,30,31,33,34,35,37,38,40,42,44,45,46,47,50,51,53}
def arcIds : Finset StateId := Finset.univ.image ArcData.arcId

def partition (s : StateId) : Prop :=
  0<rank s ∨ s ∈ singletonIds ∨ (∃ i : Fin 4,doubleId i=s) ∨ s ∈ arcIds ∨ s ∈ pairIds
instance (s : StateId) : Decidable (partition s) := by unfold partition arcIds; infer_instance

private theorem partition_000 : partition 0 := by decide
private theorem partition_001 : partition 1 := by decide
private theorem partition_002 : partition 2 := by decide
private theorem partition_003 : partition 3 := by decide
private theorem partition_004 : partition 4 := by decide
private theorem partition_005 : partition 5 := by decide
private theorem partition_006 : partition 6 := by decide
private theorem partition_007 : partition 7 := by decide
private theorem partition_008 : partition 8 := by decide
private theorem partition_009 : partition 9 := by decide
private theorem partition_010 : partition 10 := by decide
private theorem partition_011 : partition 11 := by decide
private theorem partition_012 : partition 12 := by decide
private theorem partition_013 : partition 13 := by decide
private theorem partition_014 : partition 14 := by decide
private theorem partition_015 : partition 15 := by decide
private theorem partition_016 : partition 16 := by decide
private theorem partition_017 : partition 17 := by decide
private theorem partition_018 : partition 18 := by decide
private theorem partition_019 : partition 19 := by decide
private theorem partition_020 : partition 20 := by decide
private theorem partition_021 : partition 21 := by decide
private theorem partition_022 : partition 22 := by decide
private theorem partition_023 : partition 23 := by decide
private theorem partition_024 : partition 24 := by decide
private theorem partition_025 : partition 25 := by decide
private theorem partition_026 : partition 26 := by decide
private theorem partition_027 : partition 27 := by decide
private theorem partition_028 : partition 28 := by decide
private theorem partition_029 : partition 29 := by decide
private theorem partition_030 : partition 30 := by decide
private theorem partition_031 : partition 31 := by decide
private theorem partition_032 : partition 32 := by decide
private theorem partition_033 : partition 33 := by decide
private theorem partition_034 : partition 34 := by decide
private theorem partition_035 : partition 35 := by decide
private theorem partition_036 : partition 36 := by decide
private theorem partition_037 : partition 37 := by decide
private theorem partition_038 : partition 38 := by decide
private theorem partition_039 : partition 39 := by decide
private theorem partition_040 : partition 40 := by decide
private theorem partition_041 : partition 41 := by decide
private theorem partition_042 : partition 42 := by decide
private theorem partition_043 : partition 43 := by decide
private theorem partition_044 : partition 44 := by decide
private theorem partition_045 : partition 45 := by decide
private theorem partition_046 : partition 46 := by decide
private theorem partition_047 : partition 47 := by decide
private theorem partition_048 : partition 48 := by decide
private theorem partition_049 : partition 49 := by decide
private theorem partition_050 : partition 50 := by decide
private theorem partition_051 : partition 51 := by decide
private theorem partition_052 : partition 52 := by decide
private theorem partition_053 : partition 53 := by decide
private theorem partition_054 : partition 54 := by decide
private theorem partition_055 : partition 55 := by decide
private theorem partition_056 : partition 56 := by decide
private theorem partition_057 : partition 57 := by decide
private theorem partition_058 : partition 58 := by decide
private theorem partition_059 : partition 59 := by decide
private theorem partition_060 : partition 60 := by decide
private theorem partition_061 : partition 61 := by decide
private theorem partition_062 : partition 62 := by decide
private theorem partition_063 : partition 63 := by decide
private theorem partition_064 : partition 64 := by decide
private theorem partition_065 : partition 65 := by decide
private theorem partition_066 : partition 66 := by decide
private theorem partition_067 : partition 67 := by decide
private theorem partition_068 : partition 68 := by decide
private theorem partition_069 : partition 69 := by decide
private theorem partition_070 : partition 70 := by decide
private theorem partition_071 : partition 71 := by decide
private theorem partition_072 : partition 72 := by decide
private theorem partition_073 : partition 73 := by decide
private theorem partition_074 : partition 74 := by decide
private theorem partition_075 : partition 75 := by decide
private theorem partition_076 : partition 76 := by decide
private theorem partition_077 : partition 77 := by decide
private theorem partition_078 : partition 78 := by decide
private theorem partition_079 : partition 79 := by decide
private theorem partition_080 : partition 80 := by decide
private theorem partition_081 : partition 81 := by decide
private theorem partition_082 : partition 82 := by decide
private theorem partition_083 : partition 83 := by decide
private theorem partition_084 : partition 84 := by decide
private theorem partition_085 : partition 85 := by decide
private theorem partition_086 : partition 86 := by decide
private theorem partition_087 : partition 87 := by decide
private theorem partition_088 : partition 88 := by decide
private theorem partition_089 : partition 89 := by decide
private theorem partition_090 : partition 90 := by decide
private theorem partition_091 : partition 91 := by decide
private theorem partition_092 : partition 92 := by decide
private theorem partition_093 : partition 93 := by decide
private theorem partition_094 : partition 94 := by decide
private theorem partition_095 : partition 95 := by decide
private theorem partition_096 : partition 96 := by decide
private theorem partition_097 : partition 97 := by decide
private theorem partition_098 : partition 98 := by decide
private theorem partition_099 : partition 99 := by decide
private theorem partition_100 : partition 100 := by decide
private theorem partition_101 : partition 101 := by decide
private theorem partition_102 : partition 102 := by decide
private theorem partition_103 : partition 103 := by decide
private theorem partition_104 : partition 104 := by decide
private theorem partition_105 : partition 105 := by decide
private theorem partition_106 : partition 106 := by decide
private theorem partition_107 : partition 107 := by decide
private theorem partition_108 : partition 108 := by decide
private theorem partition_109 : partition 109 := by decide
private theorem partition_110 : partition 110 := by decide
private theorem partition_111 : partition 111 := by decide
private theorem partition_112 : partition 112 := by decide
private theorem partition_113 : partition 113 := by decide
private theorem partition_114 : partition 114 := by decide
private theorem partition_115 : partition 115 := by decide
private theorem partition_116 : partition 116 := by decide
private theorem partition_117 : partition 117 := by decide
private theorem partition_118 : partition 118 := by decide
private theorem partition_119 : partition 119 := by decide
private theorem partition_120 : partition 120 := by decide
private theorem partition_121 : partition 121 := by decide
private theorem partition_122 : partition 122 := by decide
private theorem partition_123 : partition 123 := by decide
private theorem partition_124 : partition 124 := by decide
private theorem partition_125 : partition 125 := by decide
private theorem partition_126 : partition 126 := by decide
private theorem partition_127 : partition 127 := by decide
private theorem partition_128 : partition 128 := by decide
private theorem partition_129 : partition 129 := by decide
private theorem partition_130 : partition 130 := by decide
private theorem partition_131 : partition 131 := by decide
private theorem partition_132 : partition 132 := by decide
private theorem partition_133 : partition 133 := by decide
private theorem partition_134 : partition 134 := by decide
private theorem partition_135 : partition 135 := by decide
private theorem partition_136 : partition 136 := by decide
private theorem partition_137 : partition 137 := by decide
private theorem partition_138 : partition 138 := by decide
private theorem partition_139 : partition 139 := by decide
private theorem partition_140 : partition 140 := by decide
private theorem partition_141 : partition 141 := by decide
private theorem partition_142 : partition 142 := by decide
private theorem partition_143 : partition 143 := by decide
private theorem partition_144 : partition 144 := by decide
private theorem partition_145 : partition 145 := by decide
private theorem partition_146 : partition 146 := by decide
private theorem partition_147 : partition 147 := by decide
private theorem partition_148 : partition 148 := by decide
private theorem partition_149 : partition 149 := by decide
private theorem partition_150 : partition 150 := by decide
private theorem partition_151 : partition 151 := by decide
private theorem partition_152 : partition 152 := by decide
private theorem partition_153 : partition 153 := by decide
private theorem partition_154 : partition 154 := by decide
private theorem partition_155 : partition 155 := by decide
private theorem partition_156 : partition 156 := by decide
private theorem partition_157 : partition 157 := by decide
private theorem partition_158 : partition 158 := by decide
private theorem partition_159 : partition 159 := by decide
private theorem partition_160 : partition 160 := by decide
private theorem partition_161 : partition 161 := by decide
private theorem partition_162 : partition 162 := by decide
private theorem partition_163 : partition 163 := by decide
private theorem partition_164 : partition 164 := by decide
private theorem partition_165 : partition 165 := by decide
private theorem partition_166 : partition 166 := by decide
private theorem partition_167 : partition 167 := by decide
private theorem partition_168 : partition 168 := by decide
private theorem partition_169 : partition 169 := by decide
private theorem partition_170 : partition 170 := by decide
private theorem partition_171 : partition 171 := by decide
private theorem partition_172 : partition 172 := by decide
private theorem partition_173 : partition 173 := by decide
private theorem partition_174 : partition 174 := by decide
private theorem partition_175 : partition 175 := by decide
private theorem partition_176 : partition 176 := by decide
private theorem partition_177 : partition 177 := by decide
private theorem partition_178 : partition 178 := by decide
private theorem partition_179 : partition 179 := by decide
private theorem partition_180 : partition 180 := by decide
private theorem partition_181 : partition 181 := by decide
private theorem partition_182 : partition 182 := by decide
private theorem partition_183 : partition 183 := by decide
private theorem partition_184 : partition 184 := by decide
private theorem partition_185 : partition 185 := by decide
private theorem partition_186 : partition 186 := by decide
private theorem partition_187 : partition 187 := by decide
private theorem partition_188 : partition 188 := by decide
private theorem partition_189 : partition 189 := by decide
private theorem partition_190 : partition 190 := by decide
private theorem partition_191 : partition 191 := by decide
private theorem partition_192 : partition 192 := by decide
private theorem partition_193 : partition 193 := by decide
private theorem partition_194 : partition 194 := by decide
private theorem partition_195 : partition 195 := by decide
private theorem partition_196 : partition 196 := by decide
private theorem partition_197 : partition 197 := by decide
private theorem partition_198 : partition 198 := by decide
private theorem partition_199 : partition 199 := by decide
private theorem partition_200 : partition 200 := by decide
private theorem partition_201 : partition 201 := by decide
private theorem partition_202 : partition 202 := by decide
private theorem partition_203 : partition 203 := by decide
private theorem partition_204 : partition 204 := by decide
private theorem partition_205 : partition 205 := by decide
private theorem partition_206 : partition 206 := by decide
private theorem partition_207 : partition 207 := by decide
private theorem partition_208 : partition 208 := by decide
private theorem partition_209 : partition 209 := by decide
private theorem partition_210 : partition 210 := by decide
private theorem partition_211 : partition 211 := by decide
private theorem partition_212 : partition 212 := by decide
private theorem partition_213 : partition 213 := by decide
private theorem partition_214 : partition 214 := by decide
private theorem partition_215 : partition 215 := by decide
private theorem partition_216 : partition 216 := by decide
private theorem partition_217 : partition 217 := by decide
private theorem partition_218 : partition 218 := by decide
private theorem partition_219 : partition 219 := by decide
private theorem partition_220 : partition 220 := by decide
private theorem partition_221 : partition 221 := by decide
private theorem partition_222 : partition 222 := by decide
private theorem partition_223 : partition 223 := by decide
private theorem partition_224 : partition 224 := by decide
private theorem partition_225 : partition 225 := by decide
private theorem partition_226 : partition 226 := by decide
private theorem partition_227 : partition 227 := by decide
private theorem partition_228 : partition 228 := by decide
private theorem partition_229 : partition 229 := by decide
private theorem partition_230 : partition 230 := by decide
private theorem partition_231 : partition 231 := by decide
private theorem partition_232 : partition 232 := by decide
private theorem partition_233 : partition 233 := by decide
private theorem partition_234 : partition 234 := by decide
private theorem partition_235 : partition 235 := by decide
private theorem partition_236 : partition 236 := by decide
private theorem partition_237 : partition 237 := by decide
private theorem partition_238 : partition 238 := by decide
private theorem partition_239 : partition 239 := by decide
private theorem partition_240 : partition 240 := by decide
private theorem partition_241 : partition 241 := by decide
private theorem partition_242 : partition 242 := by decide
private theorem partition_243 : partition 243 := by decide
private theorem partition_244 : partition 244 := by decide
private theorem partition_245 : partition 245 := by decide
private theorem partition_246 : partition 246 := by decide
private theorem partition_247 : partition 247 := by decide
private theorem partition_248 : partition 248 := by decide
private theorem partition_249 : partition 249 := by decide
private theorem partition_250 : partition 250 := by decide
private theorem partition_251 : partition 251 := by decide
private theorem partition_252 : partition 252 := by decide
private theorem partition_253 : partition 253 := by decide
private theorem partition_254 : partition 254 := by decide
private theorem partition_255 : partition 255 := by decide
private theorem partition_256 : partition 256 := by decide
private theorem partition_257 : partition 257 := by decide
private theorem partition_258 : partition 258 := by decide
private theorem partition_259 : partition 259 := by decide
private theorem partition_260 : partition 260 := by decide
private theorem partition_261 : partition 261 := by decide
private theorem partition_262 : partition 262 := by decide
private theorem partition_263 : partition 263 := by decide
private theorem partition_264 : partition 264 := by decide
private theorem partition_265 : partition 265 := by decide
private theorem partition_266 : partition 266 := by decide
private theorem partition_267 : partition 267 := by decide
private theorem partition_268 : partition 268 := by decide
private theorem partition_269 : partition 269 := by decide
private theorem partition_270 : partition 270 := by decide
private theorem partition_271 : partition 271 := by decide
private theorem partition_272 : partition 272 := by decide
private theorem partition_273 : partition 273 := by decide
private theorem partition_274 : partition 274 := by decide
private theorem partition_275 : partition 275 := by decide
private theorem partition_276 : partition 276 := by decide
private theorem partition_277 : partition 277 := by decide
private theorem partition_278 : partition 278 := by decide
private theorem partition_279 : partition 279 := by decide
private theorem partition_280 : partition 280 := by decide
private theorem partition_281 : partition 281 := by decide
private theorem partition_282 : partition 282 := by decide
private theorem partition_283 : partition 283 := by decide
private theorem partition_284 : partition 284 := by decide
private theorem partition_285 : partition 285 := by decide
private theorem partition_286 : partition 286 := by decide
private theorem partition_287 : partition 287 := by decide
private theorem partition_288 : partition 288 := by decide
private theorem partition_289 : partition 289 := by decide
private theorem partition_290 : partition 290 := by decide
private theorem partition_291 : partition 291 := by decide
private theorem partition_292 : partition 292 := by decide
private theorem partition_293 : partition 293 := by decide
private theorem partition_294 : partition 294 := by decide
private theorem partition_295 : partition 295 := by decide
private theorem partition_296 : partition 296 := by decide
private theorem partition_297 : partition 297 := by decide
private theorem partition_298 : partition 298 := by decide
private theorem partition_299 : partition 299 := by decide
private theorem partition_300 : partition 300 := by decide
private theorem partition_301 : partition 301 := by decide
private theorem partition_302 : partition 302 := by decide
private theorem partition_303 : partition 303 := by decide
private theorem partition_304 : partition 304 := by decide
private theorem partition_305 : partition 305 := by decide
private theorem partition_306 : partition 306 := by decide
private theorem partition_307 : partition 307 := by decide
private theorem partition_308 : partition 308 := by decide
private theorem partition_309 : partition 309 := by decide
private theorem partition_310 : partition 310 := by decide
private theorem partition_311 : partition 311 := by decide
private theorem partition_312 : partition 312 := by decide
private theorem partition_313 : partition 313 := by decide
private theorem partition_314 : partition 314 := by decide
private theorem partition_315 : partition 315 := by decide
private theorem partition_316 : partition 316 := by decide
private theorem partition_317 : partition 317 := by decide
private theorem partition_318 : partition 318 := by decide
private theorem partition_319 : partition 319 := by decide
private theorem partition_320 : partition 320 := by decide
private theorem partition_321 : partition 321 := by decide
private theorem partition_322 : partition 322 := by decide
private theorem partition_323 : partition 323 := by decide
private theorem partition_324 : partition 324 := by decide
private theorem partition_325 : partition 325 := by decide
private theorem partition_326 : partition 326 := by decide
private theorem partition_327 : partition 327 := by decide
private theorem partition_328 : partition 328 := by decide
private theorem partition_329 : partition 329 := by decide
private theorem partition_330 : partition 330 := by decide
private theorem partition_331 : partition 331 := by decide
private theorem partition_332 : partition 332 := by decide
private theorem partition_333 : partition 333 := by decide
private theorem partition_334 : partition 334 := by decide
private theorem partition_335 : partition 335 := by decide
private theorem partition_336 : partition 336 := by decide
private theorem partition_337 : partition 337 := by decide
private theorem partition_338 : partition 338 := by decide
private theorem partition_339 : partition 339 := by decide
private theorem partition_340 : partition 340 := by decide
private theorem partition_341 : partition 341 := by decide
private theorem partition_342 : partition 342 := by decide
private theorem partition_343 : partition 343 := by decide
private theorem partition_344 : partition 344 := by decide
private theorem partition_345 : partition 345 := by decide
private theorem partition_346 : partition 346 := by decide
private theorem partition_347 : partition 347 := by decide
private theorem partition_348 : partition 348 := by decide
private theorem partition_349 : partition 349 := by decide
private theorem partition_350 : partition 350 := by decide
private theorem partition_351 : partition 351 := by decide
private theorem partition_352 : partition 352 := by decide
private theorem partition_353 : partition 353 := by decide
private theorem partition_354 : partition 354 := by decide
private theorem partition_355 : partition 355 := by decide
private theorem partition_356 : partition 356 := by decide
private theorem partition_357 : partition 357 := by decide
private theorem partition_358 : partition 358 := by decide
private theorem partition_359 : partition 359 := by decide
private theorem partition_360 : partition 360 := by decide
private theorem partition_361 : partition 361 := by decide
private theorem partition_362 : partition 362 := by decide
private theorem partition_363 : partition 363 := by decide
private theorem partition_364 : partition 364 := by decide
private theorem partition_365 : partition 365 := by decide
private theorem partition_366 : partition 366 := by decide
private theorem partition_367 : partition 367 := by decide
private theorem partition_368 : partition 368 := by decide
private theorem partition_369 : partition 369 := by decide
private theorem partition_370 : partition 370 := by decide
private theorem partition_371 : partition 371 := by decide
private theorem partition_372 : partition 372 := by decide
private theorem partition_373 : partition 373 := by decide
private theorem partition_374 : partition 374 := by decide
private theorem partition_375 : partition 375 := by decide
private theorem partition_376 : partition 376 := by decide
private theorem partition_377 : partition 377 := by decide
private theorem partition_378 : partition 378 := by decide
private theorem partition_379 : partition 379 := by decide
private theorem partition_380 : partition 380 := by decide
private theorem partition_381 : partition 381 := by decide
private theorem partition_382 : partition 382 := by decide
private theorem partition_383 : partition 383 := by decide
private theorem partition_384 : partition 384 := by decide
private theorem partition_385 : partition 385 := by decide
private theorem partition_386 : partition 386 := by decide
private theorem partition_387 : partition 387 := by decide
private theorem partition_388 : partition 388 := by decide
private theorem partition_389 : partition 389 := by decide
private theorem partition_390 : partition 390 := by decide
private theorem partition_391 : partition 391 := by decide
private theorem partition_392 : partition 392 := by decide
private theorem partition_393 : partition 393 := by decide
private theorem partition_394 : partition 394 := by decide
private theorem partition_395 : partition 395 := by decide
private theorem partition_396 : partition 396 := by decide
private theorem partition_397 : partition 397 := by decide
private theorem partition_398 : partition 398 := by decide
private theorem partition_399 : partition 399 := by decide
private theorem partition_400 : partition 400 := by decide
private theorem partition_401 : partition 401 := by decide
private theorem partition_402 : partition 402 := by decide
private theorem partition_403 : partition 403 := by decide
private theorem partition_404 : partition 404 := by decide
private theorem partition_405 : partition 405 := by decide
private theorem partition_406 : partition 406 := by decide
private theorem partition_407 : partition 407 := by decide
private theorem partition_408 : partition 408 := by decide
private theorem partition_409 : partition 409 := by decide
private theorem partition_410 : partition 410 := by decide
private theorem partition_411 : partition 411 := by decide
private theorem partition_412 : partition 412 := by decide
private theorem partition_413 : partition 413 := by decide
private theorem partition_414 : partition 414 := by decide
private theorem partition_415 : partition 415 := by decide
private theorem partition_416 : partition 416 := by decide
private theorem partition_417 : partition 417 := by decide
private theorem partition_418 : partition 418 := by decide
private theorem partition_419 : partition 419 := by decide
private theorem partition_420 : partition 420 := by decide
private theorem partition_421 : partition 421 := by decide
private theorem partition_422 : partition 422 := by decide
private theorem partition_423 : partition 423 := by decide
private theorem partition_424 : partition 424 := by decide
private theorem partition_425 : partition 425 := by decide
private theorem partition_426 : partition 426 := by decide
private theorem partition_427 : partition 427 := by decide
private theorem partition_428 : partition 428 := by decide
private theorem partition_429 : partition 429 := by decide
private theorem partition_430 : partition 430 := by decide
private theorem partition_431 : partition 431 := by decide
private theorem partition_432 : partition 432 := by decide
private theorem partition_433 : partition 433 := by decide
private theorem partition_434 : partition 434 := by decide
private theorem partition_435 : partition 435 := by decide
private theorem partition_436 : partition 436 := by decide
private theorem partition_437 : partition 437 := by decide
private theorem partition_438 : partition 438 := by decide
private theorem partition_439 : partition 439 := by decide
private theorem partition_440 : partition 440 := by decide

theorem catalogue_partition (s : StateId) : partition s := by
  fin_cases s
  · exact partition_000
  · exact partition_001
  · exact partition_002
  · exact partition_003
  · exact partition_004
  · exact partition_005
  · exact partition_006
  · exact partition_007
  · exact partition_008
  · exact partition_009
  · exact partition_010
  · exact partition_011
  · exact partition_012
  · exact partition_013
  · exact partition_014
  · exact partition_015
  · exact partition_016
  · exact partition_017
  · exact partition_018
  · exact partition_019
  · exact partition_020
  · exact partition_021
  · exact partition_022
  · exact partition_023
  · exact partition_024
  · exact partition_025
  · exact partition_026
  · exact partition_027
  · exact partition_028
  · exact partition_029
  · exact partition_030
  · exact partition_031
  · exact partition_032
  · exact partition_033
  · exact partition_034
  · exact partition_035
  · exact partition_036
  · exact partition_037
  · exact partition_038
  · exact partition_039
  · exact partition_040
  · exact partition_041
  · exact partition_042
  · exact partition_043
  · exact partition_044
  · exact partition_045
  · exact partition_046
  · exact partition_047
  · exact partition_048
  · exact partition_049
  · exact partition_050
  · exact partition_051
  · exact partition_052
  · exact partition_053
  · exact partition_054
  · exact partition_055
  · exact partition_056
  · exact partition_057
  · exact partition_058
  · exact partition_059
  · exact partition_060
  · exact partition_061
  · exact partition_062
  · exact partition_063
  · exact partition_064
  · exact partition_065
  · exact partition_066
  · exact partition_067
  · exact partition_068
  · exact partition_069
  · exact partition_070
  · exact partition_071
  · exact partition_072
  · exact partition_073
  · exact partition_074
  · exact partition_075
  · exact partition_076
  · exact partition_077
  · exact partition_078
  · exact partition_079
  · exact partition_080
  · exact partition_081
  · exact partition_082
  · exact partition_083
  · exact partition_084
  · exact partition_085
  · exact partition_086
  · exact partition_087
  · exact partition_088
  · exact partition_089
  · exact partition_090
  · exact partition_091
  · exact partition_092
  · exact partition_093
  · exact partition_094
  · exact partition_095
  · exact partition_096
  · exact partition_097
  · exact partition_098
  · exact partition_099
  · exact partition_100
  · exact partition_101
  · exact partition_102
  · exact partition_103
  · exact partition_104
  · exact partition_105
  · exact partition_106
  · exact partition_107
  · exact partition_108
  · exact partition_109
  · exact partition_110
  · exact partition_111
  · exact partition_112
  · exact partition_113
  · exact partition_114
  · exact partition_115
  · exact partition_116
  · exact partition_117
  · exact partition_118
  · exact partition_119
  · exact partition_120
  · exact partition_121
  · exact partition_122
  · exact partition_123
  · exact partition_124
  · exact partition_125
  · exact partition_126
  · exact partition_127
  · exact partition_128
  · exact partition_129
  · exact partition_130
  · exact partition_131
  · exact partition_132
  · exact partition_133
  · exact partition_134
  · exact partition_135
  · exact partition_136
  · exact partition_137
  · exact partition_138
  · exact partition_139
  · exact partition_140
  · exact partition_141
  · exact partition_142
  · exact partition_143
  · exact partition_144
  · exact partition_145
  · exact partition_146
  · exact partition_147
  · exact partition_148
  · exact partition_149
  · exact partition_150
  · exact partition_151
  · exact partition_152
  · exact partition_153
  · exact partition_154
  · exact partition_155
  · exact partition_156
  · exact partition_157
  · exact partition_158
  · exact partition_159
  · exact partition_160
  · exact partition_161
  · exact partition_162
  · exact partition_163
  · exact partition_164
  · exact partition_165
  · exact partition_166
  · exact partition_167
  · exact partition_168
  · exact partition_169
  · exact partition_170
  · exact partition_171
  · exact partition_172
  · exact partition_173
  · exact partition_174
  · exact partition_175
  · exact partition_176
  · exact partition_177
  · exact partition_178
  · exact partition_179
  · exact partition_180
  · exact partition_181
  · exact partition_182
  · exact partition_183
  · exact partition_184
  · exact partition_185
  · exact partition_186
  · exact partition_187
  · exact partition_188
  · exact partition_189
  · exact partition_190
  · exact partition_191
  · exact partition_192
  · exact partition_193
  · exact partition_194
  · exact partition_195
  · exact partition_196
  · exact partition_197
  · exact partition_198
  · exact partition_199
  · exact partition_200
  · exact partition_201
  · exact partition_202
  · exact partition_203
  · exact partition_204
  · exact partition_205
  · exact partition_206
  · exact partition_207
  · exact partition_208
  · exact partition_209
  · exact partition_210
  · exact partition_211
  · exact partition_212
  · exact partition_213
  · exact partition_214
  · exact partition_215
  · exact partition_216
  · exact partition_217
  · exact partition_218
  · exact partition_219
  · exact partition_220
  · exact partition_221
  · exact partition_222
  · exact partition_223
  · exact partition_224
  · exact partition_225
  · exact partition_226
  · exact partition_227
  · exact partition_228
  · exact partition_229
  · exact partition_230
  · exact partition_231
  · exact partition_232
  · exact partition_233
  · exact partition_234
  · exact partition_235
  · exact partition_236
  · exact partition_237
  · exact partition_238
  · exact partition_239
  · exact partition_240
  · exact partition_241
  · exact partition_242
  · exact partition_243
  · exact partition_244
  · exact partition_245
  · exact partition_246
  · exact partition_247
  · exact partition_248
  · exact partition_249
  · exact partition_250
  · exact partition_251
  · exact partition_252
  · exact partition_253
  · exact partition_254
  · exact partition_255
  · exact partition_256
  · exact partition_257
  · exact partition_258
  · exact partition_259
  · exact partition_260
  · exact partition_261
  · exact partition_262
  · exact partition_263
  · exact partition_264
  · exact partition_265
  · exact partition_266
  · exact partition_267
  · exact partition_268
  · exact partition_269
  · exact partition_270
  · exact partition_271
  · exact partition_272
  · exact partition_273
  · exact partition_274
  · exact partition_275
  · exact partition_276
  · exact partition_277
  · exact partition_278
  · exact partition_279
  · exact partition_280
  · exact partition_281
  · exact partition_282
  · exact partition_283
  · exact partition_284
  · exact partition_285
  · exact partition_286
  · exact partition_287
  · exact partition_288
  · exact partition_289
  · exact partition_290
  · exact partition_291
  · exact partition_292
  · exact partition_293
  · exact partition_294
  · exact partition_295
  · exact partition_296
  · exact partition_297
  · exact partition_298
  · exact partition_299
  · exact partition_300
  · exact partition_301
  · exact partition_302
  · exact partition_303
  · exact partition_304
  · exact partition_305
  · exact partition_306
  · exact partition_307
  · exact partition_308
  · exact partition_309
  · exact partition_310
  · exact partition_311
  · exact partition_312
  · exact partition_313
  · exact partition_314
  · exact partition_315
  · exact partition_316
  · exact partition_317
  · exact partition_318
  · exact partition_319
  · exact partition_320
  · exact partition_321
  · exact partition_322
  · exact partition_323
  · exact partition_324
  · exact partition_325
  · exact partition_326
  · exact partition_327
  · exact partition_328
  · exact partition_329
  · exact partition_330
  · exact partition_331
  · exact partition_332
  · exact partition_333
  · exact partition_334
  · exact partition_335
  · exact partition_336
  · exact partition_337
  · exact partition_338
  · exact partition_339
  · exact partition_340
  · exact partition_341
  · exact partition_342
  · exact partition_343
  · exact partition_344
  · exact partition_345
  · exact partition_346
  · exact partition_347
  · exact partition_348
  · exact partition_349
  · exact partition_350
  · exact partition_351
  · exact partition_352
  · exact partition_353
  · exact partition_354
  · exact partition_355
  · exact partition_356
  · exact partition_357
  · exact partition_358
  · exact partition_359
  · exact partition_360
  · exact partition_361
  · exact partition_362
  · exact partition_363
  · exact partition_364
  · exact partition_365
  · exact partition_366
  · exact partition_367
  · exact partition_368
  · exact partition_369
  · exact partition_370
  · exact partition_371
  · exact partition_372
  · exact partition_373
  · exact partition_374
  · exact partition_375
  · exact partition_376
  · exact partition_377
  · exact partition_378
  · exact partition_379
  · exact partition_380
  · exact partition_381
  · exact partition_382
  · exact partition_383
  · exact partition_384
  · exact partition_385
  · exact partition_386
  · exact partition_387
  · exact partition_388
  · exact partition_389
  · exact partition_390
  · exact partition_391
  · exact partition_392
  · exact partition_393
  · exact partition_394
  · exact partition_395
  · exact partition_396
  · exact partition_397
  · exact partition_398
  · exact partition_399
  · exact partition_400
  · exact partition_401
  · exact partition_402
  · exact partition_403
  · exact partition_404
  · exact partition_405
  · exact partition_406
  · exact partition_407
  · exact partition_408
  · exact partition_409
  · exact partition_410
  · exact partition_411
  · exact partition_412
  · exact partition_413
  · exact partition_414
  · exact partition_415
  · exact partition_416
  · exact partition_417
  · exact partition_418
  · exact partition_419
  · exact partition_420
  · exact partition_421
  · exact partition_422
  · exact partition_423
  · exact partition_424
  · exact partition_425
  · exact partition_426
  · exact partition_427
  · exact partition_428
  · exact partition_429
  · exact partition_430
  · exact partition_431
  · exact partition_432
  · exact partition_433
  · exact partition_434
  · exact partition_435
  · exact partition_436
  · exact partition_437
  · exact partition_438
  · exact partition_439
  · exact partition_440

theorem pair_length : ∀ s ∈ pairIds,(config s).length=2 := by decide
theorem arc_length : ∀ s : ArcData.ArcId,(config (ArcData.arcId s)).length=3 := by decide
theorem arcs_injective : Function.Injective ArcData.arcId := by decide
theorem arcIds_card : arcIds.card=68 := by decide
theorem pairIds_card : pairIds.card=38 := by decide
theorem singletonIds_card : singletonIds.toFinset.card=323 := by decide
theorem rejected_count : (Finset.univ.filter (fun s : StateId => 0<rank s)).card=8 := by decide
theorem catalogue_live_count : (Finset.univ.filter (fun s : StateId => rank s=0)).card=433 := by decide

end RauzyN4.Coloured.Common.Classification
