import RauzyN4.R148GoodLookupData

/-! Kernel certificate assembly for the complete Good lookup tree.

Good-route JSON SHA256: 0e14e2d59c08fbe7ae22dda8c2b8c7cee919ae8c6320ba92f907b120b32addcd
Every chunk theorem below is a separate <=32-leaf `decide +kernel`
unit.  The top-level proof only composes those chunk theorems and
never re-runs a 20,249-leaf decision in one expression.
-/
noncomputable section
namespace RauzyN4.R148GoodLookupDataCertificate
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open RauzyN4.R148GoodRouteCertificate
open RauzyN4.R148GoodLookupData

def targetCertificate
    (lookup : ℕ → Option GoodRow) (row : GoodRow) : Prop :=
  match lookup (productNode row.target) with
  | none => False
  | some next => next.source = row.target ∧ next.distance = row.targetDistance

def leafCertificate
    (lookup : ℕ → Option GoodRow) (key : ℕ) (row : GoodRow) : Prop :=
  key = productNode row.source ∧ lookup key = some row ∧ GoodRow.localCheck row ∧
    (row.distance = 0 ∨ targetCertificate lookup row)

def treeCertificate (lookup : ℕ → Option GoodRow) :
    GoodLookupTree → Prop
  | .empty => True
  | .leaf key row => leafCertificate lookup key row
  | .branch _ left right =>
      treeCertificate lookup left ∧ treeCertificate lookup right

instance targetCertificateDecidable (lookup : ℕ → Option GoodRow) (row : GoodRow) :
    Decidable (targetCertificate lookup row) := by
  unfold targetCertificate
  split <;> infer_instance

instance leafCertificateDecidable (lookup : ℕ → Option GoodRow) (key : ℕ) (row : GoodRow) :
    Decidable (leafCertificate lookup key row) := by
  unfold leafCertificate
  infer_instance

instance treeCertificateDecidable (lookup : ℕ → Option GoodRow) :
    (tree : GoodLookupTree) → Decidable (treeCertificate lookup tree)
  | .empty => isTrue True.intro
  | .leaf key row => leafCertificateDecidable lookup key row
  | .branch _ left right =>
      @instDecidableAnd _ _ (treeCertificateDecidable lookup left)
        (treeCertificateDecidable lookup right)

theorem treeCertificate_branch
    {lookup : ℕ → Option GoodRow} {pivot : ℕ} {left right : GoodLookupTree}
    (hl : treeCertificate lookup left) (hr : treeCertificate lookup right) :
    treeCertificate lookup (.branch pivot left right) := by
  exact ⟨hl, hr⟩

theorem productNode_injective {p q : ProductState}
    (h : productNode p = productNode q) : p = q := by
  simp only [productNode] at h
  have hep : p.eqState.val < 128 := p.eqState.isLt
  have heq : q.eqState.val < 128 := q.eqState.isLt
  have hbp : p.boundaryId.val < 236 := p.boundaryId.isLt
  have hbq : q.boundaryId.val < 236 := q.boundaryId.isLt
  have he : p.eqState.val = q.eqState.val := by omega
  have hb : p.boundaryId.val = q.boundaryId.val := by omega
  apply ProductState.ext
  · exact Fin.ext he
  · exact Fin.ext hb

theorem tree_lookup_leafCertificate
    (lookup : ℕ → Option GoodRow) (tree : GoodLookupTree)
    (ht : treeCertificate lookup tree)
    {key : ℕ} {row : GoodRow}
    (hlookup : GoodLookupTree.lookup tree key = some row) :
    leafCertificate lookup key row := by
  induction tree generalizing key row with
  | empty =>
      simp [GoodLookupTree.lookup] at hlookup
  | leaf storedKey storedRow =>
      by_cases hk : key = storedKey
      · have hrow : storedRow = row := by
          simpa [GoodLookupTree.lookup, hk] using hlookup
        subst row
        simpa [hk, treeCertificate] using ht
      · simp [GoodLookupTree.lookup, hk] at hlookup
  | branch pivot left right ihLeft ihRight =>
      rcases ht with ⟨hLeft, hRight⟩
      by_cases hk : key < pivot
      · apply ihLeft hLeft
        simpa [GoodLookupTree.lookup, hk] using hlookup
      · apply ihRight hRight
        simpa [GoodLookupTree.lookup, hk] using hlookup

theorem goodLookupCertificate_of_treeCertificate
    (tree : GoodLookupTree)
    (hlookupTree : ∀ k, goodLookup k = GoodLookupTree.lookup tree k)
    (ht : treeCertificate goodLookup tree) :
    GoodLookupCertificate goodLookup := by
  intro p row hrow
  have hrowTree : GoodLookupTree.lookup tree (productNode p) = some row := by
    simpa only [hlookupTree] using hrow
  have hleaf := tree_lookup_leafCertificate goodLookup tree ht hrowTree
  rcases hleaf with ⟨hkey, hself, hlocal, hnext⟩
  have hsource : row.source = p := by
    apply productNode_injective
    exact hkey.symm
  refine ⟨hsource, ?_, ?_⟩
  · intro hz
    simpa only [hsource] using hlocal.1 hz
  · intro hpos
    obtain ⟨hedge, hlt⟩ := hlocal.2 hpos
    have hedge' : ProductEdge p row.target (row.leftDigit, row.rightDigit) := by
      simpa only [hsource] using hedge
    rcases hnext with hz | hnext
    · exact False.elim ((Nat.ne_of_gt hpos) hz)
    · unfold targetCertificate at hnext
      cases htarget : goodLookup (productNode row.target) with
      | none => simp [htarget] at hnext
      | some next =>
          have hnextData : next.source = row.target ∧
              next.distance = row.targetDistance := by
            simpa [htarget] using hnext
          exact ⟨hedge', hlt, next, rfl, hnextData.1, hnextData.2⟩

/-- Membership in the literal stored leaves, independently of branch routing. -/
def LeafPresent : GoodLookupTree → ℕ → GoodRow → Prop
  | .empty, _, _ => False
  | .leaf k r, key, row => key = k ∧ row = r
  | .branch _ left right, key, row =>
      LeafPresent left key row ∨ LeafPresent right key row

/-- Every stored leaf is found by the complete lookup at its own key. -/
theorem treeCertificate_self_lookup
    (lookup : ℕ → Option GoodRow) (tree : GoodLookupTree)
    (ht : treeCertificate lookup tree) {key : ℕ} {row : GoodRow}
    (hmem : LeafPresent tree key row) : lookup key = some row := by
  induction tree with
  | empty => exact False.elim hmem
  | leaf k r =>
      obtain ⟨hk, hr⟩ := hmem
      subst key
      subst row
      exact ht.2.1
  | branch pivot left right ihl ihr =>
      rcases hmem with hl | hr
      · exact ihl ht.1 hl
      · exact ihr ht.2 hr

theorem goodTreeChunkCertificate_000 :
    treeCertificate goodLookup goodTreeChunk_000 := by
  decide +kernel

theorem goodTreeChunkCertificate_001 :
    treeCertificate goodLookup goodTreeChunk_001 := by
  decide +kernel

theorem goodTreeChunkCertificate_002 :
    treeCertificate goodLookup goodTreeChunk_002 := by
  decide +kernel

theorem goodTreeChunkCertificate_003 :
    treeCertificate goodLookup goodTreeChunk_003 := by
  decide +kernel

theorem goodTreeChunkCertificate_004 :
    treeCertificate goodLookup goodTreeChunk_004 := by
  decide +kernel

theorem goodTreeChunkCertificate_005 :
    treeCertificate goodLookup goodTreeChunk_005 := by
  decide +kernel

theorem goodTreeChunkCertificate_006 :
    treeCertificate goodLookup goodTreeChunk_006 := by
  decide +kernel

theorem goodTreeChunkCertificate_007 :
    treeCertificate goodLookup goodTreeChunk_007 := by
  decide +kernel

theorem goodTreeChunkCertificate_008 :
    treeCertificate goodLookup goodTreeChunk_008 := by
  decide +kernel

theorem goodTreeChunkCertificate_009 :
    treeCertificate goodLookup goodTreeChunk_009 := by
  decide +kernel

theorem goodTreeChunkCertificate_010 :
    treeCertificate goodLookup goodTreeChunk_010 := by
  decide +kernel

theorem goodTreeChunkCertificate_011 :
    treeCertificate goodLookup goodTreeChunk_011 := by
  decide +kernel

theorem goodTreeChunkCertificate_012 :
    treeCertificate goodLookup goodTreeChunk_012 := by
  decide +kernel

theorem goodTreeChunkCertificate_013 :
    treeCertificate goodLookup goodTreeChunk_013 := by
  decide +kernel

theorem goodTreeChunkCertificate_014 :
    treeCertificate goodLookup goodTreeChunk_014 := by
  decide +kernel

theorem goodTreeChunkCertificate_015 :
    treeCertificate goodLookup goodTreeChunk_015 := by
  decide +kernel

theorem goodTreeChunkCertificate_016 :
    treeCertificate goodLookup goodTreeChunk_016 := by
  decide +kernel

theorem goodTreeChunkCertificate_017 :
    treeCertificate goodLookup goodTreeChunk_017 := by
  decide +kernel

theorem goodTreeChunkCertificate_018 :
    treeCertificate goodLookup goodTreeChunk_018 := by
  decide +kernel

theorem goodTreeChunkCertificate_019 :
    treeCertificate goodLookup goodTreeChunk_019 := by
  decide +kernel

theorem goodTreeChunkCertificate_020 :
    treeCertificate goodLookup goodTreeChunk_020 := by
  decide +kernel

theorem goodTreeChunkCertificate_021 :
    treeCertificate goodLookup goodTreeChunk_021 := by
  decide +kernel

theorem goodTreeChunkCertificate_022 :
    treeCertificate goodLookup goodTreeChunk_022 := by
  decide +kernel

theorem goodTreeChunkCertificate_023 :
    treeCertificate goodLookup goodTreeChunk_023 := by
  decide +kernel

theorem goodTreeChunkCertificate_024 :
    treeCertificate goodLookup goodTreeChunk_024 := by
  decide +kernel

theorem goodTreeChunkCertificate_025 :
    treeCertificate goodLookup goodTreeChunk_025 := by
  decide +kernel

theorem goodTreeChunkCertificate_026 :
    treeCertificate goodLookup goodTreeChunk_026 := by
  decide +kernel

theorem goodTreeChunkCertificate_027 :
    treeCertificate goodLookup goodTreeChunk_027 := by
  decide +kernel

theorem goodTreeChunkCertificate_028 :
    treeCertificate goodLookup goodTreeChunk_028 := by
  decide +kernel

theorem goodTreeChunkCertificate_029 :
    treeCertificate goodLookup goodTreeChunk_029 := by
  decide +kernel

theorem goodTreeChunkCertificate_030 :
    treeCertificate goodLookup goodTreeChunk_030 := by
  decide +kernel

theorem goodTreeChunkCertificate_031 :
    treeCertificate goodLookup goodTreeChunk_031 := by
  decide +kernel

theorem goodTreeChunkCertificate_032 :
    treeCertificate goodLookup goodTreeChunk_032 := by
  decide +kernel

theorem goodTreeChunkCertificate_033 :
    treeCertificate goodLookup goodTreeChunk_033 := by
  decide +kernel

theorem goodTreeChunkCertificate_034 :
    treeCertificate goodLookup goodTreeChunk_034 := by
  decide +kernel

theorem goodTreeChunkCertificate_035 :
    treeCertificate goodLookup goodTreeChunk_035 := by
  decide +kernel

theorem goodTreeChunkCertificate_036 :
    treeCertificate goodLookup goodTreeChunk_036 := by
  decide +kernel

theorem goodTreeChunkCertificate_037 :
    treeCertificate goodLookup goodTreeChunk_037 := by
  decide +kernel

theorem goodTreeChunkCertificate_038 :
    treeCertificate goodLookup goodTreeChunk_038 := by
  decide +kernel

theorem goodTreeChunkCertificate_039 :
    treeCertificate goodLookup goodTreeChunk_039 := by
  decide +kernel

theorem goodTreeChunkCertificate_040 :
    treeCertificate goodLookup goodTreeChunk_040 := by
  decide +kernel

theorem goodTreeChunkCertificate_041 :
    treeCertificate goodLookup goodTreeChunk_041 := by
  decide +kernel

theorem goodTreeChunkCertificate_042 :
    treeCertificate goodLookup goodTreeChunk_042 := by
  decide +kernel

theorem goodTreeChunkCertificate_043 :
    treeCertificate goodLookup goodTreeChunk_043 := by
  decide +kernel

theorem goodTreeChunkCertificate_044 :
    treeCertificate goodLookup goodTreeChunk_044 := by
  decide +kernel

theorem goodTreeChunkCertificate_045 :
    treeCertificate goodLookup goodTreeChunk_045 := by
  decide +kernel

theorem goodTreeChunkCertificate_046 :
    treeCertificate goodLookup goodTreeChunk_046 := by
  decide +kernel

theorem goodTreeChunkCertificate_047 :
    treeCertificate goodLookup goodTreeChunk_047 := by
  decide +kernel

theorem goodTreeChunkCertificate_048 :
    treeCertificate goodLookup goodTreeChunk_048 := by
  decide +kernel

theorem goodTreeChunkCertificate_049 :
    treeCertificate goodLookup goodTreeChunk_049 := by
  decide +kernel

theorem goodTreeChunkCertificate_050 :
    treeCertificate goodLookup goodTreeChunk_050 := by
  decide +kernel

theorem goodTreeChunkCertificate_051 :
    treeCertificate goodLookup goodTreeChunk_051 := by
  decide +kernel

theorem goodTreeChunkCertificate_052 :
    treeCertificate goodLookup goodTreeChunk_052 := by
  decide +kernel

theorem goodTreeChunkCertificate_053 :
    treeCertificate goodLookup goodTreeChunk_053 := by
  decide +kernel

theorem goodTreeChunkCertificate_054 :
    treeCertificate goodLookup goodTreeChunk_054 := by
  decide +kernel

theorem goodTreeChunkCertificate_055 :
    treeCertificate goodLookup goodTreeChunk_055 := by
  decide +kernel

theorem goodTreeChunkCertificate_056 :
    treeCertificate goodLookup goodTreeChunk_056 := by
  decide +kernel

theorem goodTreeChunkCertificate_057 :
    treeCertificate goodLookup goodTreeChunk_057 := by
  decide +kernel

theorem goodTreeChunkCertificate_058 :
    treeCertificate goodLookup goodTreeChunk_058 := by
  decide +kernel

theorem goodTreeChunkCertificate_059 :
    treeCertificate goodLookup goodTreeChunk_059 := by
  decide +kernel

theorem goodTreeChunkCertificate_060 :
    treeCertificate goodLookup goodTreeChunk_060 := by
  decide +kernel

theorem goodTreeChunkCertificate_061 :
    treeCertificate goodLookup goodTreeChunk_061 := by
  decide +kernel

theorem goodTreeChunkCertificate_062 :
    treeCertificate goodLookup goodTreeChunk_062 := by
  decide +kernel

theorem goodTreeChunkCertificate_063 :
    treeCertificate goodLookup goodTreeChunk_063 := by
  decide +kernel

theorem goodTreeChunkCertificate_064 :
    treeCertificate goodLookup goodTreeChunk_064 := by
  decide +kernel

theorem goodTreeChunkCertificate_065 :
    treeCertificate goodLookup goodTreeChunk_065 := by
  decide +kernel

theorem goodTreeChunkCertificate_066 :
    treeCertificate goodLookup goodTreeChunk_066 := by
  decide +kernel

theorem goodTreeChunkCertificate_067 :
    treeCertificate goodLookup goodTreeChunk_067 := by
  decide +kernel

theorem goodTreeChunkCertificate_068 :
    treeCertificate goodLookup goodTreeChunk_068 := by
  decide +kernel

theorem goodTreeChunkCertificate_069 :
    treeCertificate goodLookup goodTreeChunk_069 := by
  decide +kernel

theorem goodTreeChunkCertificate_070 :
    treeCertificate goodLookup goodTreeChunk_070 := by
  decide +kernel

theorem goodTreeChunkCertificate_071 :
    treeCertificate goodLookup goodTreeChunk_071 := by
  decide +kernel

theorem goodTreeChunkCertificate_072 :
    treeCertificate goodLookup goodTreeChunk_072 := by
  decide +kernel

theorem goodTreeChunkCertificate_073 :
    treeCertificate goodLookup goodTreeChunk_073 := by
  decide +kernel

theorem goodTreeChunkCertificate_074 :
    treeCertificate goodLookup goodTreeChunk_074 := by
  decide +kernel

theorem goodTreeChunkCertificate_075 :
    treeCertificate goodLookup goodTreeChunk_075 := by
  decide +kernel

theorem goodTreeChunkCertificate_076 :
    treeCertificate goodLookup goodTreeChunk_076 := by
  decide +kernel

theorem goodTreeChunkCertificate_077 :
    treeCertificate goodLookup goodTreeChunk_077 := by
  decide +kernel

theorem goodTreeChunkCertificate_078 :
    treeCertificate goodLookup goodTreeChunk_078 := by
  decide +kernel

theorem goodTreeChunkCertificate_079 :
    treeCertificate goodLookup goodTreeChunk_079 := by
  decide +kernel

theorem goodTreeChunkCertificate_080 :
    treeCertificate goodLookup goodTreeChunk_080 := by
  decide +kernel

theorem goodTreeChunkCertificate_081 :
    treeCertificate goodLookup goodTreeChunk_081 := by
  decide +kernel

theorem goodTreeChunkCertificate_082 :
    treeCertificate goodLookup goodTreeChunk_082 := by
  decide +kernel

theorem goodTreeChunkCertificate_083 :
    treeCertificate goodLookup goodTreeChunk_083 := by
  decide +kernel

theorem goodTreeChunkCertificate_084 :
    treeCertificate goodLookup goodTreeChunk_084 := by
  decide +kernel

theorem goodTreeChunkCertificate_085 :
    treeCertificate goodLookup goodTreeChunk_085 := by
  decide +kernel

theorem goodTreeChunkCertificate_086 :
    treeCertificate goodLookup goodTreeChunk_086 := by
  decide +kernel

theorem goodTreeChunkCertificate_087 :
    treeCertificate goodLookup goodTreeChunk_087 := by
  decide +kernel

theorem goodTreeChunkCertificate_088 :
    treeCertificate goodLookup goodTreeChunk_088 := by
  decide +kernel

theorem goodTreeChunkCertificate_089 :
    treeCertificate goodLookup goodTreeChunk_089 := by
  decide +kernel

theorem goodTreeChunkCertificate_090 :
    treeCertificate goodLookup goodTreeChunk_090 := by
  decide +kernel

theorem goodTreeChunkCertificate_091 :
    treeCertificate goodLookup goodTreeChunk_091 := by
  decide +kernel

theorem goodTreeChunkCertificate_092 :
    treeCertificate goodLookup goodTreeChunk_092 := by
  decide +kernel

theorem goodTreeChunkCertificate_093 :
    treeCertificate goodLookup goodTreeChunk_093 := by
  decide +kernel

theorem goodTreeChunkCertificate_094 :
    treeCertificate goodLookup goodTreeChunk_094 := by
  decide +kernel

theorem goodTreeChunkCertificate_095 :
    treeCertificate goodLookup goodTreeChunk_095 := by
  decide +kernel

theorem goodTreeChunkCertificate_096 :
    treeCertificate goodLookup goodTreeChunk_096 := by
  decide +kernel

theorem goodTreeChunkCertificate_097 :
    treeCertificate goodLookup goodTreeChunk_097 := by
  decide +kernel

theorem goodTreeChunkCertificate_098 :
    treeCertificate goodLookup goodTreeChunk_098 := by
  decide +kernel

theorem goodTreeChunkCertificate_099 :
    treeCertificate goodLookup goodTreeChunk_099 := by
  decide +kernel

theorem goodTreeChunkCertificate_100 :
    treeCertificate goodLookup goodTreeChunk_100 := by
  decide +kernel

theorem goodTreeChunkCertificate_101 :
    treeCertificate goodLookup goodTreeChunk_101 := by
  decide +kernel

theorem goodTreeChunkCertificate_102 :
    treeCertificate goodLookup goodTreeChunk_102 := by
  decide +kernel

theorem goodTreeChunkCertificate_103 :
    treeCertificate goodLookup goodTreeChunk_103 := by
  decide +kernel

theorem goodTreeChunkCertificate_104 :
    treeCertificate goodLookup goodTreeChunk_104 := by
  decide +kernel

theorem goodTreeChunkCertificate_105 :
    treeCertificate goodLookup goodTreeChunk_105 := by
  decide +kernel

theorem goodTreeChunkCertificate_106 :
    treeCertificate goodLookup goodTreeChunk_106 := by
  decide +kernel

theorem goodTreeChunkCertificate_107 :
    treeCertificate goodLookup goodTreeChunk_107 := by
  decide +kernel

theorem goodTreeChunkCertificate_108 :
    treeCertificate goodLookup goodTreeChunk_108 := by
  decide +kernel

theorem goodTreeChunkCertificate_109 :
    treeCertificate goodLookup goodTreeChunk_109 := by
  decide +kernel

theorem goodTreeChunkCertificate_110 :
    treeCertificate goodLookup goodTreeChunk_110 := by
  decide +kernel

theorem goodTreeChunkCertificate_111 :
    treeCertificate goodLookup goodTreeChunk_111 := by
  decide +kernel

theorem goodTreeChunkCertificate_112 :
    treeCertificate goodLookup goodTreeChunk_112 := by
  decide +kernel

theorem goodTreeChunkCertificate_113 :
    treeCertificate goodLookup goodTreeChunk_113 := by
  decide +kernel

theorem goodTreeChunkCertificate_114 :
    treeCertificate goodLookup goodTreeChunk_114 := by
  decide +kernel

theorem goodTreeChunkCertificate_115 :
    treeCertificate goodLookup goodTreeChunk_115 := by
  decide +kernel

theorem goodTreeChunkCertificate_116 :
    treeCertificate goodLookup goodTreeChunk_116 := by
  decide +kernel

theorem goodTreeChunkCertificate_117 :
    treeCertificate goodLookup goodTreeChunk_117 := by
  decide +kernel

theorem goodTreeChunkCertificate_118 :
    treeCertificate goodLookup goodTreeChunk_118 := by
  decide +kernel

theorem goodTreeChunkCertificate_119 :
    treeCertificate goodLookup goodTreeChunk_119 := by
  decide +kernel

theorem goodTreeChunkCertificate_120 :
    treeCertificate goodLookup goodTreeChunk_120 := by
  decide +kernel

theorem goodTreeChunkCertificate_121 :
    treeCertificate goodLookup goodTreeChunk_121 := by
  decide +kernel

theorem goodTreeChunkCertificate_122 :
    treeCertificate goodLookup goodTreeChunk_122 := by
  decide +kernel

theorem goodTreeChunkCertificate_123 :
    treeCertificate goodLookup goodTreeChunk_123 := by
  decide +kernel

theorem goodTreeChunkCertificate_124 :
    treeCertificate goodLookup goodTreeChunk_124 := by
  decide +kernel

theorem goodTreeChunkCertificate_125 :
    treeCertificate goodLookup goodTreeChunk_125 := by
  decide +kernel

theorem goodTreeChunkCertificate_126 :
    treeCertificate goodLookup goodTreeChunk_126 := by
  decide +kernel

theorem goodTreeChunkCertificate_127 :
    treeCertificate goodLookup goodTreeChunk_127 := by
  decide +kernel

theorem goodTreeChunkCertificate_128 :
    treeCertificate goodLookup goodTreeChunk_128 := by
  decide +kernel

theorem goodTreeChunkCertificate_129 :
    treeCertificate goodLookup goodTreeChunk_129 := by
  decide +kernel

theorem goodTreeChunkCertificate_130 :
    treeCertificate goodLookup goodTreeChunk_130 := by
  decide +kernel

theorem goodTreeChunkCertificate_131 :
    treeCertificate goodLookup goodTreeChunk_131 := by
  decide +kernel

theorem goodTreeChunkCertificate_132 :
    treeCertificate goodLookup goodTreeChunk_132 := by
  decide +kernel

theorem goodTreeChunkCertificate_133 :
    treeCertificate goodLookup goodTreeChunk_133 := by
  decide +kernel

theorem goodTreeChunkCertificate_134 :
    treeCertificate goodLookup goodTreeChunk_134 := by
  decide +kernel

theorem goodTreeChunkCertificate_135 :
    treeCertificate goodLookup goodTreeChunk_135 := by
  decide +kernel

theorem goodTreeChunkCertificate_136 :
    treeCertificate goodLookup goodTreeChunk_136 := by
  decide +kernel

theorem goodTreeChunkCertificate_137 :
    treeCertificate goodLookup goodTreeChunk_137 := by
  decide +kernel

theorem goodTreeChunkCertificate_138 :
    treeCertificate goodLookup goodTreeChunk_138 := by
  decide +kernel

theorem goodTreeChunkCertificate_139 :
    treeCertificate goodLookup goodTreeChunk_139 := by
  decide +kernel

theorem goodTreeChunkCertificate_140 :
    treeCertificate goodLookup goodTreeChunk_140 := by
  decide +kernel

theorem goodTreeChunkCertificate_141 :
    treeCertificate goodLookup goodTreeChunk_141 := by
  decide +kernel

theorem goodTreeChunkCertificate_142 :
    treeCertificate goodLookup goodTreeChunk_142 := by
  decide +kernel

theorem goodTreeChunkCertificate_143 :
    treeCertificate goodLookup goodTreeChunk_143 := by
  decide +kernel

theorem goodTreeChunkCertificate_144 :
    treeCertificate goodLookup goodTreeChunk_144 := by
  decide +kernel

theorem goodTreeChunkCertificate_145 :
    treeCertificate goodLookup goodTreeChunk_145 := by
  decide +kernel

theorem goodTreeChunkCertificate_146 :
    treeCertificate goodLookup goodTreeChunk_146 := by
  decide +kernel

theorem goodTreeChunkCertificate_147 :
    treeCertificate goodLookup goodTreeChunk_147 := by
  decide +kernel

theorem goodTreeChunkCertificate_148 :
    treeCertificate goodLookup goodTreeChunk_148 := by
  decide +kernel

theorem goodTreeChunkCertificate_149 :
    treeCertificate goodLookup goodTreeChunk_149 := by
  decide +kernel

theorem goodTreeChunkCertificate_150 :
    treeCertificate goodLookup goodTreeChunk_150 := by
  decide +kernel

theorem goodTreeChunkCertificate_151 :
    treeCertificate goodLookup goodTreeChunk_151 := by
  decide +kernel

theorem goodTreeChunkCertificate_152 :
    treeCertificate goodLookup goodTreeChunk_152 := by
  decide +kernel

theorem goodTreeChunkCertificate_153 :
    treeCertificate goodLookup goodTreeChunk_153 := by
  decide +kernel

theorem goodTreeChunkCertificate_154 :
    treeCertificate goodLookup goodTreeChunk_154 := by
  decide +kernel

theorem goodTreeChunkCertificate_155 :
    treeCertificate goodLookup goodTreeChunk_155 := by
  decide +kernel

theorem goodTreeChunkCertificate_156 :
    treeCertificate goodLookup goodTreeChunk_156 := by
  decide +kernel

theorem goodTreeChunkCertificate_157 :
    treeCertificate goodLookup goodTreeChunk_157 := by
  decide +kernel

theorem goodTreeChunkCertificate_158 :
    treeCertificate goodLookup goodTreeChunk_158 := by
  decide +kernel

theorem goodTreeChunkCertificate_159 :
    treeCertificate goodLookup goodTreeChunk_159 := by
  decide +kernel

theorem goodTreeChunkCertificate_160 :
    treeCertificate goodLookup goodTreeChunk_160 := by
  decide +kernel

theorem goodTreeChunkCertificate_161 :
    treeCertificate goodLookup goodTreeChunk_161 := by
  decide +kernel

theorem goodTreeChunkCertificate_162 :
    treeCertificate goodLookup goodTreeChunk_162 := by
  decide +kernel

theorem goodTreeChunkCertificate_163 :
    treeCertificate goodLookup goodTreeChunk_163 := by
  decide +kernel

theorem goodTreeChunkCertificate_164 :
    treeCertificate goodLookup goodTreeChunk_164 := by
  decide +kernel

theorem goodTreeChunkCertificate_165 :
    treeCertificate goodLookup goodTreeChunk_165 := by
  decide +kernel

theorem goodTreeChunkCertificate_166 :
    treeCertificate goodLookup goodTreeChunk_166 := by
  decide +kernel

theorem goodTreeChunkCertificate_167 :
    treeCertificate goodLookup goodTreeChunk_167 := by
  decide +kernel

theorem goodTreeChunkCertificate_168 :
    treeCertificate goodLookup goodTreeChunk_168 := by
  decide +kernel

theorem goodTreeChunkCertificate_169 :
    treeCertificate goodLookup goodTreeChunk_169 := by
  decide +kernel

theorem goodTreeChunkCertificate_170 :
    treeCertificate goodLookup goodTreeChunk_170 := by
  decide +kernel

theorem goodTreeChunkCertificate_171 :
    treeCertificate goodLookup goodTreeChunk_171 := by
  decide +kernel

theorem goodTreeChunkCertificate_172 :
    treeCertificate goodLookup goodTreeChunk_172 := by
  decide +kernel

theorem goodTreeChunkCertificate_173 :
    treeCertificate goodLookup goodTreeChunk_173 := by
  decide +kernel

theorem goodTreeChunkCertificate_174 :
    treeCertificate goodLookup goodTreeChunk_174 := by
  decide +kernel

theorem goodTreeChunkCertificate_175 :
    treeCertificate goodLookup goodTreeChunk_175 := by
  decide +kernel

theorem goodTreeChunkCertificate_176 :
    treeCertificate goodLookup goodTreeChunk_176 := by
  decide +kernel

theorem goodTreeChunkCertificate_177 :
    treeCertificate goodLookup goodTreeChunk_177 := by
  decide +kernel

theorem goodTreeChunkCertificate_178 :
    treeCertificate goodLookup goodTreeChunk_178 := by
  decide +kernel

theorem goodTreeChunkCertificate_179 :
    treeCertificate goodLookup goodTreeChunk_179 := by
  decide +kernel

theorem goodTreeChunkCertificate_180 :
    treeCertificate goodLookup goodTreeChunk_180 := by
  decide +kernel

theorem goodTreeChunkCertificate_181 :
    treeCertificate goodLookup goodTreeChunk_181 := by
  decide +kernel

theorem goodTreeChunkCertificate_182 :
    treeCertificate goodLookup goodTreeChunk_182 := by
  decide +kernel

theorem goodTreeChunkCertificate_183 :
    treeCertificate goodLookup goodTreeChunk_183 := by
  decide +kernel

theorem goodTreeChunkCertificate_184 :
    treeCertificate goodLookup goodTreeChunk_184 := by
  decide +kernel

theorem goodTreeChunkCertificate_185 :
    treeCertificate goodLookup goodTreeChunk_185 := by
  decide +kernel

theorem goodTreeChunkCertificate_186 :
    treeCertificate goodLookup goodTreeChunk_186 := by
  decide +kernel

theorem goodTreeChunkCertificate_187 :
    treeCertificate goodLookup goodTreeChunk_187 := by
  decide +kernel

theorem goodTreeChunkCertificate_188 :
    treeCertificate goodLookup goodTreeChunk_188 := by
  decide +kernel

theorem goodTreeChunkCertificate_189 :
    treeCertificate goodLookup goodTreeChunk_189 := by
  decide +kernel

theorem goodTreeChunkCertificate_190 :
    treeCertificate goodLookup goodTreeChunk_190 := by
  decide +kernel

theorem goodTreeChunkCertificate_191 :
    treeCertificate goodLookup goodTreeChunk_191 := by
  decide +kernel

theorem goodTreeChunkCertificate_192 :
    treeCertificate goodLookup goodTreeChunk_192 := by
  decide +kernel

theorem goodTreeChunkCertificate_193 :
    treeCertificate goodLookup goodTreeChunk_193 := by
  decide +kernel

theorem goodTreeChunkCertificate_194 :
    treeCertificate goodLookup goodTreeChunk_194 := by
  decide +kernel

theorem goodTreeChunkCertificate_195 :
    treeCertificate goodLookup goodTreeChunk_195 := by
  decide +kernel

theorem goodTreeChunkCertificate_196 :
    treeCertificate goodLookup goodTreeChunk_196 := by
  decide +kernel

theorem goodTreeChunkCertificate_197 :
    treeCertificate goodLookup goodTreeChunk_197 := by
  decide +kernel

theorem goodTreeChunkCertificate_198 :
    treeCertificate goodLookup goodTreeChunk_198 := by
  decide +kernel

theorem goodTreeChunkCertificate_199 :
    treeCertificate goodLookup goodTreeChunk_199 := by
  decide +kernel

theorem goodTreeChunkCertificate_200 :
    treeCertificate goodLookup goodTreeChunk_200 := by
  decide +kernel

theorem goodTreeChunkCertificate_201 :
    treeCertificate goodLookup goodTreeChunk_201 := by
  decide +kernel

theorem goodTreeChunkCertificate_202 :
    treeCertificate goodLookup goodTreeChunk_202 := by
  decide +kernel

theorem goodTreeChunkCertificate_203 :
    treeCertificate goodLookup goodTreeChunk_203 := by
  decide +kernel

theorem goodTreeChunkCertificate_204 :
    treeCertificate goodLookup goodTreeChunk_204 := by
  decide +kernel

theorem goodTreeChunkCertificate_205 :
    treeCertificate goodLookup goodTreeChunk_205 := by
  decide +kernel

theorem goodTreeChunkCertificate_206 :
    treeCertificate goodLookup goodTreeChunk_206 := by
  decide +kernel

theorem goodTreeChunkCertificate_207 :
    treeCertificate goodLookup goodTreeChunk_207 := by
  decide +kernel

theorem goodTreeChunkCertificate_208 :
    treeCertificate goodLookup goodTreeChunk_208 := by
  decide +kernel

theorem goodTreeChunkCertificate_209 :
    treeCertificate goodLookup goodTreeChunk_209 := by
  decide +kernel

theorem goodTreeChunkCertificate_210 :
    treeCertificate goodLookup goodTreeChunk_210 := by
  decide +kernel

theorem goodTreeChunkCertificate_211 :
    treeCertificate goodLookup goodTreeChunk_211 := by
  decide +kernel

theorem goodTreeChunkCertificate_212 :
    treeCertificate goodLookup goodTreeChunk_212 := by
  decide +kernel

theorem goodTreeChunkCertificate_213 :
    treeCertificate goodLookup goodTreeChunk_213 := by
  decide +kernel

theorem goodTreeChunkCertificate_214 :
    treeCertificate goodLookup goodTreeChunk_214 := by
  decide +kernel

theorem goodTreeChunkCertificate_215 :
    treeCertificate goodLookup goodTreeChunk_215 := by
  decide +kernel

theorem goodTreeChunkCertificate_216 :
    treeCertificate goodLookup goodTreeChunk_216 := by
  decide +kernel

theorem goodTreeChunkCertificate_217 :
    treeCertificate goodLookup goodTreeChunk_217 := by
  decide +kernel

theorem goodTreeChunkCertificate_218 :
    treeCertificate goodLookup goodTreeChunk_218 := by
  decide +kernel

theorem goodTreeChunkCertificate_219 :
    treeCertificate goodLookup goodTreeChunk_219 := by
  decide +kernel

theorem goodTreeChunkCertificate_220 :
    treeCertificate goodLookup goodTreeChunk_220 := by
  decide +kernel

theorem goodTreeChunkCertificate_221 :
    treeCertificate goodLookup goodTreeChunk_221 := by
  decide +kernel

theorem goodTreeChunkCertificate_222 :
    treeCertificate goodLookup goodTreeChunk_222 := by
  decide +kernel

theorem goodTreeChunkCertificate_223 :
    treeCertificate goodLookup goodTreeChunk_223 := by
  decide +kernel

theorem goodTreeChunkCertificate_224 :
    treeCertificate goodLookup goodTreeChunk_224 := by
  decide +kernel

theorem goodTreeChunkCertificate_225 :
    treeCertificate goodLookup goodTreeChunk_225 := by
  decide +kernel

theorem goodTreeChunkCertificate_226 :
    treeCertificate goodLookup goodTreeChunk_226 := by
  decide +kernel

theorem goodTreeChunkCertificate_227 :
    treeCertificate goodLookup goodTreeChunk_227 := by
  decide +kernel

theorem goodTreeChunkCertificate_228 :
    treeCertificate goodLookup goodTreeChunk_228 := by
  decide +kernel

theorem goodTreeChunkCertificate_229 :
    treeCertificate goodLookup goodTreeChunk_229 := by
  decide +kernel

theorem goodTreeChunkCertificate_230 :
    treeCertificate goodLookup goodTreeChunk_230 := by
  decide +kernel

theorem goodTreeChunkCertificate_231 :
    treeCertificate goodLookup goodTreeChunk_231 := by
  decide +kernel

theorem goodTreeChunkCertificate_232 :
    treeCertificate goodLookup goodTreeChunk_232 := by
  decide +kernel

theorem goodTreeChunkCertificate_233 :
    treeCertificate goodLookup goodTreeChunk_233 := by
  decide +kernel

theorem goodTreeChunkCertificate_234 :
    treeCertificate goodLookup goodTreeChunk_234 := by
  decide +kernel

theorem goodTreeChunkCertificate_235 :
    treeCertificate goodLookup goodTreeChunk_235 := by
  decide +kernel

theorem goodTreeChunkCertificate_236 :
    treeCertificate goodLookup goodTreeChunk_236 := by
  decide +kernel

theorem goodTreeChunkCertificate_237 :
    treeCertificate goodLookup goodTreeChunk_237 := by
  decide +kernel

theorem goodTreeChunkCertificate_238 :
    treeCertificate goodLookup goodTreeChunk_238 := by
  decide +kernel

theorem goodTreeChunkCertificate_239 :
    treeCertificate goodLookup goodTreeChunk_239 := by
  decide +kernel

theorem goodTreeChunkCertificate_240 :
    treeCertificate goodLookup goodTreeChunk_240 := by
  decide +kernel

theorem goodTreeChunkCertificate_241 :
    treeCertificate goodLookup goodTreeChunk_241 := by
  decide +kernel

theorem goodTreeChunkCertificate_242 :
    treeCertificate goodLookup goodTreeChunk_242 := by
  decide +kernel

theorem goodTreeChunkCertificate_243 :
    treeCertificate goodLookup goodTreeChunk_243 := by
  decide +kernel

theorem goodTreeChunkCertificate_244 :
    treeCertificate goodLookup goodTreeChunk_244 := by
  decide +kernel

theorem goodTreeChunkCertificate_245 :
    treeCertificate goodLookup goodTreeChunk_245 := by
  decide +kernel

theorem goodTreeChunkCertificate_246 :
    treeCertificate goodLookup goodTreeChunk_246 := by
  decide +kernel

theorem goodTreeChunkCertificate_247 :
    treeCertificate goodLookup goodTreeChunk_247 := by
  decide +kernel

theorem goodTreeChunkCertificate_248 :
    treeCertificate goodLookup goodTreeChunk_248 := by
  decide +kernel

theorem goodTreeChunkCertificate_249 :
    treeCertificate goodLookup goodTreeChunk_249 := by
  decide +kernel

theorem goodTreeChunkCertificate_250 :
    treeCertificate goodLookup goodTreeChunk_250 := by
  decide +kernel

theorem goodTreeChunkCertificate_251 :
    treeCertificate goodLookup goodTreeChunk_251 := by
  decide +kernel

theorem goodTreeChunkCertificate_252 :
    treeCertificate goodLookup goodTreeChunk_252 := by
  decide +kernel

theorem goodTreeChunkCertificate_253 :
    treeCertificate goodLookup goodTreeChunk_253 := by
  decide +kernel

theorem goodTreeChunkCertificate_254 :
    treeCertificate goodLookup goodTreeChunk_254 := by
  decide +kernel

theorem goodTreeChunkCertificate_255 :
    treeCertificate goodLookup goodTreeChunk_255 := by
  decide +kernel

theorem goodTreeChunkCertificate_256 :
    treeCertificate goodLookup goodTreeChunk_256 := by
  decide +kernel

theorem goodTreeChunkCertificate_257 :
    treeCertificate goodLookup goodTreeChunk_257 := by
  decide +kernel

theorem goodTreeChunkCertificate_258 :
    treeCertificate goodLookup goodTreeChunk_258 := by
  decide +kernel

theorem goodTreeChunkCertificate_259 :
    treeCertificate goodLookup goodTreeChunk_259 := by
  decide +kernel

theorem goodTreeChunkCertificate_260 :
    treeCertificate goodLookup goodTreeChunk_260 := by
  decide +kernel

theorem goodTreeChunkCertificate_261 :
    treeCertificate goodLookup goodTreeChunk_261 := by
  decide +kernel

theorem goodTreeChunkCertificate_262 :
    treeCertificate goodLookup goodTreeChunk_262 := by
  decide +kernel

theorem goodTreeChunkCertificate_263 :
    treeCertificate goodLookup goodTreeChunk_263 := by
  decide +kernel

theorem goodTreeChunkCertificate_264 :
    treeCertificate goodLookup goodTreeChunk_264 := by
  decide +kernel

theorem goodTreeChunkCertificate_265 :
    treeCertificate goodLookup goodTreeChunk_265 := by
  decide +kernel

theorem goodTreeChunkCertificate_266 :
    treeCertificate goodLookup goodTreeChunk_266 := by
  decide +kernel

theorem goodTreeChunkCertificate_267 :
    treeCertificate goodLookup goodTreeChunk_267 := by
  decide +kernel

theorem goodTreeChunkCertificate_268 :
    treeCertificate goodLookup goodTreeChunk_268 := by
  decide +kernel

theorem goodTreeChunkCertificate_269 :
    treeCertificate goodLookup goodTreeChunk_269 := by
  decide +kernel

theorem goodTreeChunkCertificate_270 :
    treeCertificate goodLookup goodTreeChunk_270 := by
  decide +kernel

theorem goodTreeChunkCertificate_271 :
    treeCertificate goodLookup goodTreeChunk_271 := by
  decide +kernel

theorem goodTreeChunkCertificate_272 :
    treeCertificate goodLookup goodTreeChunk_272 := by
  decide +kernel

theorem goodTreeChunkCertificate_273 :
    treeCertificate goodLookup goodTreeChunk_273 := by
  decide +kernel

theorem goodTreeChunkCertificate_274 :
    treeCertificate goodLookup goodTreeChunk_274 := by
  decide +kernel

theorem goodTreeChunkCertificate_275 :
    treeCertificate goodLookup goodTreeChunk_275 := by
  decide +kernel

theorem goodTreeChunkCertificate_276 :
    treeCertificate goodLookup goodTreeChunk_276 := by
  decide +kernel

theorem goodTreeChunkCertificate_277 :
    treeCertificate goodLookup goodTreeChunk_277 := by
  decide +kernel

theorem goodTreeChunkCertificate_278 :
    treeCertificate goodLookup goodTreeChunk_278 := by
  decide +kernel

theorem goodTreeChunkCertificate_279 :
    treeCertificate goodLookup goodTreeChunk_279 := by
  decide +kernel

theorem goodTreeChunkCertificate_280 :
    treeCertificate goodLookup goodTreeChunk_280 := by
  decide +kernel

theorem goodTreeChunkCertificate_281 :
    treeCertificate goodLookup goodTreeChunk_281 := by
  decide +kernel

theorem goodTreeChunkCertificate_282 :
    treeCertificate goodLookup goodTreeChunk_282 := by
  decide +kernel

theorem goodTreeChunkCertificate_283 :
    treeCertificate goodLookup goodTreeChunk_283 := by
  decide +kernel

theorem goodTreeChunkCertificate_284 :
    treeCertificate goodLookup goodTreeChunk_284 := by
  decide +kernel

theorem goodTreeChunkCertificate_285 :
    treeCertificate goodLookup goodTreeChunk_285 := by
  decide +kernel

theorem goodTreeChunkCertificate_286 :
    treeCertificate goodLookup goodTreeChunk_286 := by
  decide +kernel

theorem goodTreeChunkCertificate_287 :
    treeCertificate goodLookup goodTreeChunk_287 := by
  decide +kernel

theorem goodTreeChunkCertificate_288 :
    treeCertificate goodLookup goodTreeChunk_288 := by
  decide +kernel

theorem goodTreeChunkCertificate_289 :
    treeCertificate goodLookup goodTreeChunk_289 := by
  decide +kernel

theorem goodTreeChunkCertificate_290 :
    treeCertificate goodLookup goodTreeChunk_290 := by
  decide +kernel

theorem goodTreeChunkCertificate_291 :
    treeCertificate goodLookup goodTreeChunk_291 := by
  decide +kernel

theorem goodTreeChunkCertificate_292 :
    treeCertificate goodLookup goodTreeChunk_292 := by
  decide +kernel

theorem goodTreeChunkCertificate_293 :
    treeCertificate goodLookup goodTreeChunk_293 := by
  decide +kernel

theorem goodTreeChunkCertificate_294 :
    treeCertificate goodLookup goodTreeChunk_294 := by
  decide +kernel

theorem goodTreeChunkCertificate_295 :
    treeCertificate goodLookup goodTreeChunk_295 := by
  decide +kernel

theorem goodTreeChunkCertificate_296 :
    treeCertificate goodLookup goodTreeChunk_296 := by
  decide +kernel

theorem goodTreeChunkCertificate_297 :
    treeCertificate goodLookup goodTreeChunk_297 := by
  decide +kernel

theorem goodTreeChunkCertificate_298 :
    treeCertificate goodLookup goodTreeChunk_298 := by
  decide +kernel

theorem goodTreeChunkCertificate_299 :
    treeCertificate goodLookup goodTreeChunk_299 := by
  decide +kernel

theorem goodTreeChunkCertificate_300 :
    treeCertificate goodLookup goodTreeChunk_300 := by
  decide +kernel

theorem goodTreeChunkCertificate_301 :
    treeCertificate goodLookup goodTreeChunk_301 := by
  decide +kernel

theorem goodTreeChunkCertificate_302 :
    treeCertificate goodLookup goodTreeChunk_302 := by
  decide +kernel

theorem goodTreeChunkCertificate_303 :
    treeCertificate goodLookup goodTreeChunk_303 := by
  decide +kernel

theorem goodTreeChunkCertificate_304 :
    treeCertificate goodLookup goodTreeChunk_304 := by
  decide +kernel

theorem goodTreeChunkCertificate_305 :
    treeCertificate goodLookup goodTreeChunk_305 := by
  decide +kernel

theorem goodTreeChunkCertificate_306 :
    treeCertificate goodLookup goodTreeChunk_306 := by
  decide +kernel

theorem goodTreeChunkCertificate_307 :
    treeCertificate goodLookup goodTreeChunk_307 := by
  decide +kernel

theorem goodTreeChunkCertificate_308 :
    treeCertificate goodLookup goodTreeChunk_308 := by
  decide +kernel

theorem goodTreeChunkCertificate_309 :
    treeCertificate goodLookup goodTreeChunk_309 := by
  decide +kernel

theorem goodTreeChunkCertificate_310 :
    treeCertificate goodLookup goodTreeChunk_310 := by
  decide +kernel

theorem goodTreeChunkCertificate_311 :
    treeCertificate goodLookup goodTreeChunk_311 := by
  decide +kernel

theorem goodTreeChunkCertificate_312 :
    treeCertificate goodLookup goodTreeChunk_312 := by
  decide +kernel

theorem goodTreeChunkCertificate_313 :
    treeCertificate goodLookup goodTreeChunk_313 := by
  decide +kernel

theorem goodTreeChunkCertificate_314 :
    treeCertificate goodLookup goodTreeChunk_314 := by
  decide +kernel

theorem goodTreeChunkCertificate_315 :
    treeCertificate goodLookup goodTreeChunk_315 := by
  decide +kernel

theorem goodTreeChunkCertificate_316 :
    treeCertificate goodLookup goodTreeChunk_316 := by
  decide +kernel

theorem goodTreeChunkCertificate_317 :
    treeCertificate goodLookup goodTreeChunk_317 := by
  decide +kernel

theorem goodTreeChunkCertificate_318 :
    treeCertificate goodLookup goodTreeChunk_318 := by
  decide +kernel

theorem goodTreeChunkCertificate_319 :
    treeCertificate goodLookup goodTreeChunk_319 := by
  decide +kernel

theorem goodTreeChunkCertificate_320 :
    treeCertificate goodLookup goodTreeChunk_320 := by
  decide +kernel

theorem goodTreeChunkCertificate_321 :
    treeCertificate goodLookup goodTreeChunk_321 := by
  decide +kernel

theorem goodTreeChunkCertificate_322 :
    treeCertificate goodLookup goodTreeChunk_322 := by
  decide +kernel

theorem goodTreeChunkCertificate_323 :
    treeCertificate goodLookup goodTreeChunk_323 := by
  decide +kernel

theorem goodTreeChunkCertificate_324 :
    treeCertificate goodLookup goodTreeChunk_324 := by
  decide +kernel

theorem goodTreeChunkCertificate_325 :
    treeCertificate goodLookup goodTreeChunk_325 := by
  decide +kernel

theorem goodTreeChunkCertificate_326 :
    treeCertificate goodLookup goodTreeChunk_326 := by
  decide +kernel

theorem goodTreeChunkCertificate_327 :
    treeCertificate goodLookup goodTreeChunk_327 := by
  decide +kernel

theorem goodTreeChunkCertificate_328 :
    treeCertificate goodLookup goodTreeChunk_328 := by
  decide +kernel

theorem goodTreeChunkCertificate_329 :
    treeCertificate goodLookup goodTreeChunk_329 := by
  decide +kernel

theorem goodTreeChunkCertificate_330 :
    treeCertificate goodLookup goodTreeChunk_330 := by
  decide +kernel

theorem goodTreeChunkCertificate_331 :
    treeCertificate goodLookup goodTreeChunk_331 := by
  decide +kernel

theorem goodTreeChunkCertificate_332 :
    treeCertificate goodLookup goodTreeChunk_332 := by
  decide +kernel

theorem goodTreeChunkCertificate_333 :
    treeCertificate goodLookup goodTreeChunk_333 := by
  decide +kernel

theorem goodTreeChunkCertificate_334 :
    treeCertificate goodLookup goodTreeChunk_334 := by
  decide +kernel

theorem goodTreeChunkCertificate_335 :
    treeCertificate goodLookup goodTreeChunk_335 := by
  decide +kernel

theorem goodTreeChunkCertificate_336 :
    treeCertificate goodLookup goodTreeChunk_336 := by
  decide +kernel

theorem goodTreeChunkCertificate_337 :
    treeCertificate goodLookup goodTreeChunk_337 := by
  decide +kernel

theorem goodTreeChunkCertificate_338 :
    treeCertificate goodLookup goodTreeChunk_338 := by
  decide +kernel

theorem goodTreeChunkCertificate_339 :
    treeCertificate goodLookup goodTreeChunk_339 := by
  decide +kernel

theorem goodTreeChunkCertificate_340 :
    treeCertificate goodLookup goodTreeChunk_340 := by
  decide +kernel

theorem goodTreeChunkCertificate_341 :
    treeCertificate goodLookup goodTreeChunk_341 := by
  decide +kernel

theorem goodTreeChunkCertificate_342 :
    treeCertificate goodLookup goodTreeChunk_342 := by
  decide +kernel

theorem goodTreeChunkCertificate_343 :
    treeCertificate goodLookup goodTreeChunk_343 := by
  decide +kernel

theorem goodTreeChunkCertificate_344 :
    treeCertificate goodLookup goodTreeChunk_344 := by
  decide +kernel

theorem goodTreeChunkCertificate_345 :
    treeCertificate goodLookup goodTreeChunk_345 := by
  decide +kernel

theorem goodTreeChunkCertificate_346 :
    treeCertificate goodLookup goodTreeChunk_346 := by
  decide +kernel

theorem goodTreeChunkCertificate_347 :
    treeCertificate goodLookup goodTreeChunk_347 := by
  decide +kernel

theorem goodTreeChunkCertificate_348 :
    treeCertificate goodLookup goodTreeChunk_348 := by
  decide +kernel

theorem goodTreeChunkCertificate_349 :
    treeCertificate goodLookup goodTreeChunk_349 := by
  decide +kernel

theorem goodTreeChunkCertificate_350 :
    treeCertificate goodLookup goodTreeChunk_350 := by
  decide +kernel

theorem goodTreeChunkCertificate_351 :
    treeCertificate goodLookup goodTreeChunk_351 := by
  decide +kernel

theorem goodTreeChunkCertificate_352 :
    treeCertificate goodLookup goodTreeChunk_352 := by
  decide +kernel

theorem goodTreeChunkCertificate_353 :
    treeCertificate goodLookup goodTreeChunk_353 := by
  decide +kernel

theorem goodTreeChunkCertificate_354 :
    treeCertificate goodLookup goodTreeChunk_354 := by
  decide +kernel

theorem goodTreeChunkCertificate_355 :
    treeCertificate goodLookup goodTreeChunk_355 := by
  decide +kernel

theorem goodTreeChunkCertificate_356 :
    treeCertificate goodLookup goodTreeChunk_356 := by
  decide +kernel

theorem goodTreeChunkCertificate_357 :
    treeCertificate goodLookup goodTreeChunk_357 := by
  decide +kernel

theorem goodTreeChunkCertificate_358 :
    treeCertificate goodLookup goodTreeChunk_358 := by
  decide +kernel

theorem goodTreeChunkCertificate_359 :
    treeCertificate goodLookup goodTreeChunk_359 := by
  decide +kernel

theorem goodTreeChunkCertificate_360 :
    treeCertificate goodLookup goodTreeChunk_360 := by
  decide +kernel

theorem goodTreeChunkCertificate_361 :
    treeCertificate goodLookup goodTreeChunk_361 := by
  decide +kernel

theorem goodTreeChunkCertificate_362 :
    treeCertificate goodLookup goodTreeChunk_362 := by
  decide +kernel

theorem goodTreeChunkCertificate_363 :
    treeCertificate goodLookup goodTreeChunk_363 := by
  decide +kernel

theorem goodTreeChunkCertificate_364 :
    treeCertificate goodLookup goodTreeChunk_364 := by
  decide +kernel

theorem goodTreeChunkCertificate_365 :
    treeCertificate goodLookup goodTreeChunk_365 := by
  decide +kernel

theorem goodTreeChunkCertificate_366 :
    treeCertificate goodLookup goodTreeChunk_366 := by
  decide +kernel

theorem goodTreeChunkCertificate_367 :
    treeCertificate goodLookup goodTreeChunk_367 := by
  decide +kernel

theorem goodTreeChunkCertificate_368 :
    treeCertificate goodLookup goodTreeChunk_368 := by
  decide +kernel

theorem goodTreeChunkCertificate_369 :
    treeCertificate goodLookup goodTreeChunk_369 := by
  decide +kernel

theorem goodTreeChunkCertificate_370 :
    treeCertificate goodLookup goodTreeChunk_370 := by
  decide +kernel

theorem goodTreeChunkCertificate_371 :
    treeCertificate goodLookup goodTreeChunk_371 := by
  decide +kernel

theorem goodTreeChunkCertificate_372 :
    treeCertificate goodLookup goodTreeChunk_372 := by
  decide +kernel

theorem goodTreeChunkCertificate_373 :
    treeCertificate goodLookup goodTreeChunk_373 := by
  decide +kernel

theorem goodTreeChunkCertificate_374 :
    treeCertificate goodLookup goodTreeChunk_374 := by
  decide +kernel

theorem goodTreeChunkCertificate_375 :
    treeCertificate goodLookup goodTreeChunk_375 := by
  decide +kernel

theorem goodTreeChunkCertificate_376 :
    treeCertificate goodLookup goodTreeChunk_376 := by
  decide +kernel

theorem goodTreeChunkCertificate_377 :
    treeCertificate goodLookup goodTreeChunk_377 := by
  decide +kernel

theorem goodTreeChunkCertificate_378 :
    treeCertificate goodLookup goodTreeChunk_378 := by
  decide +kernel

theorem goodTreeChunkCertificate_379 :
    treeCertificate goodLookup goodTreeChunk_379 := by
  decide +kernel

theorem goodTreeChunkCertificate_380 :
    treeCertificate goodLookup goodTreeChunk_380 := by
  decide +kernel

theorem goodTreeChunkCertificate_381 :
    treeCertificate goodLookup goodTreeChunk_381 := by
  decide +kernel

theorem goodTreeChunkCertificate_382 :
    treeCertificate goodLookup goodTreeChunk_382 := by
  decide +kernel

theorem goodTreeChunkCertificate_383 :
    treeCertificate goodLookup goodTreeChunk_383 := by
  decide +kernel

theorem goodTreeChunkCertificate_384 :
    treeCertificate goodLookup goodTreeChunk_384 := by
  decide +kernel

theorem goodTreeChunkCertificate_385 :
    treeCertificate goodLookup goodTreeChunk_385 := by
  decide +kernel

theorem goodTreeChunkCertificate_386 :
    treeCertificate goodLookup goodTreeChunk_386 := by
  decide +kernel

theorem goodTreeChunkCertificate_387 :
    treeCertificate goodLookup goodTreeChunk_387 := by
  decide +kernel

theorem goodTreeChunkCertificate_388 :
    treeCertificate goodLookup goodTreeChunk_388 := by
  decide +kernel

theorem goodTreeChunkCertificate_389 :
    treeCertificate goodLookup goodTreeChunk_389 := by
  decide +kernel

theorem goodTreeChunkCertificate_390 :
    treeCertificate goodLookup goodTreeChunk_390 := by
  decide +kernel

theorem goodTreeChunkCertificate_391 :
    treeCertificate goodLookup goodTreeChunk_391 := by
  decide +kernel

theorem goodTreeChunkCertificate_392 :
    treeCertificate goodLookup goodTreeChunk_392 := by
  decide +kernel

theorem goodTreeChunkCertificate_393 :
    treeCertificate goodLookup goodTreeChunk_393 := by
  decide +kernel

theorem goodTreeChunkCertificate_394 :
    treeCertificate goodLookup goodTreeChunk_394 := by
  decide +kernel

theorem goodTreeChunkCertificate_395 :
    treeCertificate goodLookup goodTreeChunk_395 := by
  decide +kernel

theorem goodTreeChunkCertificate_396 :
    treeCertificate goodLookup goodTreeChunk_396 := by
  decide +kernel

theorem goodTreeChunkCertificate_397 :
    treeCertificate goodLookup goodTreeChunk_397 := by
  decide +kernel

theorem goodTreeChunkCertificate_398 :
    treeCertificate goodLookup goodTreeChunk_398 := by
  decide +kernel

theorem goodTreeChunkCertificate_399 :
    treeCertificate goodLookup goodTreeChunk_399 := by
  decide +kernel

theorem goodTreeChunkCertificate_400 :
    treeCertificate goodLookup goodTreeChunk_400 := by
  decide +kernel

theorem goodTreeChunkCertificate_401 :
    treeCertificate goodLookup goodTreeChunk_401 := by
  decide +kernel

theorem goodTreeChunkCertificate_402 :
    treeCertificate goodLookup goodTreeChunk_402 := by
  decide +kernel

theorem goodTreeChunkCertificate_403 :
    treeCertificate goodLookup goodTreeChunk_403 := by
  decide +kernel

theorem goodTreeChunkCertificate_404 :
    treeCertificate goodLookup goodTreeChunk_404 := by
  decide +kernel

theorem goodTreeChunkCertificate_405 :
    treeCertificate goodLookup goodTreeChunk_405 := by
  decide +kernel

theorem goodTreeChunkCertificate_406 :
    treeCertificate goodLookup goodTreeChunk_406 := by
  decide +kernel

theorem goodTreeChunkCertificate_407 :
    treeCertificate goodLookup goodTreeChunk_407 := by
  decide +kernel

theorem goodTreeChunkCertificate_408 :
    treeCertificate goodLookup goodTreeChunk_408 := by
  decide +kernel

theorem goodTreeChunkCertificate_409 :
    treeCertificate goodLookup goodTreeChunk_409 := by
  decide +kernel

theorem goodTreeChunkCertificate_410 :
    treeCertificate goodLookup goodTreeChunk_410 := by
  decide +kernel

theorem goodTreeChunkCertificate_411 :
    treeCertificate goodLookup goodTreeChunk_411 := by
  decide +kernel

theorem goodTreeChunkCertificate_412 :
    treeCertificate goodLookup goodTreeChunk_412 := by
  decide +kernel

theorem goodTreeChunkCertificate_413 :
    treeCertificate goodLookup goodTreeChunk_413 := by
  decide +kernel

theorem goodTreeChunkCertificate_414 :
    treeCertificate goodLookup goodTreeChunk_414 := by
  decide +kernel

theorem goodTreeChunkCertificate_415 :
    treeCertificate goodLookup goodTreeChunk_415 := by
  decide +kernel

theorem goodTreeChunkCertificate_416 :
    treeCertificate goodLookup goodTreeChunk_416 := by
  decide +kernel

theorem goodTreeChunkCertificate_417 :
    treeCertificate goodLookup goodTreeChunk_417 := by
  decide +kernel

theorem goodTreeChunkCertificate_418 :
    treeCertificate goodLookup goodTreeChunk_418 := by
  decide +kernel

theorem goodTreeChunkCertificate_419 :
    treeCertificate goodLookup goodTreeChunk_419 := by
  decide +kernel

theorem goodTreeChunkCertificate_420 :
    treeCertificate goodLookup goodTreeChunk_420 := by
  decide +kernel

theorem goodTreeChunkCertificate_421 :
    treeCertificate goodLookup goodTreeChunk_421 := by
  decide +kernel

theorem goodTreeChunkCertificate_422 :
    treeCertificate goodLookup goodTreeChunk_422 := by
  decide +kernel

theorem goodTreeChunkCertificate_423 :
    treeCertificate goodLookup goodTreeChunk_423 := by
  decide +kernel

theorem goodTreeChunkCertificate_424 :
    treeCertificate goodLookup goodTreeChunk_424 := by
  decide +kernel

theorem goodTreeChunkCertificate_425 :
    treeCertificate goodLookup goodTreeChunk_425 := by
  decide +kernel

theorem goodTreeChunkCertificate_426 :
    treeCertificate goodLookup goodTreeChunk_426 := by
  decide +kernel

theorem goodTreeChunkCertificate_427 :
    treeCertificate goodLookup goodTreeChunk_427 := by
  decide +kernel

theorem goodTreeChunkCertificate_428 :
    treeCertificate goodLookup goodTreeChunk_428 := by
  decide +kernel

theorem goodTreeChunkCertificate_429 :
    treeCertificate goodLookup goodTreeChunk_429 := by
  decide +kernel

theorem goodTreeChunkCertificate_430 :
    treeCertificate goodLookup goodTreeChunk_430 := by
  decide +kernel

theorem goodTreeChunkCertificate_431 :
    treeCertificate goodLookup goodTreeChunk_431 := by
  decide +kernel

theorem goodTreeChunkCertificate_432 :
    treeCertificate goodLookup goodTreeChunk_432 := by
  decide +kernel

theorem goodTreeChunkCertificate_433 :
    treeCertificate goodLookup goodTreeChunk_433 := by
  decide +kernel

theorem goodTreeChunkCertificate_434 :
    treeCertificate goodLookup goodTreeChunk_434 := by
  decide +kernel

theorem goodTreeChunkCertificate_435 :
    treeCertificate goodLookup goodTreeChunk_435 := by
  decide +kernel

theorem goodTreeChunkCertificate_436 :
    treeCertificate goodLookup goodTreeChunk_436 := by
  decide +kernel

theorem goodTreeChunkCertificate_437 :
    treeCertificate goodLookup goodTreeChunk_437 := by
  decide +kernel

theorem goodTreeChunkCertificate_438 :
    treeCertificate goodLookup goodTreeChunk_438 := by
  decide +kernel

theorem goodTreeChunkCertificate_439 :
    treeCertificate goodLookup goodTreeChunk_439 := by
  decide +kernel

theorem goodTreeChunkCertificate_440 :
    treeCertificate goodLookup goodTreeChunk_440 := by
  decide +kernel

theorem goodTreeChunkCertificate_441 :
    treeCertificate goodLookup goodTreeChunk_441 := by
  decide +kernel

theorem goodTreeChunkCertificate_442 :
    treeCertificate goodLookup goodTreeChunk_442 := by
  decide +kernel

theorem goodTreeChunkCertificate_443 :
    treeCertificate goodLookup goodTreeChunk_443 := by
  decide +kernel

theorem goodTreeChunkCertificate_444 :
    treeCertificate goodLookup goodTreeChunk_444 := by
  decide +kernel

theorem goodTreeChunkCertificate_445 :
    treeCertificate goodLookup goodTreeChunk_445 := by
  decide +kernel

theorem goodTreeChunkCertificate_446 :
    treeCertificate goodLookup goodTreeChunk_446 := by
  decide +kernel

theorem goodTreeChunkCertificate_447 :
    treeCertificate goodLookup goodTreeChunk_447 := by
  decide +kernel

theorem goodTreeChunkCertificate_448 :
    treeCertificate goodLookup goodTreeChunk_448 := by
  decide +kernel

theorem goodTreeChunkCertificate_449 :
    treeCertificate goodLookup goodTreeChunk_449 := by
  decide +kernel

theorem goodTreeChunkCertificate_450 :
    treeCertificate goodLookup goodTreeChunk_450 := by
  decide +kernel

theorem goodTreeChunkCertificate_451 :
    treeCertificate goodLookup goodTreeChunk_451 := by
  decide +kernel

theorem goodTreeChunkCertificate_452 :
    treeCertificate goodLookup goodTreeChunk_452 := by
  decide +kernel

theorem goodTreeChunkCertificate_453 :
    treeCertificate goodLookup goodTreeChunk_453 := by
  decide +kernel

theorem goodTreeChunkCertificate_454 :
    treeCertificate goodLookup goodTreeChunk_454 := by
  decide +kernel

theorem goodTreeChunkCertificate_455 :
    treeCertificate goodLookup goodTreeChunk_455 := by
  decide +kernel

theorem goodTreeChunkCertificate_456 :
    treeCertificate goodLookup goodTreeChunk_456 := by
  decide +kernel

theorem goodTreeChunkCertificate_457 :
    treeCertificate goodLookup goodTreeChunk_457 := by
  decide +kernel

theorem goodTreeChunkCertificate_458 :
    treeCertificate goodLookup goodTreeChunk_458 := by
  decide +kernel

theorem goodTreeChunkCertificate_459 :
    treeCertificate goodLookup goodTreeChunk_459 := by
  decide +kernel

theorem goodTreeChunkCertificate_460 :
    treeCertificate goodLookup goodTreeChunk_460 := by
  decide +kernel

theorem goodTreeChunkCertificate_461 :
    treeCertificate goodLookup goodTreeChunk_461 := by
  decide +kernel

theorem goodTreeChunkCertificate_462 :
    treeCertificate goodLookup goodTreeChunk_462 := by
  decide +kernel

theorem goodTreeChunkCertificate_463 :
    treeCertificate goodLookup goodTreeChunk_463 := by
  decide +kernel

theorem goodTreeChunkCertificate_464 :
    treeCertificate goodLookup goodTreeChunk_464 := by
  decide +kernel

theorem goodTreeChunkCertificate_465 :
    treeCertificate goodLookup goodTreeChunk_465 := by
  decide +kernel

theorem goodTreeChunkCertificate_466 :
    treeCertificate goodLookup goodTreeChunk_466 := by
  decide +kernel

theorem goodTreeChunkCertificate_467 :
    treeCertificate goodLookup goodTreeChunk_467 := by
  decide +kernel

theorem goodTreeChunkCertificate_468 :
    treeCertificate goodLookup goodTreeChunk_468 := by
  decide +kernel

theorem goodTreeChunkCertificate_469 :
    treeCertificate goodLookup goodTreeChunk_469 := by
  decide +kernel

theorem goodTreeChunkCertificate_470 :
    treeCertificate goodLookup goodTreeChunk_470 := by
  decide +kernel

theorem goodTreeChunkCertificate_471 :
    treeCertificate goodLookup goodTreeChunk_471 := by
  decide +kernel

theorem goodTreeChunkCertificate_472 :
    treeCertificate goodLookup goodTreeChunk_472 := by
  decide +kernel

theorem goodTreeChunkCertificate_473 :
    treeCertificate goodLookup goodTreeChunk_473 := by
  decide +kernel

theorem goodTreeChunkCertificate_474 :
    treeCertificate goodLookup goodTreeChunk_474 := by
  decide +kernel

theorem goodTreeChunkCertificate_475 :
    treeCertificate goodLookup goodTreeChunk_475 := by
  decide +kernel

theorem goodTreeChunkCertificate_476 :
    treeCertificate goodLookup goodTreeChunk_476 := by
  decide +kernel

theorem goodTreeChunkCertificate_477 :
    treeCertificate goodLookup goodTreeChunk_477 := by
  decide +kernel

theorem goodTreeChunkCertificate_478 :
    treeCertificate goodLookup goodTreeChunk_478 := by
  decide +kernel

theorem goodTreeChunkCertificate_479 :
    treeCertificate goodLookup goodTreeChunk_479 := by
  decide +kernel

theorem goodTreeChunkCertificate_480 :
    treeCertificate goodLookup goodTreeChunk_480 := by
  decide +kernel

theorem goodTreeChunkCertificate_481 :
    treeCertificate goodLookup goodTreeChunk_481 := by
  decide +kernel

theorem goodTreeChunkCertificate_482 :
    treeCertificate goodLookup goodTreeChunk_482 := by
  decide +kernel

theorem goodTreeChunkCertificate_483 :
    treeCertificate goodLookup goodTreeChunk_483 := by
  decide +kernel

theorem goodTreeChunkCertificate_484 :
    treeCertificate goodLookup goodTreeChunk_484 := by
  decide +kernel

theorem goodTreeChunkCertificate_485 :
    treeCertificate goodLookup goodTreeChunk_485 := by
  decide +kernel

theorem goodTreeChunkCertificate_486 :
    treeCertificate goodLookup goodTreeChunk_486 := by
  decide +kernel

theorem goodTreeChunkCertificate_487 :
    treeCertificate goodLookup goodTreeChunk_487 := by
  decide +kernel

theorem goodTreeChunkCertificate_488 :
    treeCertificate goodLookup goodTreeChunk_488 := by
  decide +kernel

theorem goodTreeChunkCertificate_489 :
    treeCertificate goodLookup goodTreeChunk_489 := by
  decide +kernel

theorem goodTreeChunkCertificate_490 :
    treeCertificate goodLookup goodTreeChunk_490 := by
  decide +kernel

theorem goodTreeChunkCertificate_491 :
    treeCertificate goodLookup goodTreeChunk_491 := by
  decide +kernel

theorem goodTreeChunkCertificate_492 :
    treeCertificate goodLookup goodTreeChunk_492 := by
  decide +kernel

theorem goodTreeChunkCertificate_493 :
    treeCertificate goodLookup goodTreeChunk_493 := by
  decide +kernel

theorem goodTreeChunkCertificate_494 :
    treeCertificate goodLookup goodTreeChunk_494 := by
  decide +kernel

theorem goodTreeChunkCertificate_495 :
    treeCertificate goodLookup goodTreeChunk_495 := by
  decide +kernel

theorem goodTreeChunkCertificate_496 :
    treeCertificate goodLookup goodTreeChunk_496 := by
  decide +kernel

theorem goodTreeChunkCertificate_497 :
    treeCertificate goodLookup goodTreeChunk_497 := by
  decide +kernel

theorem goodTreeChunkCertificate_498 :
    treeCertificate goodLookup goodTreeChunk_498 := by
  decide +kernel

theorem goodTreeChunkCertificate_499 :
    treeCertificate goodLookup goodTreeChunk_499 := by
  decide +kernel

theorem goodTreeChunkCertificate_500 :
    treeCertificate goodLookup goodTreeChunk_500 := by
  decide +kernel

theorem goodTreeChunkCertificate_501 :
    treeCertificate goodLookup goodTreeChunk_501 := by
  decide +kernel

theorem goodTreeChunkCertificate_502 :
    treeCertificate goodLookup goodTreeChunk_502 := by
  decide +kernel

theorem goodTreeChunkCertificate_503 :
    treeCertificate goodLookup goodTreeChunk_503 := by
  decide +kernel

theorem goodTreeChunkCertificate_504 :
    treeCertificate goodLookup goodTreeChunk_504 := by
  decide +kernel

theorem goodTreeChunkCertificate_505 :
    treeCertificate goodLookup goodTreeChunk_505 := by
  decide +kernel

theorem goodTreeChunkCertificate_506 :
    treeCertificate goodLookup goodTreeChunk_506 := by
  decide +kernel

theorem goodTreeChunkCertificate_507 :
    treeCertificate goodLookup goodTreeChunk_507 := by
  decide +kernel

theorem goodTreeChunkCertificate_508 :
    treeCertificate goodLookup goodTreeChunk_508 := by
  decide +kernel

theorem goodTreeChunkCertificate_509 :
    treeCertificate goodLookup goodTreeChunk_509 := by
  decide +kernel

theorem goodTreeChunkCertificate_510 :
    treeCertificate goodLookup goodTreeChunk_510 := by
  decide +kernel

theorem goodTreeChunkCertificate_511 :
    treeCertificate goodLookup goodTreeChunk_511 := by
  decide +kernel

theorem goodTreeChunkCertificate_512 :
    treeCertificate goodLookup goodTreeChunk_512 := by
  decide +kernel

theorem goodTreeChunkCertificate_513 :
    treeCertificate goodLookup goodTreeChunk_513 := by
  decide +kernel

theorem goodTreeChunkCertificate_514 :
    treeCertificate goodLookup goodTreeChunk_514 := by
  decide +kernel

theorem goodTreeChunkCertificate_515 :
    treeCertificate goodLookup goodTreeChunk_515 := by
  decide +kernel

theorem goodTreeChunkCertificate_516 :
    treeCertificate goodLookup goodTreeChunk_516 := by
  decide +kernel

theorem goodTreeChunkCertificate_517 :
    treeCertificate goodLookup goodTreeChunk_517 := by
  decide +kernel

theorem goodTreeChunkCertificate_518 :
    treeCertificate goodLookup goodTreeChunk_518 := by
  decide +kernel

theorem goodTreeChunkCertificate_519 :
    treeCertificate goodLookup goodTreeChunk_519 := by
  decide +kernel

theorem goodTreeChunkCertificate_520 :
    treeCertificate goodLookup goodTreeChunk_520 := by
  decide +kernel

theorem goodTreeChunkCertificate_521 :
    treeCertificate goodLookup goodTreeChunk_521 := by
  decide +kernel

theorem goodTreeChunkCertificate_522 :
    treeCertificate goodLookup goodTreeChunk_522 := by
  decide +kernel

theorem goodTreeChunkCertificate_523 :
    treeCertificate goodLookup goodTreeChunk_523 := by
  decide +kernel

theorem goodTreeChunkCertificate_524 :
    treeCertificate goodLookup goodTreeChunk_524 := by
  decide +kernel

theorem goodTreeChunkCertificate_525 :
    treeCertificate goodLookup goodTreeChunk_525 := by
  decide +kernel

theorem goodTreeChunkCertificate_526 :
    treeCertificate goodLookup goodTreeChunk_526 := by
  decide +kernel

theorem goodTreeChunkCertificate_527 :
    treeCertificate goodLookup goodTreeChunk_527 := by
  decide +kernel

theorem goodTreeChunkCertificate_528 :
    treeCertificate goodLookup goodTreeChunk_528 := by
  decide +kernel

theorem goodTreeChunkCertificate_529 :
    treeCertificate goodLookup goodTreeChunk_529 := by
  decide +kernel

theorem goodTreeChunkCertificate_530 :
    treeCertificate goodLookup goodTreeChunk_530 := by
  decide +kernel

theorem goodTreeChunkCertificate_531 :
    treeCertificate goodLookup goodTreeChunk_531 := by
  decide +kernel

theorem goodTreeChunkCertificate_532 :
    treeCertificate goodLookup goodTreeChunk_532 := by
  decide +kernel

theorem goodTreeChunkCertificate_533 :
    treeCertificate goodLookup goodTreeChunk_533 := by
  decide +kernel

theorem goodTreeChunkCertificate_534 :
    treeCertificate goodLookup goodTreeChunk_534 := by
  decide +kernel

theorem goodTreeChunkCertificate_535 :
    treeCertificate goodLookup goodTreeChunk_535 := by
  decide +kernel

theorem goodTreeChunkCertificate_536 :
    treeCertificate goodLookup goodTreeChunk_536 := by
  decide +kernel

theorem goodTreeChunkCertificate_537 :
    treeCertificate goodLookup goodTreeChunk_537 := by
  decide +kernel

theorem goodTreeChunkCertificate_538 :
    treeCertificate goodLookup goodTreeChunk_538 := by
  decide +kernel

theorem goodTreeChunkCertificate_539 :
    treeCertificate goodLookup goodTreeChunk_539 := by
  decide +kernel

theorem goodTreeChunkCertificate_540 :
    treeCertificate goodLookup goodTreeChunk_540 := by
  decide +kernel

theorem goodTreeChunkCertificate_541 :
    treeCertificate goodLookup goodTreeChunk_541 := by
  decide +kernel

theorem goodTreeChunkCertificate_542 :
    treeCertificate goodLookup goodTreeChunk_542 := by
  decide +kernel

theorem goodTreeChunkCertificate_543 :
    treeCertificate goodLookup goodTreeChunk_543 := by
  decide +kernel

theorem goodTreeChunkCertificate_544 :
    treeCertificate goodLookup goodTreeChunk_544 := by
  decide +kernel

theorem goodTreeChunkCertificate_545 :
    treeCertificate goodLookup goodTreeChunk_545 := by
  decide +kernel

theorem goodTreeChunkCertificate_546 :
    treeCertificate goodLookup goodTreeChunk_546 := by
  decide +kernel

theorem goodTreeChunkCertificate_547 :
    treeCertificate goodLookup goodTreeChunk_547 := by
  decide +kernel

theorem goodTreeChunkCertificate_548 :
    treeCertificate goodLookup goodTreeChunk_548 := by
  decide +kernel

theorem goodTreeChunkCertificate_549 :
    treeCertificate goodLookup goodTreeChunk_549 := by
  decide +kernel

theorem goodTreeChunkCertificate_550 :
    treeCertificate goodLookup goodTreeChunk_550 := by
  decide +kernel

theorem goodTreeChunkCertificate_551 :
    treeCertificate goodLookup goodTreeChunk_551 := by
  decide +kernel

theorem goodTreeChunkCertificate_552 :
    treeCertificate goodLookup goodTreeChunk_552 := by
  decide +kernel

theorem goodTreeChunkCertificate_553 :
    treeCertificate goodLookup goodTreeChunk_553 := by
  decide +kernel

theorem goodTreeChunkCertificate_554 :
    treeCertificate goodLookup goodTreeChunk_554 := by
  decide +kernel

theorem goodTreeChunkCertificate_555 :
    treeCertificate goodLookup goodTreeChunk_555 := by
  decide +kernel

theorem goodTreeChunkCertificate_556 :
    treeCertificate goodLookup goodTreeChunk_556 := by
  decide +kernel

theorem goodTreeChunkCertificate_557 :
    treeCertificate goodLookup goodTreeChunk_557 := by
  decide +kernel

theorem goodTreeChunkCertificate_558 :
    treeCertificate goodLookup goodTreeChunk_558 := by
  decide +kernel

theorem goodTreeChunkCertificate_559 :
    treeCertificate goodLookup goodTreeChunk_559 := by
  decide +kernel

theorem goodTreeChunkCertificate_560 :
    treeCertificate goodLookup goodTreeChunk_560 := by
  decide +kernel

theorem goodTreeChunkCertificate_561 :
    treeCertificate goodLookup goodTreeChunk_561 := by
  decide +kernel

theorem goodTreeChunkCertificate_562 :
    treeCertificate goodLookup goodTreeChunk_562 := by
  decide +kernel

theorem goodTreeChunkCertificate_563 :
    treeCertificate goodLookup goodTreeChunk_563 := by
  decide +kernel

theorem goodTreeChunkCertificate_564 :
    treeCertificate goodLookup goodTreeChunk_564 := by
  decide +kernel

theorem goodTreeChunkCertificate_565 :
    treeCertificate goodLookup goodTreeChunk_565 := by
  decide +kernel

theorem goodTreeChunkCertificate_566 :
    treeCertificate goodLookup goodTreeChunk_566 := by
  decide +kernel

theorem goodTreeChunkCertificate_567 :
    treeCertificate goodLookup goodTreeChunk_567 := by
  decide +kernel

theorem goodTreeChunkCertificate_568 :
    treeCertificate goodLookup goodTreeChunk_568 := by
  decide +kernel

theorem goodTreeChunkCertificate_569 :
    treeCertificate goodLookup goodTreeChunk_569 := by
  decide +kernel

theorem goodTreeChunkCertificate_570 :
    treeCertificate goodLookup goodTreeChunk_570 := by
  decide +kernel

theorem goodTreeChunkCertificate_571 :
    treeCertificate goodLookup goodTreeChunk_571 := by
  decide +kernel

theorem goodTreeChunkCertificate_572 :
    treeCertificate goodLookup goodTreeChunk_572 := by
  decide +kernel

theorem goodTreeChunkCertificate_573 :
    treeCertificate goodLookup goodTreeChunk_573 := by
  decide +kernel

theorem goodTreeChunkCertificate_574 :
    treeCertificate goodLookup goodTreeChunk_574 := by
  decide +kernel

theorem goodTreeChunkCertificate_575 :
    treeCertificate goodLookup goodTreeChunk_575 := by
  decide +kernel

theorem goodTreeChunkCertificate_576 :
    treeCertificate goodLookup goodTreeChunk_576 := by
  decide +kernel

theorem goodTreeChunkCertificate_577 :
    treeCertificate goodLookup goodTreeChunk_577 := by
  decide +kernel

theorem goodTreeChunkCertificate_578 :
    treeCertificate goodLookup goodTreeChunk_578 := by
  decide +kernel

theorem goodTreeChunkCertificate_579 :
    treeCertificate goodLookup goodTreeChunk_579 := by
  decide +kernel

theorem goodTreeChunkCertificate_580 :
    treeCertificate goodLookup goodTreeChunk_580 := by
  decide +kernel

theorem goodTreeChunkCertificate_581 :
    treeCertificate goodLookup goodTreeChunk_581 := by
  decide +kernel

theorem goodTreeChunkCertificate_582 :
    treeCertificate goodLookup goodTreeChunk_582 := by
  decide +kernel

theorem goodTreeChunkCertificate_583 :
    treeCertificate goodLookup goodTreeChunk_583 := by
  decide +kernel

theorem goodTreeChunkCertificate_584 :
    treeCertificate goodLookup goodTreeChunk_584 := by
  decide +kernel

theorem goodTreeChunkCertificate_585 :
    treeCertificate goodLookup goodTreeChunk_585 := by
  decide +kernel

theorem goodTreeChunkCertificate_586 :
    treeCertificate goodLookup goodTreeChunk_586 := by
  decide +kernel

theorem goodTreeChunkCertificate_587 :
    treeCertificate goodLookup goodTreeChunk_587 := by
  decide +kernel

theorem goodTreeChunkCertificate_588 :
    treeCertificate goodLookup goodTreeChunk_588 := by
  decide +kernel

theorem goodTreeChunkCertificate_589 :
    treeCertificate goodLookup goodTreeChunk_589 := by
  decide +kernel

theorem goodTreeChunkCertificate_590 :
    treeCertificate goodLookup goodTreeChunk_590 := by
  decide +kernel

theorem goodTreeChunkCertificate_591 :
    treeCertificate goodLookup goodTreeChunk_591 := by
  decide +kernel

theorem goodTreeChunkCertificate_592 :
    treeCertificate goodLookup goodTreeChunk_592 := by
  decide +kernel

theorem goodTreeChunkCertificate_593 :
    treeCertificate goodLookup goodTreeChunk_593 := by
  decide +kernel

theorem goodTreeChunkCertificate_594 :
    treeCertificate goodLookup goodTreeChunk_594 := by
  decide +kernel

theorem goodTreeChunkCertificate_595 :
    treeCertificate goodLookup goodTreeChunk_595 := by
  decide +kernel

theorem goodTreeChunkCertificate_596 :
    treeCertificate goodLookup goodTreeChunk_596 := by
  decide +kernel

theorem goodTreeChunkCertificate_597 :
    treeCertificate goodLookup goodTreeChunk_597 := by
  decide +kernel

theorem goodTreeChunkCertificate_598 :
    treeCertificate goodLookup goodTreeChunk_598 := by
  decide +kernel

theorem goodTreeChunkCertificate_599 :
    treeCertificate goodLookup goodTreeChunk_599 := by
  decide +kernel

theorem goodTreeChunkCertificate_600 :
    treeCertificate goodLookup goodTreeChunk_600 := by
  decide +kernel

theorem goodTreeChunkCertificate_601 :
    treeCertificate goodLookup goodTreeChunk_601 := by
  decide +kernel

theorem goodTreeChunkCertificate_602 :
    treeCertificate goodLookup goodTreeChunk_602 := by
  decide +kernel

theorem goodTreeChunkCertificate_603 :
    treeCertificate goodLookup goodTreeChunk_603 := by
  decide +kernel

theorem goodTreeChunkCertificate_604 :
    treeCertificate goodLookup goodTreeChunk_604 := by
  decide +kernel

theorem goodTreeChunkCertificate_605 :
    treeCertificate goodLookup goodTreeChunk_605 := by
  decide +kernel

theorem goodTreeChunkCertificate_606 :
    treeCertificate goodLookup goodTreeChunk_606 := by
  decide +kernel

theorem goodTreeChunkCertificate_607 :
    treeCertificate goodLookup goodTreeChunk_607 := by
  decide +kernel

theorem goodTreeChunkCertificate_608 :
    treeCertificate goodLookup goodTreeChunk_608 := by
  decide +kernel

theorem goodTreeChunkCertificate_609 :
    treeCertificate goodLookup goodTreeChunk_609 := by
  decide +kernel

theorem goodTreeChunkCertificate_610 :
    treeCertificate goodLookup goodTreeChunk_610 := by
  decide +kernel

theorem goodTreeChunkCertificate_611 :
    treeCertificate goodLookup goodTreeChunk_611 := by
  decide +kernel

theorem goodTreeChunkCertificate_612 :
    treeCertificate goodLookup goodTreeChunk_612 := by
  decide +kernel

theorem goodTreeChunkCertificate_613 :
    treeCertificate goodLookup goodTreeChunk_613 := by
  decide +kernel

theorem goodTreeChunkCertificate_614 :
    treeCertificate goodLookup goodTreeChunk_614 := by
  decide +kernel

theorem goodTreeChunkCertificate_615 :
    treeCertificate goodLookup goodTreeChunk_615 := by
  decide +kernel

theorem goodTreeChunkCertificate_616 :
    treeCertificate goodLookup goodTreeChunk_616 := by
  decide +kernel

theorem goodTreeChunkCertificate_617 :
    treeCertificate goodLookup goodTreeChunk_617 := by
  decide +kernel

theorem goodTreeChunkCertificate_618 :
    treeCertificate goodLookup goodTreeChunk_618 := by
  decide +kernel

theorem goodTreeChunkCertificate_619 :
    treeCertificate goodLookup goodTreeChunk_619 := by
  decide +kernel

theorem goodTreeChunkCertificate_620 :
    treeCertificate goodLookup goodTreeChunk_620 := by
  decide +kernel

theorem goodTreeChunkCertificate_621 :
    treeCertificate goodLookup goodTreeChunk_621 := by
  decide +kernel

theorem goodTreeChunkCertificate_622 :
    treeCertificate goodLookup goodTreeChunk_622 := by
  decide +kernel

theorem goodTreeChunkCertificate_623 :
    treeCertificate goodLookup goodTreeChunk_623 := by
  decide +kernel

theorem goodTreeChunkCertificate_624 :
    treeCertificate goodLookup goodTreeChunk_624 := by
  decide +kernel

theorem goodTreeChunkCertificate_625 :
    treeCertificate goodLookup goodTreeChunk_625 := by
  decide +kernel

theorem goodTreeChunkCertificate_626 :
    treeCertificate goodLookup goodTreeChunk_626 := by
  decide +kernel

theorem goodTreeChunkCertificate_627 :
    treeCertificate goodLookup goodTreeChunk_627 := by
  decide +kernel

theorem goodTreeChunkCertificate_628 :
    treeCertificate goodLookup goodTreeChunk_628 := by
  decide +kernel

theorem goodTreeChunkCertificate_629 :
    treeCertificate goodLookup goodTreeChunk_629 := by
  decide +kernel

theorem goodTreeChunkCertificate_630 :
    treeCertificate goodLookup goodTreeChunk_630 := by
  decide +kernel

theorem goodTreeChunkCertificate_631 :
    treeCertificate goodLookup goodTreeChunk_631 := by
  decide +kernel

theorem goodTreeChunkCertificate_632 :
    treeCertificate goodLookup goodTreeChunk_632 := by
  decide +kernel

theorem goodTreeTopCertificate_0000 :
    treeCertificate goodLookup goodTreeTop_0000 := by
  simpa [goodTreeTop_0000] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 47)
      goodTreeChunkCertificate_000 goodTreeChunkCertificate_001)

theorem goodTreeTopCertificate_0001 :
    treeCertificate goodLookup goodTreeTop_0001 := by
  simpa [goodTreeTop_0001] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 134)
      goodTreeChunkCertificate_002 goodTreeChunkCertificate_003)

theorem goodTreeTopCertificate_0002 :
    treeCertificate goodLookup goodTreeTop_0002 := by
  simpa [goodTreeTop_0002] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 88)
      goodTreeTopCertificate_0000 goodTreeTopCertificate_0001)

theorem goodTreeTopCertificate_0003 :
    treeCertificate goodLookup goodTreeTop_0003 := by
  simpa [goodTreeTop_0003] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 209)
      goodTreeChunkCertificate_004 goodTreeChunkCertificate_005)

theorem goodTreeTopCertificate_0004 :
    treeCertificate goodLookup goodTreeTop_0004 := by
  simpa [goodTreeTop_0004] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 337)
      goodTreeChunkCertificate_007 goodTreeChunkCertificate_008)

theorem goodTreeTopCertificate_0005 :
    treeCertificate goodLookup goodTreeTop_0005 := by
  simpa [goodTreeTop_0005] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 297)
      goodTreeChunkCertificate_006 goodTreeTopCertificate_0004)

theorem goodTreeTopCertificate_0006 :
    treeCertificate goodLookup goodTreeTop_0006 := by
  simpa [goodTreeTop_0006] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 256)
      goodTreeTopCertificate_0003 goodTreeTopCertificate_0005)

theorem goodTreeTopCertificate_0007 :
    treeCertificate goodLookup goodTreeTop_0007 := by
  simpa [goodTreeTop_0007] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 170)
      goodTreeTopCertificate_0002 goodTreeTopCertificate_0006)

theorem goodTreeTopCertificate_0008 :
    treeCertificate goodLookup goodTreeTop_0008 := by
  simpa [goodTreeTop_0008] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 418)
      goodTreeChunkCertificate_009 goodTreeChunkCertificate_010)

theorem goodTreeTopCertificate_0009 :
    treeCertificate goodLookup goodTreeTop_0009 := by
  simpa [goodTreeTop_0009] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 545)
      goodTreeChunkCertificate_012 goodTreeChunkCertificate_013)

theorem goodTreeTopCertificate_0010 :
    treeCertificate goodLookup goodTreeTop_0010 := by
  simpa [goodTreeTop_0010] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 507)
      goodTreeChunkCertificate_011 goodTreeTopCertificate_0009)

theorem goodTreeTopCertificate_0011 :
    treeCertificate goodLookup goodTreeTop_0011 := by
  simpa [goodTreeTop_0011] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 457)
      goodTreeTopCertificate_0008 goodTreeTopCertificate_0010)

theorem goodTreeTopCertificate_0012 :
    treeCertificate goodLookup goodTreeTop_0012 := by
  simpa [goodTreeTop_0012] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 629)
      goodTreeChunkCertificate_014 goodTreeChunkCertificate_015)

theorem goodTreeTopCertificate_0013 :
    treeCertificate goodLookup goodTreeTop_0013 := by
  simpa [goodTreeTop_0013] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 753)
      goodTreeChunkCertificate_017 goodTreeChunkCertificate_018)

theorem goodTreeTopCertificate_0014 :
    treeCertificate goodLookup goodTreeTop_0014 := by
  simpa [goodTreeTop_0014] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 706)
      goodTreeChunkCertificate_016 goodTreeTopCertificate_0013)

theorem goodTreeTopCertificate_0015 :
    treeCertificate goodLookup goodTreeTop_0015 := by
  simpa [goodTreeTop_0015] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 665)
      goodTreeTopCertificate_0012 goodTreeTopCertificate_0014)

theorem goodTreeTopCertificate_0016 :
    treeCertificate goodLookup goodTreeTop_0016 := by
  simpa [goodTreeTop_0016] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 589)
      goodTreeTopCertificate_0011 goodTreeTopCertificate_0015)

theorem goodTreeTopCertificate_0017 :
    treeCertificate goodLookup goodTreeTop_0017 := by
  simpa [goodTreeTop_0017] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 383)
      goodTreeTopCertificate_0007 goodTreeTopCertificate_0016)

theorem goodTreeTopCertificate_0018 :
    treeCertificate goodLookup goodTreeTop_0018 := by
  simpa [goodTreeTop_0018] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 840)
      goodTreeChunkCertificate_019 goodTreeChunkCertificate_020)

theorem goodTreeTopCertificate_0019 :
    treeCertificate goodLookup goodTreeTop_0019 := by
  simpa [goodTreeTop_0019] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 962)
      goodTreeChunkCertificate_022 goodTreeChunkCertificate_023)

theorem goodTreeTopCertificate_0020 :
    treeCertificate goodLookup goodTreeTop_0020 := by
  simpa [goodTreeTop_0020] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 912)
      goodTreeChunkCertificate_021 goodTreeTopCertificate_0019)

theorem goodTreeTopCertificate_0021 :
    treeCertificate goodLookup goodTreeTop_0021 := by
  simpa [goodTreeTop_0021] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 876)
      goodTreeTopCertificate_0018 goodTreeTopCertificate_0020)

theorem goodTreeTopCertificate_0022 :
    treeCertificate goodLookup goodTreeTop_0022 := by
  simpa [goodTreeTop_0022] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1048)
      goodTreeChunkCertificate_024 goodTreeChunkCertificate_025)

theorem goodTreeTopCertificate_0023 :
    treeCertificate goodLookup goodTreeTop_0023 := by
  simpa [goodTreeTop_0023] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1176)
      goodTreeChunkCertificate_027 goodTreeChunkCertificate_028)

theorem goodTreeTopCertificate_0024 :
    treeCertificate goodLookup goodTreeTop_0024 := by
  simpa [goodTreeTop_0024] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1135)
      goodTreeChunkCertificate_026 goodTreeTopCertificate_0023)

theorem goodTreeTopCertificate_0025 :
    treeCertificate goodLookup goodTreeTop_0025 := by
  simpa [goodTreeTop_0025] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1098)
      goodTreeTopCertificate_0022 goodTreeTopCertificate_0024)

theorem goodTreeTopCertificate_0026 :
    treeCertificate goodLookup goodTreeTop_0026 := by
  simpa [goodTreeTop_0026] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1007)
      goodTreeTopCertificate_0021 goodTreeTopCertificate_0025)

theorem goodTreeTopCertificate_0027 :
    treeCertificate goodLookup goodTreeTop_0027 := by
  simpa [goodTreeTop_0027] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1269)
      goodTreeChunkCertificate_029 goodTreeChunkCertificate_030)

theorem goodTreeTopCertificate_0028 :
    treeCertificate goodLookup goodTreeTop_0028 := by
  simpa [goodTreeTop_0028] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1394)
      goodTreeChunkCertificate_032 goodTreeChunkCertificate_033)

theorem goodTreeTopCertificate_0029 :
    treeCertificate goodLookup goodTreeTop_0029 := by
  simpa [goodTreeTop_0029] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1357)
      goodTreeChunkCertificate_031 goodTreeTopCertificate_0028)

theorem goodTreeTopCertificate_0030 :
    treeCertificate goodLookup goodTreeTop_0030 := by
  simpa [goodTreeTop_0030] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1312)
      goodTreeTopCertificate_0027 goodTreeTopCertificate_0029)

theorem goodTreeTopCertificate_0031 :
    treeCertificate goodLookup goodTreeTop_0031 := by
  simpa [goodTreeTop_0031] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1490)
      goodTreeChunkCertificate_034 goodTreeChunkCertificate_035)

theorem goodTreeTopCertificate_0032 :
    treeCertificate goodLookup goodTreeTop_0032 := by
  simpa [goodTreeTop_0032] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1616)
      goodTreeChunkCertificate_037 goodTreeChunkCertificate_038)

theorem goodTreeTopCertificate_0033 :
    treeCertificate goodLookup goodTreeTop_0033 := by
  simpa [goodTreeTop_0033] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1580)
      goodTreeChunkCertificate_036 goodTreeTopCertificate_0032)

theorem goodTreeTopCertificate_0034 :
    treeCertificate goodLookup goodTreeTop_0034 := by
  simpa [goodTreeTop_0034] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1532)
      goodTreeTopCertificate_0031 goodTreeTopCertificate_0033)

theorem goodTreeTopCertificate_0035 :
    treeCertificate goodLookup goodTreeTop_0035 := by
  simpa [goodTreeTop_0035] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1448)
      goodTreeTopCertificate_0030 goodTreeTopCertificate_0034)

theorem goodTreeTopCertificate_0036 :
    treeCertificate goodLookup goodTreeTop_0036 := by
  simpa [goodTreeTop_0036] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1230)
      goodTreeTopCertificate_0026 goodTreeTopCertificate_0035)

theorem goodTreeTopCertificate_0037 :
    treeCertificate goodLookup goodTreeTop_0037 := by
  simpa [goodTreeTop_0037] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 794)
      goodTreeTopCertificate_0017 goodTreeTopCertificate_0036)

theorem goodTreeTopCertificate_0038 :
    treeCertificate goodLookup goodTreeTop_0038 := by
  simpa [goodTreeTop_0038] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1708)
      goodTreeChunkCertificate_039 goodTreeChunkCertificate_040)

theorem goodTreeTopCertificate_0039 :
    treeCertificate goodLookup goodTreeTop_0039 := by
  simpa [goodTreeTop_0039] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1828)
      goodTreeChunkCertificate_042 goodTreeChunkCertificate_043)

theorem goodTreeTopCertificate_0040 :
    treeCertificate goodLookup goodTreeTop_0040 := by
  simpa [goodTreeTop_0040] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1792)
      goodTreeChunkCertificate_041 goodTreeTopCertificate_0039)

theorem goodTreeTopCertificate_0041 :
    treeCertificate goodLookup goodTreeTop_0041 := by
  simpa [goodTreeTop_0041] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1748)
      goodTreeTopCertificate_0038 goodTreeTopCertificate_0040)

theorem goodTreeTopCertificate_0042 :
    treeCertificate goodLookup goodTreeTop_0042 := by
  simpa [goodTreeTop_0042] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1913)
      goodTreeChunkCertificate_044 goodTreeChunkCertificate_045)

theorem goodTreeTopCertificate_0043 :
    treeCertificate goodLookup goodTreeTop_0043 := by
  simpa [goodTreeTop_0043] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2038)
      goodTreeChunkCertificate_047 goodTreeChunkCertificate_048)

theorem goodTreeTopCertificate_0044 :
    treeCertificate goodLookup goodTreeTop_0044 := by
  simpa [goodTreeTop_0044] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1994)
      goodTreeChunkCertificate_046 goodTreeTopCertificate_0043)

theorem goodTreeTopCertificate_0045 :
    treeCertificate goodLookup goodTreeTop_0045 := by
  simpa [goodTreeTop_0045] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1954)
      goodTreeTopCertificate_0042 goodTreeTopCertificate_0044)

theorem goodTreeTopCertificate_0046 :
    treeCertificate goodLookup goodTreeTop_0046 := by
  simpa [goodTreeTop_0046] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1866)
      goodTreeTopCertificate_0041 goodTreeTopCertificate_0045)

theorem goodTreeTopCertificate_0047 :
    treeCertificate goodLookup goodTreeTop_0047 := by
  simpa [goodTreeTop_0047] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2112)
      goodTreeChunkCertificate_049 goodTreeChunkCertificate_050)

theorem goodTreeTopCertificate_0048 :
    treeCertificate goodLookup goodTreeTop_0048 := by
  simpa [goodTreeTop_0048] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2277)
      goodTreeChunkCertificate_052 goodTreeChunkCertificate_053)

theorem goodTreeTopCertificate_0049 :
    treeCertificate goodLookup goodTreeTop_0049 := by
  simpa [goodTreeTop_0049] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2223)
      goodTreeChunkCertificate_051 goodTreeTopCertificate_0048)

theorem goodTreeTopCertificate_0050 :
    treeCertificate goodLookup goodTreeTop_0050 := by
  simpa [goodTreeTop_0050] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2174)
      goodTreeTopCertificate_0047 goodTreeTopCertificate_0049)

theorem goodTreeTopCertificate_0051 :
    treeCertificate goodLookup goodTreeTop_0051 := by
  simpa [goodTreeTop_0051] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2375)
      goodTreeChunkCertificate_054 goodTreeChunkCertificate_055)

theorem goodTreeTopCertificate_0052 :
    treeCertificate goodLookup goodTreeTop_0052 := by
  simpa [goodTreeTop_0052] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2528)
      goodTreeChunkCertificate_057 goodTreeChunkCertificate_058)

theorem goodTreeTopCertificate_0053 :
    treeCertificate goodLookup goodTreeTop_0053 := by
  simpa [goodTreeTop_0053] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2481)
      goodTreeChunkCertificate_056 goodTreeTopCertificate_0052)

theorem goodTreeTopCertificate_0054 :
    treeCertificate goodLookup goodTreeTop_0054 := by
  simpa [goodTreeTop_0054] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2432)
      goodTreeTopCertificate_0051 goodTreeTopCertificate_0053)

theorem goodTreeTopCertificate_0055 :
    treeCertificate goodLookup goodTreeTop_0055 := by
  simpa [goodTreeTop_0055] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2320)
      goodTreeTopCertificate_0050 goodTreeTopCertificate_0054)

theorem goodTreeTopCertificate_0056 :
    treeCertificate goodLookup goodTreeTop_0056 := by
  simpa [goodTreeTop_0056] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2075)
      goodTreeTopCertificate_0046 goodTreeTopCertificate_0055)

theorem goodTreeTopCertificate_0057 :
    treeCertificate goodLookup goodTreeTop_0057 := by
  simpa [goodTreeTop_0057] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2637)
      goodTreeChunkCertificate_059 goodTreeChunkCertificate_060)

theorem goodTreeTopCertificate_0058 :
    treeCertificate goodLookup goodTreeTop_0058 := by
  simpa [goodTreeTop_0058] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2784)
      goodTreeChunkCertificate_062 goodTreeChunkCertificate_063)

theorem goodTreeTopCertificate_0059 :
    treeCertificate goodLookup goodTreeTop_0059 := by
  simpa [goodTreeTop_0059] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2743)
      goodTreeChunkCertificate_061 goodTreeTopCertificate_0058)

theorem goodTreeTopCertificate_0060 :
    treeCertificate goodLookup goodTreeTop_0060 := by
  simpa [goodTreeTop_0060] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2686)
      goodTreeTopCertificate_0057 goodTreeTopCertificate_0059)

theorem goodTreeTopCertificate_0061 :
    treeCertificate goodLookup goodTreeTop_0061 := by
  simpa [goodTreeTop_0061] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2914)
      goodTreeChunkCertificate_064 goodTreeChunkCertificate_065)

theorem goodTreeTopCertificate_0062 :
    treeCertificate goodLookup goodTreeTop_0062 := by
  simpa [goodTreeTop_0062] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3125)
      goodTreeChunkCertificate_067 goodTreeChunkCertificate_068)

theorem goodTreeTopCertificate_0063 :
    treeCertificate goodLookup goodTreeTop_0063 := by
  simpa [goodTreeTop_0063] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3045)
      goodTreeChunkCertificate_066 goodTreeTopCertificate_0062)

theorem goodTreeTopCertificate_0064 :
    treeCertificate goodLookup goodTreeTop_0064 := by
  simpa [goodTreeTop_0064] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2980)
      goodTreeTopCertificate_0061 goodTreeTopCertificate_0063)

theorem goodTreeTopCertificate_0065 :
    treeCertificate goodLookup goodTreeTop_0065 := by
  simpa [goodTreeTop_0065] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2829)
      goodTreeTopCertificate_0060 goodTreeTopCertificate_0064)

theorem goodTreeTopCertificate_0066 :
    treeCertificate goodLookup goodTreeTop_0066 := by
  simpa [goodTreeTop_0066] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3263)
      goodTreeChunkCertificate_069 goodTreeChunkCertificate_070)

theorem goodTreeTopCertificate_0067 :
    treeCertificate goodLookup goodTreeTop_0067 := by
  simpa [goodTreeTop_0067] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3475)
      goodTreeChunkCertificate_072 goodTreeChunkCertificate_073)

theorem goodTreeTopCertificate_0068 :
    treeCertificate goodLookup goodTreeTop_0068 := by
  simpa [goodTreeTop_0068] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3404)
      goodTreeChunkCertificate_071 goodTreeTopCertificate_0067)

theorem goodTreeTopCertificate_0069 :
    treeCertificate goodLookup goodTreeTop_0069 := by
  simpa [goodTreeTop_0069] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3338)
      goodTreeTopCertificate_0066 goodTreeTopCertificate_0068)

theorem goodTreeTopCertificate_0070 :
    treeCertificate goodLookup goodTreeTop_0070 := by
  simpa [goodTreeTop_0070] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3599)
      goodTreeChunkCertificate_074 goodTreeChunkCertificate_075)

theorem goodTreeTopCertificate_0071 :
    treeCertificate goodLookup goodTreeTop_0071 := by
  simpa [goodTreeTop_0071] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3727)
      goodTreeChunkCertificate_077 goodTreeChunkCertificate_078)

theorem goodTreeTopCertificate_0072 :
    treeCertificate goodLookup goodTreeTop_0072 := by
  simpa [goodTreeTop_0072] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3677)
      goodTreeChunkCertificate_076 goodTreeTopCertificate_0071)

theorem goodTreeTopCertificate_0073 :
    treeCertificate goodLookup goodTreeTop_0073 := by
  simpa [goodTreeTop_0073] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3636)
      goodTreeTopCertificate_0070 goodTreeTopCertificate_0072)

theorem goodTreeTopCertificate_0074 :
    treeCertificate goodLookup goodTreeTop_0074 := by
  simpa [goodTreeTop_0074] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3539)
      goodTreeTopCertificate_0069 goodTreeTopCertificate_0073)

theorem goodTreeTopCertificate_0075 :
    treeCertificate goodLookup goodTreeTop_0075 := by
  simpa [goodTreeTop_0075] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3189)
      goodTreeTopCertificate_0065 goodTreeTopCertificate_0074)

theorem goodTreeTopCertificate_0076 :
    treeCertificate goodLookup goodTreeTop_0076 := by
  simpa [goodTreeTop_0076] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 2574)
      goodTreeTopCertificate_0056 goodTreeTopCertificate_0075)

theorem goodTreeTopCertificate_0077 :
    treeCertificate goodLookup goodTreeTop_0077 := by
  simpa [goodTreeTop_0077] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 1662)
      goodTreeTopCertificate_0037 goodTreeTopCertificate_0076)

theorem goodTreeTopCertificate_0078 :
    treeCertificate goodLookup goodTreeTop_0078 := by
  simpa [goodTreeTop_0078] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3825)
      goodTreeChunkCertificate_079 goodTreeChunkCertificate_080)

theorem goodTreeTopCertificate_0079 :
    treeCertificate goodLookup goodTreeTop_0079 := by
  simpa [goodTreeTop_0079] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3906)
      goodTreeChunkCertificate_081 goodTreeChunkCertificate_082)

theorem goodTreeTopCertificate_0080 :
    treeCertificate goodLookup goodTreeTop_0080 := by
  simpa [goodTreeTop_0080] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3865)
      goodTreeTopCertificate_0078 goodTreeTopCertificate_0079)

theorem goodTreeTopCertificate_0081 :
    treeCertificate goodLookup goodTreeTop_0081 := by
  simpa [goodTreeTop_0081] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3995)
      goodTreeChunkCertificate_083 goodTreeChunkCertificate_084)

theorem goodTreeTopCertificate_0082 :
    treeCertificate goodLookup goodTreeTop_0082 := by
  simpa [goodTreeTop_0082] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4224)
      goodTreeChunkCertificate_086 goodTreeChunkCertificate_087)

theorem goodTreeTopCertificate_0083 :
    treeCertificate goodLookup goodTreeTop_0083 := by
  simpa [goodTreeTop_0083] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4150)
      goodTreeChunkCertificate_085 goodTreeTopCertificate_0082)

theorem goodTreeTopCertificate_0084 :
    treeCertificate goodLookup goodTreeTop_0084 := by
  simpa [goodTreeTop_0084] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4076)
      goodTreeTopCertificate_0081 goodTreeTopCertificate_0083)

theorem goodTreeTopCertificate_0085 :
    treeCertificate goodLookup goodTreeTop_0085 := by
  simpa [goodTreeTop_0085] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3955)
      goodTreeTopCertificate_0080 goodTreeTopCertificate_0084)

theorem goodTreeTopCertificate_0086 :
    treeCertificate goodLookup goodTreeTop_0086 := by
  simpa [goodTreeTop_0086] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4390)
      goodTreeChunkCertificate_088 goodTreeChunkCertificate_089)

theorem goodTreeTopCertificate_0087 :
    treeCertificate goodLookup goodTreeTop_0087 := by
  simpa [goodTreeTop_0087] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4628)
      goodTreeChunkCertificate_091 goodTreeChunkCertificate_092)

theorem goodTreeTopCertificate_0088 :
    treeCertificate goodLookup goodTreeTop_0088 := by
  simpa [goodTreeTop_0088] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4557)
      goodTreeChunkCertificate_090 goodTreeTopCertificate_0087)

theorem goodTreeTopCertificate_0089 :
    treeCertificate goodLookup goodTreeTop_0089 := by
  simpa [goodTreeTop_0089] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4462)
      goodTreeTopCertificate_0086 goodTreeTopCertificate_0088)

theorem goodTreeTopCertificate_0090 :
    treeCertificate goodLookup goodTreeTop_0090 := by
  simpa [goodTreeTop_0090] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4798)
      goodTreeChunkCertificate_093 goodTreeChunkCertificate_094)

theorem goodTreeTopCertificate_0091 :
    treeCertificate goodLookup goodTreeTop_0091 := by
  simpa [goodTreeTop_0091] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5038)
      goodTreeChunkCertificate_096 goodTreeChunkCertificate_097)

theorem goodTreeTopCertificate_0092 :
    treeCertificate goodLookup goodTreeTop_0092 := by
  simpa [goodTreeTop_0092] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4940)
      goodTreeChunkCertificate_095 goodTreeTopCertificate_0091)

theorem goodTreeTopCertificate_0093 :
    treeCertificate goodLookup goodTreeTop_0093 := by
  simpa [goodTreeTop_0093] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4867)
      goodTreeTopCertificate_0090 goodTreeTopCertificate_0092)

theorem goodTreeTopCertificate_0094 :
    treeCertificate goodLookup goodTreeTop_0094 := by
  simpa [goodTreeTop_0094] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4702)
      goodTreeTopCertificate_0089 goodTreeTopCertificate_0093)

theorem goodTreeTopCertificate_0095 :
    treeCertificate goodLookup goodTreeTop_0095 := by
  simpa [goodTreeTop_0095] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 4319)
      goodTreeTopCertificate_0085 goodTreeTopCertificate_0094)

theorem goodTreeTopCertificate_0096 :
    treeCertificate goodLookup goodTreeTop_0096 := by
  simpa [goodTreeTop_0096] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5187)
      goodTreeChunkCertificate_098 goodTreeChunkCertificate_099)

theorem goodTreeTopCertificate_0097 :
    treeCertificate goodLookup goodTreeTop_0097 := by
  simpa [goodTreeTop_0097] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5353)
      goodTreeChunkCertificate_101 goodTreeChunkCertificate_102)

theorem goodTreeTopCertificate_0098 :
    treeCertificate goodLookup goodTreeTop_0098 := by
  simpa [goodTreeTop_0098] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5305)
      goodTreeChunkCertificate_100 goodTreeTopCertificate_0097)

theorem goodTreeTopCertificate_0099 :
    treeCertificate goodLookup goodTreeTop_0099 := by
  simpa [goodTreeTop_0099] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5253)
      goodTreeTopCertificate_0096 goodTreeTopCertificate_0098)

theorem goodTreeTopCertificate_0100 :
    treeCertificate goodLookup goodTreeTop_0100 := by
  simpa [goodTreeTop_0100] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5461)
      goodTreeChunkCertificate_103 goodTreeChunkCertificate_104)

theorem goodTreeTopCertificate_0101 :
    treeCertificate goodLookup goodTreeTop_0101 := by
  simpa [goodTreeTop_0101] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5609)
      goodTreeChunkCertificate_106 goodTreeChunkCertificate_107)

theorem goodTreeTopCertificate_0102 :
    treeCertificate goodLookup goodTreeTop_0102 := by
  simpa [goodTreeTop_0102] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5558)
      goodTreeChunkCertificate_105 goodTreeTopCertificate_0101)

theorem goodTreeTopCertificate_0103 :
    treeCertificate goodLookup goodTreeTop_0103 := by
  simpa [goodTreeTop_0103] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5517)
      goodTreeTopCertificate_0100 goodTreeTopCertificate_0102)

theorem goodTreeTopCertificate_0104 :
    treeCertificate goodLookup goodTreeTop_0104 := by
  simpa [goodTreeTop_0104] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5400)
      goodTreeTopCertificate_0099 goodTreeTopCertificate_0103)

theorem goodTreeTopCertificate_0105 :
    treeCertificate goodLookup goodTreeTop_0105 := by
  simpa [goodTreeTop_0105] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5719)
      goodTreeChunkCertificate_108 goodTreeChunkCertificate_109)

theorem goodTreeTopCertificate_0106 :
    treeCertificate goodLookup goodTreeTop_0106 := by
  simpa [goodTreeTop_0106] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5867)
      goodTreeChunkCertificate_111 goodTreeChunkCertificate_112)

theorem goodTreeTopCertificate_0107 :
    treeCertificate goodLookup goodTreeTop_0107 := by
  simpa [goodTreeTop_0107] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5818)
      goodTreeChunkCertificate_110 goodTreeTopCertificate_0106)

theorem goodTreeTopCertificate_0108 :
    treeCertificate goodLookup goodTreeTop_0108 := by
  simpa [goodTreeTop_0108] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5772)
      goodTreeTopCertificate_0105 goodTreeTopCertificate_0107)

theorem goodTreeTopCertificate_0109 :
    treeCertificate goodLookup goodTreeTop_0109 := by
  simpa [goodTreeTop_0109] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5981)
      goodTreeChunkCertificate_113 goodTreeChunkCertificate_114)

theorem goodTreeTopCertificate_0110 :
    treeCertificate goodLookup goodTreeTop_0110 := by
  simpa [goodTreeTop_0110] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6103)
      goodTreeChunkCertificate_116 goodTreeChunkCertificate_117)

theorem goodTreeTopCertificate_0111 :
    treeCertificate goodLookup goodTreeTop_0111 := by
  simpa [goodTreeTop_0111] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6055)
      goodTreeChunkCertificate_115 goodTreeTopCertificate_0110)

theorem goodTreeTopCertificate_0112 :
    treeCertificate goodLookup goodTreeTop_0112 := by
  simpa [goodTreeTop_0112] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6022)
      goodTreeTopCertificate_0109 goodTreeTopCertificate_0111)

theorem goodTreeTopCertificate_0113 :
    treeCertificate goodLookup goodTreeTop_0113 := by
  simpa [goodTreeTop_0113] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5921)
      goodTreeTopCertificate_0108 goodTreeTopCertificate_0112)

theorem goodTreeTopCertificate_0114 :
    treeCertificate goodLookup goodTreeTop_0114 := by
  simpa [goodTreeTop_0114] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5654)
      goodTreeTopCertificate_0104 goodTreeTopCertificate_0113)

theorem goodTreeTopCertificate_0115 :
    treeCertificate goodLookup goodTreeTop_0115 := by
  simpa [goodTreeTop_0115] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 5110)
      goodTreeTopCertificate_0095 goodTreeTopCertificate_0114)

theorem goodTreeTopCertificate_0116 :
    treeCertificate goodLookup goodTreeTop_0116 := by
  simpa [goodTreeTop_0116] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6210)
      goodTreeChunkCertificate_118 goodTreeChunkCertificate_119)

theorem goodTreeTopCertificate_0117 :
    treeCertificate goodLookup goodTreeTop_0117 := by
  simpa [goodTreeTop_0117] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6331)
      goodTreeChunkCertificate_121 goodTreeChunkCertificate_122)

theorem goodTreeTopCertificate_0118 :
    treeCertificate goodLookup goodTreeTop_0118 := by
  simpa [goodTreeTop_0118] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6288)
      goodTreeChunkCertificate_120 goodTreeTopCertificate_0117)

theorem goodTreeTopCertificate_0119 :
    treeCertificate goodLookup goodTreeTop_0119 := by
  simpa [goodTreeTop_0119] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6255)
      goodTreeTopCertificate_0116 goodTreeTopCertificate_0118)

theorem goodTreeTopCertificate_0120 :
    treeCertificate goodLookup goodTreeTop_0120 := by
  simpa [goodTreeTop_0120] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6443)
      goodTreeChunkCertificate_123 goodTreeChunkCertificate_124)

theorem goodTreeTopCertificate_0121 :
    treeCertificate goodLookup goodTreeTop_0121 := by
  simpa [goodTreeTop_0121] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6562)
      goodTreeChunkCertificate_126 goodTreeChunkCertificate_127)

theorem goodTreeTopCertificate_0122 :
    treeCertificate goodLookup goodTreeTop_0122 := by
  simpa [goodTreeTop_0122] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6521)
      goodTreeChunkCertificate_125 goodTreeTopCertificate_0121)

theorem goodTreeTopCertificate_0123 :
    treeCertificate goodLookup goodTreeTop_0123 := by
  simpa [goodTreeTop_0123] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6488)
      goodTreeTopCertificate_0120 goodTreeTopCertificate_0122)

theorem goodTreeTopCertificate_0124 :
    treeCertificate goodLookup goodTreeTop_0124 := by
  simpa [goodTreeTop_0124] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6387)
      goodTreeTopCertificate_0119 goodTreeTopCertificate_0123)

theorem goodTreeTopCertificate_0125 :
    treeCertificate goodLookup goodTreeTop_0125 := by
  simpa [goodTreeTop_0125] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6671)
      goodTreeChunkCertificate_128 goodTreeChunkCertificate_129)

theorem goodTreeTopCertificate_0126 :
    treeCertificate goodLookup goodTreeTop_0126 := by
  simpa [goodTreeTop_0126] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6795)
      goodTreeChunkCertificate_131 goodTreeChunkCertificate_132)

theorem goodTreeTopCertificate_0127 :
    treeCertificate goodLookup goodTreeTop_0127 := by
  simpa [goodTreeTop_0127] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6753)
      goodTreeChunkCertificate_130 goodTreeTopCertificate_0126)

theorem goodTreeTopCertificate_0128 :
    treeCertificate goodLookup goodTreeTop_0128 := by
  simpa [goodTreeTop_0128] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6721)
      goodTreeTopCertificate_0125 goodTreeTopCertificate_0127)

theorem goodTreeTopCertificate_0129 :
    treeCertificate goodLookup goodTreeTop_0129 := by
  simpa [goodTreeTop_0129] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6902)
      goodTreeChunkCertificate_133 goodTreeChunkCertificate_134)

theorem goodTreeTopCertificate_0130 :
    treeCertificate goodLookup goodTreeTop_0130 := by
  simpa [goodTreeTop_0130] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7025)
      goodTreeChunkCertificate_136 goodTreeChunkCertificate_137)

theorem goodTreeTopCertificate_0131 :
    treeCertificate goodLookup goodTreeTop_0131 := by
  simpa [goodTreeTop_0131] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6986)
      goodTreeChunkCertificate_135 goodTreeTopCertificate_0130)

theorem goodTreeTopCertificate_0132 :
    treeCertificate goodLookup goodTreeTop_0132 := by
  simpa [goodTreeTop_0132] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6954)
      goodTreeTopCertificate_0129 goodTreeTopCertificate_0131)

theorem goodTreeTopCertificate_0133 :
    treeCertificate goodLookup goodTreeTop_0133 := by
  simpa [goodTreeTop_0133] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6838)
      goodTreeTopCertificate_0128 goodTreeTopCertificate_0132)

theorem goodTreeTopCertificate_0134 :
    treeCertificate goodLookup goodTreeTop_0134 := by
  simpa [goodTreeTop_0134] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6606)
      goodTreeTopCertificate_0124 goodTreeTopCertificate_0133)

theorem goodTreeTopCertificate_0135 :
    treeCertificate goodLookup goodTreeTop_0135 := by
  simpa [goodTreeTop_0135] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7134)
      goodTreeChunkCertificate_138 goodTreeChunkCertificate_139)

theorem goodTreeTopCertificate_0136 :
    treeCertificate goodLookup goodTreeTop_0136 := by
  simpa [goodTreeTop_0136] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7257)
      goodTreeChunkCertificate_141 goodTreeChunkCertificate_142)

theorem goodTreeTopCertificate_0137 :
    treeCertificate goodLookup goodTreeTop_0137 := by
  simpa [goodTreeTop_0137] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7219)
      goodTreeChunkCertificate_140 goodTreeTopCertificate_0136)

theorem goodTreeTopCertificate_0138 :
    treeCertificate goodLookup goodTreeTop_0138 := by
  simpa [goodTreeTop_0138] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7186)
      goodTreeTopCertificate_0135 goodTreeTopCertificate_0137)

theorem goodTreeTopCertificate_0139 :
    treeCertificate goodLookup goodTreeTop_0139 := by
  simpa [goodTreeTop_0139] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7389)
      goodTreeChunkCertificate_143 goodTreeChunkCertificate_144)

theorem goodTreeTopCertificate_0140 :
    treeCertificate goodLookup goodTreeTop_0140 := by
  simpa [goodTreeTop_0140] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7633)
      goodTreeChunkCertificate_146 goodTreeChunkCertificate_147)

theorem goodTreeTopCertificate_0141 :
    treeCertificate goodLookup goodTreeTop_0141 := by
  simpa [goodTreeTop_0141] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7539)
      goodTreeChunkCertificate_145 goodTreeTopCertificate_0140)

theorem goodTreeTopCertificate_0142 :
    treeCertificate goodLookup goodTreeTop_0142 := by
  simpa [goodTreeTop_0142] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7470)
      goodTreeTopCertificate_0139 goodTreeTopCertificate_0141)

theorem goodTreeTopCertificate_0143 :
    treeCertificate goodLookup goodTreeTop_0143 := by
  simpa [goodTreeTop_0143] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7303)
      goodTreeTopCertificate_0138 goodTreeTopCertificate_0142)

theorem goodTreeTopCertificate_0144 :
    treeCertificate goodLookup goodTreeTop_0144 := by
  simpa [goodTreeTop_0144] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7781)
      goodTreeChunkCertificate_148 goodTreeChunkCertificate_149)

theorem goodTreeTopCertificate_0145 :
    treeCertificate goodLookup goodTreeTop_0145 := by
  simpa [goodTreeTop_0145] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8039)
      goodTreeChunkCertificate_151 goodTreeChunkCertificate_152)

theorem goodTreeTopCertificate_0146 :
    treeCertificate goodLookup goodTreeTop_0146 := by
  simpa [goodTreeTop_0146] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7956)
      goodTreeChunkCertificate_150 goodTreeTopCertificate_0145)

theorem goodTreeTopCertificate_0147 :
    treeCertificate goodLookup goodTreeTop_0147 := by
  simpa [goodTreeTop_0147] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7878)
      goodTreeTopCertificate_0144 goodTreeTopCertificate_0146)

theorem goodTreeTopCertificate_0148 :
    treeCertificate goodLookup goodTreeTop_0148 := by
  simpa [goodTreeTop_0148] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8201)
      goodTreeChunkCertificate_153 goodTreeChunkCertificate_154)

theorem goodTreeTopCertificate_0149 :
    treeCertificate goodLookup goodTreeTop_0149 := by
  simpa [goodTreeTop_0149] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8379)
      goodTreeChunkCertificate_156 goodTreeChunkCertificate_157)

theorem goodTreeTopCertificate_0150 :
    treeCertificate goodLookup goodTreeTop_0150 := by
  simpa [goodTreeTop_0150] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8336)
      goodTreeChunkCertificate_155 goodTreeTopCertificate_0149)

theorem goodTreeTopCertificate_0151 :
    treeCertificate goodLookup goodTreeTop_0151 := by
  simpa [goodTreeTop_0151] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8285)
      goodTreeTopCertificate_0148 goodTreeTopCertificate_0150)

theorem goodTreeTopCertificate_0152 :
    treeCertificate goodLookup goodTreeTop_0152 := by
  simpa [goodTreeTop_0152] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8122)
      goodTreeTopCertificate_0147 goodTreeTopCertificate_0151)

theorem goodTreeTopCertificate_0153 :
    treeCertificate goodLookup goodTreeTop_0153 := by
  simpa [goodTreeTop_0153] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7714)
      goodTreeTopCertificate_0143 goodTreeTopCertificate_0152)

theorem goodTreeTopCertificate_0154 :
    treeCertificate goodLookup goodTreeTop_0154 := by
  simpa [goodTreeTop_0154] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 7070)
      goodTreeTopCertificate_0134 goodTreeTopCertificate_0153)

theorem goodTreeTopCertificate_0155 :
    treeCertificate goodLookup goodTreeTop_0155 := by
  simpa [goodTreeTop_0155] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 6154)
      goodTreeTopCertificate_0115 goodTreeTopCertificate_0154)

theorem goodTreeTopCertificate_0156 :
    treeCertificate goodLookup goodTreeTop_0156 := by
  simpa [goodTreeTop_0156] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 3766)
      goodTreeTopCertificate_0077 goodTreeTopCertificate_0155)

theorem goodTreeTopCertificate_0157 :
    treeCertificate goodLookup goodTreeTop_0157 := by
  simpa [goodTreeTop_0157] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8460)
      goodTreeChunkCertificate_158 goodTreeChunkCertificate_159)

theorem goodTreeTopCertificate_0158 :
    treeCertificate goodLookup goodTreeTop_0158 := by
  simpa [goodTreeTop_0158] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8547)
      goodTreeChunkCertificate_160 goodTreeChunkCertificate_161)

theorem goodTreeTopCertificate_0159 :
    treeCertificate goodLookup goodTreeTop_0159 := by
  simpa [goodTreeTop_0159] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8502)
      goodTreeTopCertificate_0157 goodTreeTopCertificate_0158)

theorem goodTreeTopCertificate_0160 :
    treeCertificate goodLookup goodTreeTop_0160 := by
  simpa [goodTreeTop_0160] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8629)
      goodTreeChunkCertificate_162 goodTreeChunkCertificate_163)

theorem goodTreeTopCertificate_0161 :
    treeCertificate goodLookup goodTreeTop_0161 := by
  simpa [goodTreeTop_0161] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8763)
      goodTreeChunkCertificate_165 goodTreeChunkCertificate_166)

theorem goodTreeTopCertificate_0162 :
    treeCertificate goodLookup goodTreeTop_0162 := by
  simpa [goodTreeTop_0162] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8713)
      goodTreeChunkCertificate_164 goodTreeTopCertificate_0161)

theorem goodTreeTopCertificate_0163 :
    treeCertificate goodLookup goodTreeTop_0163 := by
  simpa [goodTreeTop_0163] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8675)
      goodTreeTopCertificate_0160 goodTreeTopCertificate_0162)

theorem goodTreeTopCertificate_0164 :
    treeCertificate goodLookup goodTreeTop_0164 := by
  simpa [goodTreeTop_0164] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8587)
      goodTreeTopCertificate_0159 goodTreeTopCertificate_0163)

theorem goodTreeTopCertificate_0165 :
    treeCertificate goodLookup goodTreeTop_0165 := by
  simpa [goodTreeTop_0165] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8844)
      goodTreeChunkCertificate_167 goodTreeChunkCertificate_168)

theorem goodTreeTopCertificate_0166 :
    treeCertificate goodLookup goodTreeTop_0166 := by
  simpa [goodTreeTop_0166] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8974)
      goodTreeChunkCertificate_170 goodTreeChunkCertificate_171)

theorem goodTreeTopCertificate_0167 :
    treeCertificate goodLookup goodTreeTop_0167 := by
  simpa [goodTreeTop_0167] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8931)
      goodTreeChunkCertificate_169 goodTreeTopCertificate_0166)

theorem goodTreeTopCertificate_0168 :
    treeCertificate goodLookup goodTreeTop_0168 := by
  simpa [goodTreeTop_0168] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8885)
      goodTreeTopCertificate_0165 goodTreeTopCertificate_0167)

theorem goodTreeTopCertificate_0169 :
    treeCertificate goodLookup goodTreeTop_0169 := by
  simpa [goodTreeTop_0169] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9059)
      goodTreeChunkCertificate_172 goodTreeChunkCertificate_173)

theorem goodTreeTopCertificate_0170 :
    treeCertificate goodLookup goodTreeTop_0170 := by
  simpa [goodTreeTop_0170] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9185)
      goodTreeChunkCertificate_175 goodTreeChunkCertificate_176)

theorem goodTreeTopCertificate_0171 :
    treeCertificate goodLookup goodTreeTop_0171 := by
  simpa [goodTreeTop_0171] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9147)
      goodTreeChunkCertificate_174 goodTreeTopCertificate_0170)

theorem goodTreeTopCertificate_0172 :
    treeCertificate goodLookup goodTreeTop_0172 := by
  simpa [goodTreeTop_0172] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9101)
      goodTreeTopCertificate_0169 goodTreeTopCertificate_0171)

theorem goodTreeTopCertificate_0173 :
    treeCertificate goodLookup goodTreeTop_0173 := by
  simpa [goodTreeTop_0173] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9019)
      goodTreeTopCertificate_0168 goodTreeTopCertificate_0172)

theorem goodTreeTopCertificate_0174 :
    treeCertificate goodLookup goodTreeTop_0174 := by
  simpa [goodTreeTop_0174] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8803)
      goodTreeTopCertificate_0164 goodTreeTopCertificate_0173)

theorem goodTreeTopCertificate_0175 :
    treeCertificate goodLookup goodTreeTop_0175 := by
  simpa [goodTreeTop_0175] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9300)
      goodTreeChunkCertificate_177 goodTreeChunkCertificate_178)

theorem goodTreeTopCertificate_0176 :
    treeCertificate goodLookup goodTreeTop_0176 := by
  simpa [goodTreeTop_0176] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9446)
      goodTreeChunkCertificate_180 goodTreeChunkCertificate_181)

theorem goodTreeTopCertificate_0177 :
    treeCertificate goodLookup goodTreeTop_0177 := by
  simpa [goodTreeTop_0177] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9396)
      goodTreeChunkCertificate_179 goodTreeTopCertificate_0176)

theorem goodTreeTopCertificate_0178 :
    treeCertificate goodLookup goodTreeTop_0178 := by
  simpa [goodTreeTop_0178] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9345)
      goodTreeTopCertificate_0175 goodTreeTopCertificate_0177)

theorem goodTreeTopCertificate_0179 :
    treeCertificate goodLookup goodTreeTop_0179 := by
  simpa [goodTreeTop_0179] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9529)
      goodTreeChunkCertificate_182 goodTreeChunkCertificate_183)

theorem goodTreeTopCertificate_0180 :
    treeCertificate goodLookup goodTreeTop_0180 := by
  simpa [goodTreeTop_0180] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9651)
      goodTreeChunkCertificate_185 goodTreeChunkCertificate_186)

theorem goodTreeTopCertificate_0181 :
    treeCertificate goodLookup goodTreeTop_0181 := by
  simpa [goodTreeTop_0181] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9614)
      goodTreeChunkCertificate_184 goodTreeTopCertificate_0180)

theorem goodTreeTopCertificate_0182 :
    treeCertificate goodLookup goodTreeTop_0182 := by
  simpa [goodTreeTop_0182] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9566)
      goodTreeTopCertificate_0179 goodTreeTopCertificate_0181)

theorem goodTreeTopCertificate_0183 :
    treeCertificate goodLookup goodTreeTop_0183 := by
  simpa [goodTreeTop_0183] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9492)
      goodTreeTopCertificate_0178 goodTreeTopCertificate_0182)

theorem goodTreeTopCertificate_0184 :
    treeCertificate goodLookup goodTreeTop_0184 := by
  simpa [goodTreeTop_0184] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9743)
      goodTreeChunkCertificate_187 goodTreeChunkCertificate_188)

theorem goodTreeTopCertificate_0185 :
    treeCertificate goodLookup goodTreeTop_0185 := by
  simpa [goodTreeTop_0185] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9864)
      goodTreeChunkCertificate_190 goodTreeChunkCertificate_191)

theorem goodTreeTopCertificate_0186 :
    treeCertificate goodLookup goodTreeTop_0186 := by
  simpa [goodTreeTop_0186] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9826)
      goodTreeChunkCertificate_189 goodTreeTopCertificate_0185)

theorem goodTreeTopCertificate_0187 :
    treeCertificate goodLookup goodTreeTop_0187 := by
  simpa [goodTreeTop_0187] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9780)
      goodTreeTopCertificate_0184 goodTreeTopCertificate_0186)

theorem goodTreeTopCertificate_0188 :
    treeCertificate goodLookup goodTreeTop_0188 := by
  simpa [goodTreeTop_0188] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9995)
      goodTreeChunkCertificate_192 goodTreeChunkCertificate_193)

theorem goodTreeTopCertificate_0189 :
    treeCertificate goodLookup goodTreeTop_0189 := by
  simpa [goodTreeTop_0189] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10196)
      goodTreeChunkCertificate_195 goodTreeChunkCertificate_196)

theorem goodTreeTopCertificate_0190 :
    treeCertificate goodLookup goodTreeTop_0190 := by
  simpa [goodTreeTop_0190] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10138)
      goodTreeChunkCertificate_194 goodTreeTopCertificate_0189)

theorem goodTreeTopCertificate_0191 :
    treeCertificate goodLookup goodTreeTop_0191 := by
  simpa [goodTreeTop_0191] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10067)
      goodTreeTopCertificate_0188 goodTreeTopCertificate_0190)

theorem goodTreeTopCertificate_0192 :
    treeCertificate goodLookup goodTreeTop_0192 := by
  simpa [goodTreeTop_0192] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9905)
      goodTreeTopCertificate_0187 goodTreeTopCertificate_0191)

theorem goodTreeTopCertificate_0193 :
    treeCertificate goodLookup goodTreeTop_0193 := by
  simpa [goodTreeTop_0193] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9704)
      goodTreeTopCertificate_0183 goodTreeTopCertificate_0192)

theorem goodTreeTopCertificate_0194 :
    treeCertificate goodLookup goodTreeTop_0194 := by
  simpa [goodTreeTop_0194] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 9249)
      goodTreeTopCertificate_0174 goodTreeTopCertificate_0193)

theorem goodTreeTopCertificate_0195 :
    treeCertificate goodLookup goodTreeTop_0195 := by
  simpa [goodTreeTop_0195] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10269)
      goodTreeChunkCertificate_197 goodTreeChunkCertificate_198)

theorem goodTreeTopCertificate_0196 :
    treeCertificate goodLookup goodTreeTop_0196 := by
  simpa [goodTreeTop_0196] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10415)
      goodTreeChunkCertificate_200 goodTreeChunkCertificate_201)

theorem goodTreeTopCertificate_0197 :
    treeCertificate goodLookup goodTreeTop_0197 := by
  simpa [goodTreeTop_0197] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10362)
      goodTreeChunkCertificate_199 goodTreeTopCertificate_0196)

theorem goodTreeTopCertificate_0198 :
    treeCertificate goodLookup goodTreeTop_0198 := by
  simpa [goodTreeTop_0198] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10322)
      goodTreeTopCertificate_0195 goodTreeTopCertificate_0197)

theorem goodTreeTopCertificate_0199 :
    treeCertificate goodLookup goodTreeTop_0199 := by
  simpa [goodTreeTop_0199] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10493)
      goodTreeChunkCertificate_202 goodTreeChunkCertificate_203)

theorem goodTreeTopCertificate_0200 :
    treeCertificate goodLookup goodTreeTop_0200 := by
  simpa [goodTreeTop_0200] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10630)
      goodTreeChunkCertificate_205 goodTreeChunkCertificate_206)

theorem goodTreeTopCertificate_0201 :
    treeCertificate goodLookup goodTreeTop_0201 := by
  simpa [goodTreeTop_0201] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10586)
      goodTreeChunkCertificate_204 goodTreeTopCertificate_0200)

theorem goodTreeTopCertificate_0202 :
    treeCertificate goodLookup goodTreeTop_0202 := by
  simpa [goodTreeTop_0202] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10538)
      goodTreeTopCertificate_0199 goodTreeTopCertificate_0201)

theorem goodTreeTopCertificate_0203 :
    treeCertificate goodLookup goodTreeTop_0203 := by
  simpa [goodTreeTop_0203] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10460)
      goodTreeTopCertificate_0198 goodTreeTopCertificate_0202)

theorem goodTreeTopCertificate_0204 :
    treeCertificate goodLookup goodTreeTop_0204 := by
  simpa [goodTreeTop_0204] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10716)
      goodTreeChunkCertificate_207 goodTreeChunkCertificate_208)

theorem goodTreeTopCertificate_0205 :
    treeCertificate goodLookup goodTreeTop_0205 := by
  simpa [goodTreeTop_0205] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10844)
      goodTreeChunkCertificate_210 goodTreeChunkCertificate_211)

theorem goodTreeTopCertificate_0206 :
    treeCertificate goodLookup goodTreeTop_0206 := by
  simpa [goodTreeTop_0206] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10804)
      goodTreeChunkCertificate_209 goodTreeTopCertificate_0205)

theorem goodTreeTopCertificate_0207 :
    treeCertificate goodLookup goodTreeTop_0207 := by
  simpa [goodTreeTop_0207] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10755)
      goodTreeTopCertificate_0204 goodTreeTopCertificate_0206)

theorem goodTreeTopCertificate_0208 :
    treeCertificate goodLookup goodTreeTop_0208 := by
  simpa [goodTreeTop_0208] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10940)
      goodTreeChunkCertificate_212 goodTreeChunkCertificate_213)

theorem goodTreeTopCertificate_0209 :
    treeCertificate goodLookup goodTreeTop_0209 := by
  simpa [goodTreeTop_0209] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11066)
      goodTreeChunkCertificate_215 goodTreeChunkCertificate_216)

theorem goodTreeTopCertificate_0210 :
    treeCertificate goodLookup goodTreeTop_0210 := by
  simpa [goodTreeTop_0210] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11024)
      goodTreeChunkCertificate_214 goodTreeTopCertificate_0209)

theorem goodTreeTopCertificate_0211 :
    treeCertificate goodLookup goodTreeTop_0211 := by
  simpa [goodTreeTop_0211] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10973)
      goodTreeTopCertificate_0208 goodTreeTopCertificate_0210)

theorem goodTreeTopCertificate_0212 :
    treeCertificate goodLookup goodTreeTop_0212 := by
  simpa [goodTreeTop_0212] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10899)
      goodTreeTopCertificate_0207 goodTreeTopCertificate_0211)

theorem goodTreeTopCertificate_0213 :
    treeCertificate goodLookup goodTreeTop_0213 := by
  simpa [goodTreeTop_0213] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10682)
      goodTreeTopCertificate_0203 goodTreeTopCertificate_0212)

theorem goodTreeTopCertificate_0214 :
    treeCertificate goodLookup goodTreeTop_0214 := by
  simpa [goodTreeTop_0214] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11169)
      goodTreeChunkCertificate_217 goodTreeChunkCertificate_218)

theorem goodTreeTopCertificate_0215 :
    treeCertificate goodLookup goodTreeTop_0215 := by
  simpa [goodTreeTop_0215] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11297)
      goodTreeChunkCertificate_220 goodTreeChunkCertificate_221)

theorem goodTreeTopCertificate_0216 :
    treeCertificate goodLookup goodTreeTop_0216 := by
  simpa [goodTreeTop_0216] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11247)
      goodTreeChunkCertificate_219 goodTreeTopCertificate_0215)

theorem goodTreeTopCertificate_0217 :
    treeCertificate goodLookup goodTreeTop_0217 := by
  simpa [goodTreeTop_0217] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11202)
      goodTreeTopCertificate_0214 goodTreeTopCertificate_0216)

theorem goodTreeTopCertificate_0218 :
    treeCertificate goodLookup goodTreeTop_0218 := by
  simpa [goodTreeTop_0218] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11399)
      goodTreeChunkCertificate_222 goodTreeChunkCertificate_223)

theorem goodTreeTopCertificate_0219 :
    treeCertificate goodLookup goodTreeTop_0219 := by
  simpa [goodTreeTop_0219] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11542)
      goodTreeChunkCertificate_225 goodTreeChunkCertificate_226)

theorem goodTreeTopCertificate_0220 :
    treeCertificate goodLookup goodTreeTop_0220 := by
  simpa [goodTreeTop_0220] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11499)
      goodTreeChunkCertificate_224 goodTreeTopCertificate_0219)

theorem goodTreeTopCertificate_0221 :
    treeCertificate goodLookup goodTreeTop_0221 := by
  simpa [goodTreeTop_0221] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11440)
      goodTreeTopCertificate_0218 goodTreeTopCertificate_0220)

theorem goodTreeTopCertificate_0222 :
    treeCertificate goodLookup goodTreeTop_0222 := by
  simpa [goodTreeTop_0222] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11346)
      goodTreeTopCertificate_0217 goodTreeTopCertificate_0221)

theorem goodTreeTopCertificate_0223 :
    treeCertificate goodLookup goodTreeTop_0223 := by
  simpa [goodTreeTop_0223] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11650)
      goodTreeChunkCertificate_227 goodTreeChunkCertificate_228)

theorem goodTreeTopCertificate_0224 :
    treeCertificate goodLookup goodTreeTop_0224 := by
  simpa [goodTreeTop_0224] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11799)
      goodTreeChunkCertificate_230 goodTreeChunkCertificate_231)

theorem goodTreeTopCertificate_0225 :
    treeCertificate goodLookup goodTreeTop_0225 := by
  simpa [goodTreeTop_0225] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11755)
      goodTreeChunkCertificate_229 goodTreeTopCertificate_0224)

theorem goodTreeTopCertificate_0226 :
    treeCertificate goodLookup goodTreeTop_0226 := by
  simpa [goodTreeTop_0226] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11694)
      goodTreeTopCertificate_0223 goodTreeTopCertificate_0225)

theorem goodTreeTopCertificate_0227 :
    treeCertificate goodLookup goodTreeTop_0227 := by
  simpa [goodTreeTop_0227] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11919)
      goodTreeChunkCertificate_232 goodTreeChunkCertificate_233)

theorem goodTreeTopCertificate_0228 :
    treeCertificate goodLookup goodTreeTop_0228 := by
  simpa [goodTreeTop_0228] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12109)
      goodTreeChunkCertificate_235 goodTreeChunkCertificate_236)

theorem goodTreeTopCertificate_0229 :
    treeCertificate goodLookup goodTreeTop_0229 := by
  simpa [goodTreeTop_0229] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12044)
      goodTreeChunkCertificate_234 goodTreeTopCertificate_0228)

theorem goodTreeTopCertificate_0230 :
    treeCertificate goodLookup goodTreeTop_0230 := by
  simpa [goodTreeTop_0230] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11985)
      goodTreeTopCertificate_0227 goodTreeTopCertificate_0229)

theorem goodTreeTopCertificate_0231 :
    treeCertificate goodLookup goodTreeTop_0231 := by
  simpa [goodTreeTop_0231] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11870)
      goodTreeTopCertificate_0226 goodTreeTopCertificate_0230)

theorem goodTreeTopCertificate_0232 :
    treeCertificate goodLookup goodTreeTop_0232 := by
  simpa [goodTreeTop_0232] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11606)
      goodTreeTopCertificate_0222 goodTreeTopCertificate_0231)

theorem goodTreeTopCertificate_0233 :
    treeCertificate goodLookup goodTreeTop_0233 := by
  simpa [goodTreeTop_0233] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 11121)
      goodTreeTopCertificate_0213 goodTreeTopCertificate_0232)

theorem goodTreeTopCertificate_0234 :
    treeCertificate goodLookup goodTreeTop_0234 := by
  simpa [goodTreeTop_0234] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 10236)
      goodTreeTopCertificate_0194 goodTreeTopCertificate_0233)

theorem goodTreeTopCertificate_0235 :
    treeCertificate goodLookup goodTreeTop_0235 := by
  simpa [goodTreeTop_0235] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12227)
      goodTreeChunkCertificate_237 goodTreeChunkCertificate_238)

theorem goodTreeTopCertificate_0236 :
    treeCertificate goodLookup goodTreeTop_0236 := by
  simpa [goodTreeTop_0236] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12348)
      goodTreeChunkCertificate_239 goodTreeChunkCertificate_240)

theorem goodTreeTopCertificate_0237 :
    treeCertificate goodLookup goodTreeTop_0237 := by
  simpa [goodTreeTop_0237] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12288)
      goodTreeTopCertificate_0235 goodTreeTopCertificate_0236)

theorem goodTreeTopCertificate_0238 :
    treeCertificate goodLookup goodTreeTop_0238 := by
  simpa [goodTreeTop_0238] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12465)
      goodTreeChunkCertificate_241 goodTreeChunkCertificate_242)

theorem goodTreeTopCertificate_0239 :
    treeCertificate goodLookup goodTreeTop_0239 := by
  simpa [goodTreeTop_0239] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12600)
      goodTreeChunkCertificate_244 goodTreeChunkCertificate_245)

theorem goodTreeTopCertificate_0240 :
    treeCertificate goodLookup goodTreeTop_0240 := by
  simpa [goodTreeTop_0240] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12566)
      goodTreeChunkCertificate_243 goodTreeTopCertificate_0239)

theorem goodTreeTopCertificate_0241 :
    treeCertificate goodLookup goodTreeTop_0241 := by
  simpa [goodTreeTop_0241] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12522)
      goodTreeTopCertificate_0238 goodTreeTopCertificate_0240)

theorem goodTreeTopCertificate_0242 :
    treeCertificate goodLookup goodTreeTop_0242 := by
  simpa [goodTreeTop_0242] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12398)
      goodTreeTopCertificate_0237 goodTreeTopCertificate_0241)

theorem goodTreeTopCertificate_0243 :
    treeCertificate goodLookup goodTreeTop_0243 := by
  simpa [goodTreeTop_0243] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12677)
      goodTreeChunkCertificate_246 goodTreeChunkCertificate_247)

theorem goodTreeTopCertificate_0244 :
    treeCertificate goodLookup goodTreeTop_0244 := by
  simpa [goodTreeTop_0244] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12815)
      goodTreeChunkCertificate_249 goodTreeChunkCertificate_250)

theorem goodTreeTopCertificate_0245 :
    treeCertificate goodLookup goodTreeTop_0245 := by
  simpa [goodTreeTop_0245] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12771)
      goodTreeChunkCertificate_248 goodTreeTopCertificate_0244)

theorem goodTreeTopCertificate_0246 :
    treeCertificate goodLookup goodTreeTop_0246 := by
  simpa [goodTreeTop_0246] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12715)
      goodTreeTopCertificate_0243 goodTreeTopCertificate_0245)

theorem goodTreeTopCertificate_0247 :
    treeCertificate goodLookup goodTreeTop_0247 := by
  simpa [goodTreeTop_0247] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12913)
      goodTreeChunkCertificate_251 goodTreeChunkCertificate_252)

theorem goodTreeTopCertificate_0248 :
    treeCertificate goodLookup goodTreeTop_0248 := by
  simpa [goodTreeTop_0248] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13041)
      goodTreeChunkCertificate_254 goodTreeChunkCertificate_255)

theorem goodTreeTopCertificate_0249 :
    treeCertificate goodLookup goodTreeTop_0249 := by
  simpa [goodTreeTop_0249] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13005)
      goodTreeChunkCertificate_253 goodTreeTopCertificate_0248)

theorem goodTreeTopCertificate_0250 :
    treeCertificate goodLookup goodTreeTop_0250 := by
  simpa [goodTreeTop_0250] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12961)
      goodTreeTopCertificate_0247 goodTreeTopCertificate_0249)

theorem goodTreeTopCertificate_0251 :
    treeCertificate goodLookup goodTreeTop_0251 := by
  simpa [goodTreeTop_0251] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12873)
      goodTreeTopCertificate_0246 goodTreeTopCertificate_0250)

theorem goodTreeTopCertificate_0252 :
    treeCertificate goodLookup goodTreeTop_0252 := by
  simpa [goodTreeTop_0252] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12641)
      goodTreeTopCertificate_0242 goodTreeTopCertificate_0251)

theorem goodTreeTopCertificate_0253 :
    treeCertificate goodLookup goodTreeTop_0253 := by
  simpa [goodTreeTop_0253] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13114)
      goodTreeChunkCertificate_256 goodTreeChunkCertificate_257)

theorem goodTreeTopCertificate_0254 :
    treeCertificate goodLookup goodTreeTop_0254 := by
  simpa [goodTreeTop_0254] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13232)
      goodTreeChunkCertificate_259 goodTreeChunkCertificate_260)

theorem goodTreeTopCertificate_0255 :
    treeCertificate goodLookup goodTreeTop_0255 := by
  simpa [goodTreeTop_0255] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13188)
      goodTreeChunkCertificate_258 goodTreeTopCertificate_0254)

theorem goodTreeTopCertificate_0256 :
    treeCertificate goodLookup goodTreeTop_0256 := by
  simpa [goodTreeTop_0256] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13155)
      goodTreeTopCertificate_0253 goodTreeTopCertificate_0255)

theorem goodTreeTopCertificate_0257 :
    treeCertificate goodLookup goodTreeTop_0257 := by
  simpa [goodTreeTop_0257] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13303)
      goodTreeChunkCertificate_261 goodTreeChunkCertificate_262)

theorem goodTreeTopCertificate_0258 :
    treeCertificate goodLookup goodTreeTop_0258 := by
  simpa [goodTreeTop_0258] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13418)
      goodTreeChunkCertificate_264 goodTreeChunkCertificate_265)

theorem goodTreeTopCertificate_0259 :
    treeCertificate goodLookup goodTreeTop_0259 := by
  simpa [goodTreeTop_0259] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13381)
      goodTreeChunkCertificate_263 goodTreeTopCertificate_0258)

theorem goodTreeTopCertificate_0260 :
    treeCertificate goodLookup goodTreeTop_0260 := by
  simpa [goodTreeTop_0260] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13344)
      goodTreeTopCertificate_0257 goodTreeTopCertificate_0259)

theorem goodTreeTopCertificate_0261 :
    treeCertificate goodLookup goodTreeTop_0261 := by
  simpa [goodTreeTop_0261] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13271)
      goodTreeTopCertificate_0256 goodTreeTopCertificate_0260)

theorem goodTreeTopCertificate_0262 :
    treeCertificate goodLookup goodTreeTop_0262 := by
  simpa [goodTreeTop_0262] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13508)
      goodTreeChunkCertificate_266 goodTreeChunkCertificate_267)

theorem goodTreeTopCertificate_0263 :
    treeCertificate goodLookup goodTreeTop_0263 := by
  simpa [goodTreeTop_0263] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13626)
      goodTreeChunkCertificate_269 goodTreeChunkCertificate_270)

theorem goodTreeTopCertificate_0264 :
    treeCertificate goodLookup goodTreeTop_0264 := by
  simpa [goodTreeTop_0264] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13583)
      goodTreeChunkCertificate_268 goodTreeTopCertificate_0263)

theorem goodTreeTopCertificate_0265 :
    treeCertificate goodLookup goodTreeTop_0265 := by
  simpa [goodTreeTop_0265] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13540)
      goodTreeTopCertificate_0262 goodTreeTopCertificate_0264)

theorem goodTreeTopCertificate_0266 :
    treeCertificate goodLookup goodTreeTop_0266 := by
  simpa [goodTreeTop_0266] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13710)
      goodTreeChunkCertificate_271 goodTreeChunkCertificate_272)

theorem goodTreeTopCertificate_0267 :
    treeCertificate goodLookup goodTreeTop_0267 := by
  simpa [goodTreeTop_0267] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13831)
      goodTreeChunkCertificate_274 goodTreeChunkCertificate_275)

theorem goodTreeTopCertificate_0268 :
    treeCertificate goodLookup goodTreeTop_0268 := by
  simpa [goodTreeTop_0268] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13788)
      goodTreeChunkCertificate_273 goodTreeTopCertificate_0267)

theorem goodTreeTopCertificate_0269 :
    treeCertificate goodLookup goodTreeTop_0269 := by
  simpa [goodTreeTop_0269] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13750)
      goodTreeTopCertificate_0266 goodTreeTopCertificate_0268)

theorem goodTreeTopCertificate_0270 :
    treeCertificate goodLookup goodTreeTop_0270 := by
  simpa [goodTreeTop_0270] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13659)
      goodTreeTopCertificate_0265 goodTreeTopCertificate_0269)

theorem goodTreeTopCertificate_0271 :
    treeCertificate goodLookup goodTreeTop_0271 := by
  simpa [goodTreeTop_0271] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13464)
      goodTreeTopCertificate_0261 goodTreeTopCertificate_0270)

theorem goodTreeTopCertificate_0272 :
    treeCertificate goodLookup goodTreeTop_0272 := by
  simpa [goodTreeTop_0272] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13075)
      goodTreeTopCertificate_0252 goodTreeTopCertificate_0271)

theorem goodTreeTopCertificate_0273 :
    treeCertificate goodLookup goodTreeTop_0273 := by
  simpa [goodTreeTop_0273] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13908)
      goodTreeChunkCertificate_276 goodTreeChunkCertificate_277)

theorem goodTreeTopCertificate_0274 :
    treeCertificate goodLookup goodTreeTop_0274 := by
  simpa [goodTreeTop_0274] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14020)
      goodTreeChunkCertificate_279 goodTreeChunkCertificate_280)

theorem goodTreeTopCertificate_0275 :
    treeCertificate goodLookup goodTreeTop_0275 := by
  simpa [goodTreeTop_0275] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13986)
      goodTreeChunkCertificate_278 goodTreeTopCertificate_0274)

theorem goodTreeTopCertificate_0276 :
    treeCertificate goodLookup goodTreeTop_0276 := by
  simpa [goodTreeTop_0276] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13954)
      goodTreeTopCertificate_0273 goodTreeTopCertificate_0275)

theorem goodTreeTopCertificate_0277 :
    treeCertificate goodLookup goodTreeTop_0277 := by
  simpa [goodTreeTop_0277] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14091)
      goodTreeChunkCertificate_281 goodTreeChunkCertificate_282)

theorem goodTreeTopCertificate_0278 :
    treeCertificate goodLookup goodTreeTop_0278 := by
  simpa [goodTreeTop_0278] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14199)
      goodTreeChunkCertificate_284 goodTreeChunkCertificate_285)

theorem goodTreeTopCertificate_0279 :
    treeCertificate goodLookup goodTreeTop_0279 := by
  simpa [goodTreeTop_0279] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14158)
      goodTreeChunkCertificate_283 goodTreeTopCertificate_0278)

theorem goodTreeTopCertificate_0280 :
    treeCertificate goodLookup goodTreeTop_0280 := by
  simpa [goodTreeTop_0280] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14123)
      goodTreeTopCertificate_0277 goodTreeTopCertificate_0279)

theorem goodTreeTopCertificate_0281 :
    treeCertificate goodLookup goodTreeTop_0281 := by
  simpa [goodTreeTop_0281] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14057)
      goodTreeTopCertificate_0276 goodTreeTopCertificate_0280)

theorem goodTreeTopCertificate_0282 :
    treeCertificate goodLookup goodTreeTop_0282 := by
  simpa [goodTreeTop_0282] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14270)
      goodTreeChunkCertificate_286 goodTreeChunkCertificate_287)

theorem goodTreeTopCertificate_0283 :
    treeCertificate goodLookup goodTreeTop_0283 := by
  simpa [goodTreeTop_0283] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14375)
      goodTreeChunkCertificate_289 goodTreeChunkCertificate_290)

theorem goodTreeTopCertificate_0284 :
    treeCertificate goodLookup goodTreeTop_0284 := by
  simpa [goodTreeTop_0284] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14339)
      goodTreeChunkCertificate_288 goodTreeTopCertificate_0283)

theorem goodTreeTopCertificate_0285 :
    treeCertificate goodLookup goodTreeTop_0285 := by
  simpa [goodTreeTop_0285] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14307)
      goodTreeTopCertificate_0282 goodTreeTopCertificate_0284)

theorem goodTreeTopCertificate_0286 :
    treeCertificate goodLookup goodTreeTop_0286 := by
  simpa [goodTreeTop_0286] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14455)
      goodTreeChunkCertificate_291 goodTreeChunkCertificate_292)

theorem goodTreeTopCertificate_0287 :
    treeCertificate goodLookup goodTreeTop_0287 := by
  simpa [goodTreeTop_0287] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14576)
      goodTreeChunkCertificate_294 goodTreeChunkCertificate_295)

theorem goodTreeTopCertificate_0288 :
    treeCertificate goodLookup goodTreeTop_0288 := by
  simpa [goodTreeTop_0288] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14544)
      goodTreeChunkCertificate_293 goodTreeTopCertificate_0287)

theorem goodTreeTopCertificate_0289 :
    treeCertificate goodLookup goodTreeTop_0289 := by
  simpa [goodTreeTop_0289] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14501)
      goodTreeTopCertificate_0286 goodTreeTopCertificate_0288)

theorem goodTreeTopCertificate_0290 :
    treeCertificate goodLookup goodTreeTop_0290 := by
  simpa [goodTreeTop_0290] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14422)
      goodTreeTopCertificate_0285 goodTreeTopCertificate_0289)

theorem goodTreeTopCertificate_0291 :
    treeCertificate goodLookup goodTreeTop_0291 := by
  simpa [goodTreeTop_0291] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14234)
      goodTreeTopCertificate_0281 goodTreeTopCertificate_0290)

theorem goodTreeTopCertificate_0292 :
    treeCertificate goodLookup goodTreeTop_0292 := by
  simpa [goodTreeTop_0292] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14652)
      goodTreeChunkCertificate_296 goodTreeChunkCertificate_297)

theorem goodTreeTopCertificate_0293 :
    treeCertificate goodLookup goodTreeTop_0293 := by
  simpa [goodTreeTop_0293] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14748)
      goodTreeChunkCertificate_299 goodTreeChunkCertificate_300)

theorem goodTreeTopCertificate_0294 :
    treeCertificate goodLookup goodTreeTop_0294 := by
  simpa [goodTreeTop_0294] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14716)
      goodTreeChunkCertificate_298 goodTreeTopCertificate_0293)

theorem goodTreeTopCertificate_0295 :
    treeCertificate goodLookup goodTreeTop_0295 := by
  simpa [goodTreeTop_0295] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14684)
      goodTreeTopCertificate_0292 goodTreeTopCertificate_0294)

theorem goodTreeTopCertificate_0296 :
    treeCertificate goodLookup goodTreeTop_0296 := by
  simpa [goodTreeTop_0296] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14812)
      goodTreeChunkCertificate_301 goodTreeChunkCertificate_302)

theorem goodTreeTopCertificate_0297 :
    treeCertificate goodLookup goodTreeTop_0297 := by
  simpa [goodTreeTop_0297] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14908)
      goodTreeChunkCertificate_304 goodTreeChunkCertificate_305)

theorem goodTreeTopCertificate_0298 :
    treeCertificate goodLookup goodTreeTop_0298 := by
  simpa [goodTreeTop_0298] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14876)
      goodTreeChunkCertificate_303 goodTreeTopCertificate_0297)

theorem goodTreeTopCertificate_0299 :
    treeCertificate goodLookup goodTreeTop_0299 := by
  simpa [goodTreeTop_0299] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14844)
      goodTreeTopCertificate_0296 goodTreeTopCertificate_0298)

theorem goodTreeTopCertificate_0300 :
    treeCertificate goodLookup goodTreeTop_0300 := by
  simpa [goodTreeTop_0300] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14780)
      goodTreeTopCertificate_0295 goodTreeTopCertificate_0299)

theorem goodTreeTopCertificate_0301 :
    treeCertificate goodLookup goodTreeTop_0301 := by
  simpa [goodTreeTop_0301] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14972)
      goodTreeChunkCertificate_306 goodTreeChunkCertificate_307)

theorem goodTreeTopCertificate_0302 :
    treeCertificate goodLookup goodTreeTop_0302 := by
  simpa [goodTreeTop_0302] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15068)
      goodTreeChunkCertificate_309 goodTreeChunkCertificate_310)

theorem goodTreeTopCertificate_0303 :
    treeCertificate goodLookup goodTreeTop_0303 := by
  simpa [goodTreeTop_0303] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15036)
      goodTreeChunkCertificate_308 goodTreeTopCertificate_0302)

theorem goodTreeTopCertificate_0304 :
    treeCertificate goodLookup goodTreeTop_0304 := by
  simpa [goodTreeTop_0304] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15004)
      goodTreeTopCertificate_0301 goodTreeTopCertificate_0303)

theorem goodTreeTopCertificate_0305 :
    treeCertificate goodLookup goodTreeTop_0305 := by
  simpa [goodTreeTop_0305] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15132)
      goodTreeChunkCertificate_311 goodTreeChunkCertificate_312)

theorem goodTreeTopCertificate_0306 :
    treeCertificate goodLookup goodTreeTop_0306 := by
  simpa [goodTreeTop_0306] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15228)
      goodTreeChunkCertificate_314 goodTreeChunkCertificate_315)

theorem goodTreeTopCertificate_0307 :
    treeCertificate goodLookup goodTreeTop_0307 := by
  simpa [goodTreeTop_0307] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15196)
      goodTreeChunkCertificate_313 goodTreeTopCertificate_0306)

theorem goodTreeTopCertificate_0308 :
    treeCertificate goodLookup goodTreeTop_0308 := by
  simpa [goodTreeTop_0308] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15164)
      goodTreeTopCertificate_0305 goodTreeTopCertificate_0307)

theorem goodTreeTopCertificate_0309 :
    treeCertificate goodLookup goodTreeTop_0309 := by
  simpa [goodTreeTop_0309] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15100)
      goodTreeTopCertificate_0304 goodTreeTopCertificate_0308)

theorem goodTreeTopCertificate_0310 :
    treeCertificate goodLookup goodTreeTop_0310 := by
  simpa [goodTreeTop_0310] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14940)
      goodTreeTopCertificate_0300 goodTreeTopCertificate_0309)

theorem goodTreeTopCertificate_0311 :
    treeCertificate goodLookup goodTreeTop_0311 := by
  simpa [goodTreeTop_0311] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 14619)
      goodTreeTopCertificate_0291 goodTreeTopCertificate_0310)

theorem goodTreeTopCertificate_0312 :
    treeCertificate goodLookup goodTreeTop_0312 := by
  simpa [goodTreeTop_0312] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 13872)
      goodTreeTopCertificate_0272 goodTreeTopCertificate_0311)

theorem goodTreeTopCertificate_0313 :
    treeCertificate goodLookup goodTreeTop_0313 := by
  simpa [goodTreeTop_0313] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 12157)
      goodTreeTopCertificate_0234 goodTreeTopCertificate_0312)

theorem goodTreeTopCertificate_0314 :
    treeCertificate goodLookup goodTreeTop_0314 := by
  simpa [goodTreeTop_0314] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 8416)
      goodTreeTopCertificate_0156 goodTreeTopCertificate_0313)

theorem goodTreeTopCertificate_0315 :
    treeCertificate goodLookup goodTreeTop_0315 := by
  simpa [goodTreeTop_0315] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15292)
      goodTreeChunkCertificate_316 goodTreeChunkCertificate_317)

theorem goodTreeTopCertificate_0316 :
    treeCertificate goodLookup goodTreeTop_0316 := by
  simpa [goodTreeTop_0316] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15356)
      goodTreeChunkCertificate_318 goodTreeChunkCertificate_319)

theorem goodTreeTopCertificate_0317 :
    treeCertificate goodLookup goodTreeTop_0317 := by
  simpa [goodTreeTop_0317] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15324)
      goodTreeTopCertificate_0315 goodTreeTopCertificate_0316)

theorem goodTreeTopCertificate_0318 :
    treeCertificate goodLookup goodTreeTop_0318 := by
  simpa [goodTreeTop_0318] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15420)
      goodTreeChunkCertificate_320 goodTreeChunkCertificate_321)

theorem goodTreeTopCertificate_0319 :
    treeCertificate goodLookup goodTreeTop_0319 := by
  simpa [goodTreeTop_0319] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15516)
      goodTreeChunkCertificate_323 goodTreeChunkCertificate_324)

theorem goodTreeTopCertificate_0320 :
    treeCertificate goodLookup goodTreeTop_0320 := by
  simpa [goodTreeTop_0320] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15484)
      goodTreeChunkCertificate_322 goodTreeTopCertificate_0319)

theorem goodTreeTopCertificate_0321 :
    treeCertificate goodLookup goodTreeTop_0321 := by
  simpa [goodTreeTop_0321] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15452)
      goodTreeTopCertificate_0318 goodTreeTopCertificate_0320)

theorem goodTreeTopCertificate_0322 :
    treeCertificate goodLookup goodTreeTop_0322 := by
  simpa [goodTreeTop_0322] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15388)
      goodTreeTopCertificate_0317 goodTreeTopCertificate_0321)

theorem goodTreeTopCertificate_0323 :
    treeCertificate goodLookup goodTreeTop_0323 := by
  simpa [goodTreeTop_0323] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15580)
      goodTreeChunkCertificate_325 goodTreeChunkCertificate_326)

theorem goodTreeTopCertificate_0324 :
    treeCertificate goodLookup goodTreeTop_0324 := by
  simpa [goodTreeTop_0324] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15676)
      goodTreeChunkCertificate_328 goodTreeChunkCertificate_329)

theorem goodTreeTopCertificate_0325 :
    treeCertificate goodLookup goodTreeTop_0325 := by
  simpa [goodTreeTop_0325] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15644)
      goodTreeChunkCertificate_327 goodTreeTopCertificate_0324)

theorem goodTreeTopCertificate_0326 :
    treeCertificate goodLookup goodTreeTop_0326 := by
  simpa [goodTreeTop_0326] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15612)
      goodTreeTopCertificate_0323 goodTreeTopCertificate_0325)

theorem goodTreeTopCertificate_0327 :
    treeCertificate goodLookup goodTreeTop_0327 := by
  simpa [goodTreeTop_0327] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15740)
      goodTreeChunkCertificate_330 goodTreeChunkCertificate_331)

theorem goodTreeTopCertificate_0328 :
    treeCertificate goodLookup goodTreeTop_0328 := by
  simpa [goodTreeTop_0328] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15836)
      goodTreeChunkCertificate_333 goodTreeChunkCertificate_334)

theorem goodTreeTopCertificate_0329 :
    treeCertificate goodLookup goodTreeTop_0329 := by
  simpa [goodTreeTop_0329] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15804)
      goodTreeChunkCertificate_332 goodTreeTopCertificate_0328)

theorem goodTreeTopCertificate_0330 :
    treeCertificate goodLookup goodTreeTop_0330 := by
  simpa [goodTreeTop_0330] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15772)
      goodTreeTopCertificate_0327 goodTreeTopCertificate_0329)

theorem goodTreeTopCertificate_0331 :
    treeCertificate goodLookup goodTreeTop_0331 := by
  simpa [goodTreeTop_0331] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15708)
      goodTreeTopCertificate_0326 goodTreeTopCertificate_0330)

theorem goodTreeTopCertificate_0332 :
    treeCertificate goodLookup goodTreeTop_0332 := by
  simpa [goodTreeTop_0332] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15548)
      goodTreeTopCertificate_0322 goodTreeTopCertificate_0331)

theorem goodTreeTopCertificate_0333 :
    treeCertificate goodLookup goodTreeTop_0333 := by
  simpa [goodTreeTop_0333] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15900)
      goodTreeChunkCertificate_335 goodTreeChunkCertificate_336)

theorem goodTreeTopCertificate_0334 :
    treeCertificate goodLookup goodTreeTop_0334 := by
  simpa [goodTreeTop_0334] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15996)
      goodTreeChunkCertificate_338 goodTreeChunkCertificate_339)

theorem goodTreeTopCertificate_0335 :
    treeCertificate goodLookup goodTreeTop_0335 := by
  simpa [goodTreeTop_0335] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15964)
      goodTreeChunkCertificate_337 goodTreeTopCertificate_0334)

theorem goodTreeTopCertificate_0336 :
    treeCertificate goodLookup goodTreeTop_0336 := by
  simpa [goodTreeTop_0336] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15932)
      goodTreeTopCertificate_0333 goodTreeTopCertificate_0335)

theorem goodTreeTopCertificate_0337 :
    treeCertificate goodLookup goodTreeTop_0337 := by
  simpa [goodTreeTop_0337] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16060)
      goodTreeChunkCertificate_340 goodTreeChunkCertificate_341)

theorem goodTreeTopCertificate_0338 :
    treeCertificate goodLookup goodTreeTop_0338 := by
  simpa [goodTreeTop_0338] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16156)
      goodTreeChunkCertificate_343 goodTreeChunkCertificate_344)

theorem goodTreeTopCertificate_0339 :
    treeCertificate goodLookup goodTreeTop_0339 := by
  simpa [goodTreeTop_0339] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16124)
      goodTreeChunkCertificate_342 goodTreeTopCertificate_0338)

theorem goodTreeTopCertificate_0340 :
    treeCertificate goodLookup goodTreeTop_0340 := by
  simpa [goodTreeTop_0340] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16092)
      goodTreeTopCertificate_0337 goodTreeTopCertificate_0339)

theorem goodTreeTopCertificate_0341 :
    treeCertificate goodLookup goodTreeTop_0341 := by
  simpa [goodTreeTop_0341] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16028)
      goodTreeTopCertificate_0336 goodTreeTopCertificate_0340)

theorem goodTreeTopCertificate_0342 :
    treeCertificate goodLookup goodTreeTop_0342 := by
  simpa [goodTreeTop_0342] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16220)
      goodTreeChunkCertificate_345 goodTreeChunkCertificate_346)

theorem goodTreeTopCertificate_0343 :
    treeCertificate goodLookup goodTreeTop_0343 := by
  simpa [goodTreeTop_0343] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16328)
      goodTreeChunkCertificate_348 goodTreeChunkCertificate_349)

theorem goodTreeTopCertificate_0344 :
    treeCertificate goodLookup goodTreeTop_0344 := by
  simpa [goodTreeTop_0344] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16285)
      goodTreeChunkCertificate_347 goodTreeTopCertificate_0343)

theorem goodTreeTopCertificate_0345 :
    treeCertificate goodLookup goodTreeTop_0345 := by
  simpa [goodTreeTop_0345] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16252)
      goodTreeTopCertificate_0342 goodTreeTopCertificate_0344)

theorem goodTreeTopCertificate_0346 :
    treeCertificate goodLookup goodTreeTop_0346 := by
  simpa [goodTreeTop_0346] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16398)
      goodTreeChunkCertificate_350 goodTreeChunkCertificate_351)

theorem goodTreeTopCertificate_0347 :
    treeCertificate goodLookup goodTreeTop_0347 := by
  simpa [goodTreeTop_0347] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16513)
      goodTreeChunkCertificate_353 goodTreeChunkCertificate_354)

theorem goodTreeTopCertificate_0348 :
    treeCertificate goodLookup goodTreeTop_0348 := by
  simpa [goodTreeTop_0348] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16475)
      goodTreeChunkCertificate_352 goodTreeTopCertificate_0347)

theorem goodTreeTopCertificate_0349 :
    treeCertificate goodLookup goodTreeTop_0349 := by
  simpa [goodTreeTop_0349] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16442)
      goodTreeTopCertificate_0346 goodTreeTopCertificate_0348)

theorem goodTreeTopCertificate_0350 :
    treeCertificate goodLookup goodTreeTop_0350 := by
  simpa [goodTreeTop_0350] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16363)
      goodTreeTopCertificate_0345 goodTreeTopCertificate_0349)

theorem goodTreeTopCertificate_0351 :
    treeCertificate goodLookup goodTreeTop_0351 := by
  simpa [goodTreeTop_0351] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16188)
      goodTreeTopCertificate_0341 goodTreeTopCertificate_0350)

theorem goodTreeTopCertificate_0352 :
    treeCertificate goodLookup goodTreeTop_0352 := by
  simpa [goodTreeTop_0352] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15868)
      goodTreeTopCertificate_0332 goodTreeTopCertificate_0351)

theorem goodTreeTopCertificate_0353 :
    treeCertificate goodLookup goodTreeTop_0353 := by
  simpa [goodTreeTop_0353] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16591)
      goodTreeChunkCertificate_355 goodTreeChunkCertificate_356)

theorem goodTreeTopCertificate_0354 :
    treeCertificate goodLookup goodTreeTop_0354 := by
  simpa [goodTreeTop_0354] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16704)
      goodTreeChunkCertificate_358 goodTreeChunkCertificate_359)

theorem goodTreeTopCertificate_0355 :
    treeCertificate goodLookup goodTreeTop_0355 := by
  simpa [goodTreeTop_0355] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16670)
      goodTreeChunkCertificate_357 goodTreeTopCertificate_0354)

theorem goodTreeTopCertificate_0356 :
    treeCertificate goodLookup goodTreeTop_0356 := by
  simpa [goodTreeTop_0356] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16627)
      goodTreeTopCertificate_0353 goodTreeTopCertificate_0355)

theorem goodTreeTopCertificate_0357 :
    treeCertificate goodLookup goodTreeTop_0357 := by
  simpa [goodTreeTop_0357] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16785)
      goodTreeChunkCertificate_360 goodTreeChunkCertificate_361)

theorem goodTreeTopCertificate_0358 :
    treeCertificate goodLookup goodTreeTop_0358 := by
  simpa [goodTreeTop_0358] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16895)
      goodTreeChunkCertificate_363 goodTreeChunkCertificate_364)

theorem goodTreeTopCertificate_0359 :
    treeCertificate goodLookup goodTreeTop_0359 := by
  simpa [goodTreeTop_0359] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16855)
      goodTreeChunkCertificate_362 goodTreeTopCertificate_0358)

theorem goodTreeTopCertificate_0360 :
    treeCertificate goodLookup goodTreeTop_0360 := by
  simpa [goodTreeTop_0360] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16820)
      goodTreeTopCertificate_0357 goodTreeTopCertificate_0359)

theorem goodTreeTopCertificate_0361 :
    treeCertificate goodLookup goodTreeTop_0361 := by
  simpa [goodTreeTop_0361] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16743)
      goodTreeTopCertificate_0356 goodTreeTopCertificate_0360)

theorem goodTreeTopCertificate_0362 :
    treeCertificate goodLookup goodTreeTop_0362 := by
  simpa [goodTreeTop_0362] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16969)
      goodTreeChunkCertificate_365 goodTreeChunkCertificate_366)

theorem goodTreeTopCertificate_0363 :
    treeCertificate goodLookup goodTreeTop_0363 := by
  simpa [goodTreeTop_0363] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17085)
      goodTreeChunkCertificate_368 goodTreeChunkCertificate_369)

theorem goodTreeTopCertificate_0364 :
    treeCertificate goodLookup goodTreeTop_0364 := by
  simpa [goodTreeTop_0364] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17050)
      goodTreeChunkCertificate_367 goodTreeTopCertificate_0363)

theorem goodTreeTopCertificate_0365 :
    treeCertificate goodLookup goodTreeTop_0365 := by
  simpa [goodTreeTop_0365] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17013)
      goodTreeTopCertificate_0362 goodTreeTopCertificate_0364)

theorem goodTreeTopCertificate_0366 :
    treeCertificate goodLookup goodTreeTop_0366 := by
  simpa [goodTreeTop_0366] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17164)
      goodTreeChunkCertificate_370 goodTreeChunkCertificate_371)

theorem goodTreeTopCertificate_0367 :
    treeCertificate goodLookup goodTreeTop_0367 := by
  simpa [goodTreeTop_0367] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17268)
      goodTreeChunkCertificate_373 goodTreeChunkCertificate_374)

theorem goodTreeTopCertificate_0368 :
    treeCertificate goodLookup goodTreeTop_0368 := by
  simpa [goodTreeTop_0368] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17236)
      goodTreeChunkCertificate_372 goodTreeTopCertificate_0367)

theorem goodTreeTopCertificate_0369 :
    treeCertificate goodLookup goodTreeTop_0369 := by
  simpa [goodTreeTop_0369] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17198)
      goodTreeTopCertificate_0366 goodTreeTopCertificate_0368)

theorem goodTreeTopCertificate_0370 :
    treeCertificate goodLookup goodTreeTop_0370 := by
  simpa [goodTreeTop_0370] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17124)
      goodTreeTopCertificate_0365 goodTreeTopCertificate_0369)

theorem goodTreeTopCertificate_0371 :
    treeCertificate goodLookup goodTreeTop_0371 := by
  simpa [goodTreeTop_0371] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16934)
      goodTreeTopCertificate_0361 goodTreeTopCertificate_0370)

theorem goodTreeTopCertificate_0372 :
    treeCertificate goodLookup goodTreeTop_0372 := by
  simpa [goodTreeTop_0372] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17332)
      goodTreeChunkCertificate_375 goodTreeChunkCertificate_376)

theorem goodTreeTopCertificate_0373 :
    treeCertificate goodLookup goodTreeTop_0373 := by
  simpa [goodTreeTop_0373] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17428)
      goodTreeChunkCertificate_378 goodTreeChunkCertificate_379)

theorem goodTreeTopCertificate_0374 :
    treeCertificate goodLookup goodTreeTop_0374 := by
  simpa [goodTreeTop_0374] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17396)
      goodTreeChunkCertificate_377 goodTreeTopCertificate_0373)

theorem goodTreeTopCertificate_0375 :
    treeCertificate goodLookup goodTreeTop_0375 := by
  simpa [goodTreeTop_0375] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17364)
      goodTreeTopCertificate_0372 goodTreeTopCertificate_0374)

theorem goodTreeTopCertificate_0376 :
    treeCertificate goodLookup goodTreeTop_0376 := by
  simpa [goodTreeTop_0376] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17492)
      goodTreeChunkCertificate_380 goodTreeChunkCertificate_381)

theorem goodTreeTopCertificate_0377 :
    treeCertificate goodLookup goodTreeTop_0377 := by
  simpa [goodTreeTop_0377] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17588)
      goodTreeChunkCertificate_383 goodTreeChunkCertificate_384)

theorem goodTreeTopCertificate_0378 :
    treeCertificate goodLookup goodTreeTop_0378 := by
  simpa [goodTreeTop_0378] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17556)
      goodTreeChunkCertificate_382 goodTreeTopCertificate_0377)

theorem goodTreeTopCertificate_0379 :
    treeCertificate goodLookup goodTreeTop_0379 := by
  simpa [goodTreeTop_0379] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17524)
      goodTreeTopCertificate_0376 goodTreeTopCertificate_0378)

theorem goodTreeTopCertificate_0380 :
    treeCertificate goodLookup goodTreeTop_0380 := by
  simpa [goodTreeTop_0380] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17460)
      goodTreeTopCertificate_0375 goodTreeTopCertificate_0379)

theorem goodTreeTopCertificate_0381 :
    treeCertificate goodLookup goodTreeTop_0381 := by
  simpa [goodTreeTop_0381] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17652)
      goodTreeChunkCertificate_385 goodTreeChunkCertificate_386)

theorem goodTreeTopCertificate_0382 :
    treeCertificate goodLookup goodTreeTop_0382 := by
  simpa [goodTreeTop_0382] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17792)
      goodTreeChunkCertificate_388 goodTreeChunkCertificate_389)

theorem goodTreeTopCertificate_0383 :
    treeCertificate goodLookup goodTreeTop_0383 := by
  simpa [goodTreeTop_0383] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17746)
      goodTreeChunkCertificate_387 goodTreeTopCertificate_0382)

theorem goodTreeTopCertificate_0384 :
    treeCertificate goodLookup goodTreeTop_0384 := by
  simpa [goodTreeTop_0384] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17684)
      goodTreeTopCertificate_0381 goodTreeTopCertificate_0383)

theorem goodTreeTopCertificate_0385 :
    treeCertificate goodLookup goodTreeTop_0385 := by
  simpa [goodTreeTop_0385] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17895)
      goodTreeChunkCertificate_390 goodTreeChunkCertificate_391)

theorem goodTreeTopCertificate_0386 :
    treeCertificate goodLookup goodTreeTop_0386 := by
  simpa [goodTreeTop_0386] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18060)
      goodTreeChunkCertificate_393 goodTreeChunkCertificate_394)

theorem goodTreeTopCertificate_0387 :
    treeCertificate goodLookup goodTreeTop_0387 := by
  simpa [goodTreeTop_0387] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18011)
      goodTreeChunkCertificate_392 goodTreeTopCertificate_0386)

theorem goodTreeTopCertificate_0388 :
    treeCertificate goodLookup goodTreeTop_0388 := by
  simpa [goodTreeTop_0388] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17955)
      goodTreeTopCertificate_0385 goodTreeTopCertificate_0387)

theorem goodTreeTopCertificate_0389 :
    treeCertificate goodLookup goodTreeTop_0389 := by
  simpa [goodTreeTop_0389] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17841)
      goodTreeTopCertificate_0384 goodTreeTopCertificate_0388)

theorem goodTreeTopCertificate_0390 :
    treeCertificate goodLookup goodTreeTop_0390 := by
  simpa [goodTreeTop_0390] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17620)
      goodTreeTopCertificate_0380 goodTreeTopCertificate_0389)

theorem goodTreeTopCertificate_0391 :
    treeCertificate goodLookup goodTreeTop_0391 := by
  simpa [goodTreeTop_0391] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 17300)
      goodTreeTopCertificate_0371 goodTreeTopCertificate_0390)

theorem goodTreeTopCertificate_0392 :
    treeCertificate goodLookup goodTreeTop_0392 := by
  simpa [goodTreeTop_0392] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 16558)
      goodTreeTopCertificate_0352 goodTreeTopCertificate_0391)

theorem goodTreeTopCertificate_0393 :
    treeCertificate goodLookup goodTreeTop_0393 := by
  simpa [goodTreeTop_0393] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18159)
      goodTreeChunkCertificate_395 goodTreeChunkCertificate_396)

theorem goodTreeTopCertificate_0394 :
    treeCertificate goodLookup goodTreeTop_0394 := by
  simpa [goodTreeTop_0394] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18310)
      goodTreeChunkCertificate_397 goodTreeChunkCertificate_398)

theorem goodTreeTopCertificate_0395 :
    treeCertificate goodLookup goodTreeTop_0395 := by
  simpa [goodTreeTop_0395] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18240)
      goodTreeTopCertificate_0393 goodTreeTopCertificate_0394)

theorem goodTreeTopCertificate_0396 :
    treeCertificate goodLookup goodTreeTop_0396 := by
  simpa [goodTreeTop_0396] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18465)
      goodTreeChunkCertificate_399 goodTreeChunkCertificate_400)

theorem goodTreeTopCertificate_0397 :
    treeCertificate goodLookup goodTreeTop_0397 := by
  simpa [goodTreeTop_0397] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18689)
      goodTreeChunkCertificate_402 goodTreeChunkCertificate_403)

theorem goodTreeTopCertificate_0398 :
    treeCertificate goodLookup goodTreeTop_0398 := by
  simpa [goodTreeTop_0398] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18603)
      goodTreeChunkCertificate_401 goodTreeTopCertificate_0397)

theorem goodTreeTopCertificate_0399 :
    treeCertificate goodLookup goodTreeTop_0399 := by
  simpa [goodTreeTop_0399] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18536)
      goodTreeTopCertificate_0396 goodTreeTopCertificate_0398)

theorem goodTreeTopCertificate_0400 :
    treeCertificate goodLookup goodTreeTop_0400 := by
  simpa [goodTreeTop_0400] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18377)
      goodTreeTopCertificate_0395 goodTreeTopCertificate_0399)

theorem goodTreeTopCertificate_0401 :
    treeCertificate goodLookup goodTreeTop_0401 := by
  simpa [goodTreeTop_0401] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18831)
      goodTreeChunkCertificate_404 goodTreeChunkCertificate_405)

theorem goodTreeTopCertificate_0402 :
    treeCertificate goodLookup goodTreeTop_0402 := by
  simpa [goodTreeTop_0402] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18975)
      goodTreeChunkCertificate_407 goodTreeChunkCertificate_408)

theorem goodTreeTopCertificate_0403 :
    treeCertificate goodLookup goodTreeTop_0403 := by
  simpa [goodTreeTop_0403] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18941)
      goodTreeChunkCertificate_406 goodTreeTopCertificate_0402)

theorem goodTreeTopCertificate_0404 :
    treeCertificate goodLookup goodTreeTop_0404 := by
  simpa [goodTreeTop_0404] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18893)
      goodTreeTopCertificate_0401 goodTreeTopCertificate_0403)

theorem goodTreeTopCertificate_0405 :
    treeCertificate goodLookup goodTreeTop_0405 := by
  simpa [goodTreeTop_0405] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19065)
      goodTreeChunkCertificate_409 goodTreeChunkCertificate_410)

theorem goodTreeTopCertificate_0406 :
    treeCertificate goodLookup goodTreeTop_0406 := by
  simpa [goodTreeTop_0406] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19197)
      goodTreeChunkCertificate_412 goodTreeChunkCertificate_413)

theorem goodTreeTopCertificate_0407 :
    treeCertificate goodLookup goodTreeTop_0407 := by
  simpa [goodTreeTop_0407] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19157)
      goodTreeChunkCertificate_411 goodTreeTopCertificate_0406)

theorem goodTreeTopCertificate_0408 :
    treeCertificate goodLookup goodTreeTop_0408 := by
  simpa [goodTreeTop_0408] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19103)
      goodTreeTopCertificate_0405 goodTreeTopCertificate_0407)

theorem goodTreeTopCertificate_0409 :
    treeCertificate goodLookup goodTreeTop_0409 := by
  simpa [goodTreeTop_0409] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19016)
      goodTreeTopCertificate_0404 goodTreeTopCertificate_0408)

theorem goodTreeTopCertificate_0410 :
    treeCertificate goodLookup goodTreeTop_0410 := by
  simpa [goodTreeTop_0410] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18756)
      goodTreeTopCertificate_0400 goodTreeTopCertificate_0409)

theorem goodTreeTopCertificate_0411 :
    treeCertificate goodLookup goodTreeTop_0411 := by
  simpa [goodTreeTop_0411] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19277)
      goodTreeChunkCertificate_414 goodTreeChunkCertificate_415)

theorem goodTreeTopCertificate_0412 :
    treeCertificate goodLookup goodTreeTop_0412 := by
  simpa [goodTreeTop_0412] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19419)
      goodTreeChunkCertificate_417 goodTreeChunkCertificate_418)

theorem goodTreeTopCertificate_0413 :
    treeCertificate goodLookup goodTreeTop_0413 := by
  simpa [goodTreeTop_0413] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19372)
      goodTreeChunkCertificate_416 goodTreeTopCertificate_0412)

theorem goodTreeTopCertificate_0414 :
    treeCertificate goodLookup goodTreeTop_0414 := by
  simpa [goodTreeTop_0414] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19323)
      goodTreeTopCertificate_0411 goodTreeTopCertificate_0413)

theorem goodTreeTopCertificate_0415 :
    treeCertificate goodLookup goodTreeTop_0415 := by
  simpa [goodTreeTop_0415] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19493)
      goodTreeChunkCertificate_419 goodTreeChunkCertificate_420)

theorem goodTreeTopCertificate_0416 :
    treeCertificate goodLookup goodTreeTop_0416 := by
  simpa [goodTreeTop_0416] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19634)
      goodTreeChunkCertificate_422 goodTreeChunkCertificate_423)

theorem goodTreeTopCertificate_0417 :
    treeCertificate goodLookup goodTreeTop_0417 := by
  simpa [goodTreeTop_0417] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19579)
      goodTreeChunkCertificate_421 goodTreeTopCertificate_0416)

theorem goodTreeTopCertificate_0418 :
    treeCertificate goodLookup goodTreeTop_0418 := by
  simpa [goodTreeTop_0418] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19541)
      goodTreeTopCertificate_0415 goodTreeTopCertificate_0417)

theorem goodTreeTopCertificate_0419 :
    treeCertificate goodLookup goodTreeTop_0419 := by
  simpa [goodTreeTop_0419] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19451)
      goodTreeTopCertificate_0414 goodTreeTopCertificate_0418)

theorem goodTreeTopCertificate_0420 :
    treeCertificate goodLookup goodTreeTop_0420 := by
  simpa [goodTreeTop_0420] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19713)
      goodTreeChunkCertificate_424 goodTreeChunkCertificate_425)

theorem goodTreeTopCertificate_0421 :
    treeCertificate goodLookup goodTreeTop_0421 := by
  simpa [goodTreeTop_0421] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19851)
      goodTreeChunkCertificate_427 goodTreeChunkCertificate_428)

theorem goodTreeTopCertificate_0422 :
    treeCertificate goodLookup goodTreeTop_0422 := by
  simpa [goodTreeTop_0422] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19799)
      goodTreeChunkCertificate_426 goodTreeTopCertificate_0421)

theorem goodTreeTopCertificate_0423 :
    treeCertificate goodLookup goodTreeTop_0423 := by
  simpa [goodTreeTop_0423] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19754)
      goodTreeTopCertificate_0420 goodTreeTopCertificate_0422)

theorem goodTreeTopCertificate_0424 :
    treeCertificate goodLookup goodTreeTop_0424 := by
  simpa [goodTreeTop_0424] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19932)
      goodTreeChunkCertificate_429 goodTreeChunkCertificate_430)

theorem goodTreeTopCertificate_0425 :
    treeCertificate goodLookup goodTreeTop_0425 := by
  simpa [goodTreeTop_0425] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20056)
      goodTreeChunkCertificate_432 goodTreeChunkCertificate_433)

theorem goodTreeTopCertificate_0426 :
    treeCertificate goodLookup goodTreeTop_0426 := by
  simpa [goodTreeTop_0426] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20018)
      goodTreeChunkCertificate_431 goodTreeTopCertificate_0425)

theorem goodTreeTopCertificate_0427 :
    treeCertificate goodLookup goodTreeTop_0427 := by
  simpa [goodTreeTop_0427] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19969)
      goodTreeTopCertificate_0424 goodTreeTopCertificate_0426)

theorem goodTreeTopCertificate_0428 :
    treeCertificate goodLookup goodTreeTop_0428 := by
  simpa [goodTreeTop_0428] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19895)
      goodTreeTopCertificate_0423 goodTreeTopCertificate_0427)

theorem goodTreeTopCertificate_0429 :
    treeCertificate goodLookup goodTreeTop_0429 := by
  simpa [goodTreeTop_0429] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19673)
      goodTreeTopCertificate_0419 goodTreeTopCertificate_0428)

theorem goodTreeTopCertificate_0430 :
    treeCertificate goodLookup goodTreeTop_0430 := by
  simpa [goodTreeTop_0430] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 19237)
      goodTreeTopCertificate_0410 goodTreeTopCertificate_0429)

theorem goodTreeTopCertificate_0431 :
    treeCertificate goodLookup goodTreeTop_0431 := by
  simpa [goodTreeTop_0431] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20142)
      goodTreeChunkCertificate_434 goodTreeChunkCertificate_435)

theorem goodTreeTopCertificate_0432 :
    treeCertificate goodLookup goodTreeTop_0432 := by
  simpa [goodTreeTop_0432] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20264)
      goodTreeChunkCertificate_437 goodTreeChunkCertificate_438)

theorem goodTreeTopCertificate_0433 :
    treeCertificate goodLookup goodTreeTop_0433 := by
  simpa [goodTreeTop_0433] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20225)
      goodTreeChunkCertificate_436 goodTreeTopCertificate_0432)

theorem goodTreeTopCertificate_0434 :
    treeCertificate goodLookup goodTreeTop_0434 := by
  simpa [goodTreeTop_0434] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20184)
      goodTreeTopCertificate_0431 goodTreeTopCertificate_0433)

theorem goodTreeTopCertificate_0435 :
    treeCertificate goodLookup goodTreeTop_0435 := by
  simpa [goodTreeTop_0435] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20357)
      goodTreeChunkCertificate_439 goodTreeChunkCertificate_440)

theorem goodTreeTopCertificate_0436 :
    treeCertificate goodLookup goodTreeTop_0436 := by
  simpa [goodTreeTop_0436] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20478)
      goodTreeChunkCertificate_442 goodTreeChunkCertificate_443)

theorem goodTreeTopCertificate_0437 :
    treeCertificate goodLookup goodTreeTop_0437 := by
  simpa [goodTreeTop_0437] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20433)
      goodTreeChunkCertificate_441 goodTreeTopCertificate_0436)

theorem goodTreeTopCertificate_0438 :
    treeCertificate goodLookup goodTreeTop_0438 := by
  simpa [goodTreeTop_0438] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20391)
      goodTreeTopCertificate_0435 goodTreeTopCertificate_0437)

theorem goodTreeTopCertificate_0439 :
    treeCertificate goodLookup goodTreeTop_0439 := by
  simpa [goodTreeTop_0439] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20315)
      goodTreeTopCertificate_0434 goodTreeTopCertificate_0438)

theorem goodTreeTopCertificate_0440 :
    treeCertificate goodLookup goodTreeTop_0440 := by
  simpa [goodTreeTop_0440] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20578)
      goodTreeChunkCertificate_444 goodTreeChunkCertificate_445)

theorem goodTreeTopCertificate_0441 :
    treeCertificate goodLookup goodTreeTop_0441 := by
  simpa [goodTreeTop_0441] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20729)
      goodTreeChunkCertificate_447 goodTreeChunkCertificate_448)

theorem goodTreeTopCertificate_0442 :
    treeCertificate goodLookup goodTreeTop_0442 := by
  simpa [goodTreeTop_0442] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20674)
      goodTreeChunkCertificate_446 goodTreeTopCertificate_0441)

theorem goodTreeTopCertificate_0443 :
    treeCertificate goodLookup goodTreeTop_0443 := by
  simpa [goodTreeTop_0443] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20619)
      goodTreeTopCertificate_0440 goodTreeTopCertificate_0442)

theorem goodTreeTopCertificate_0444 :
    treeCertificate goodLookup goodTreeTop_0444 := by
  simpa [goodTreeTop_0444] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20819)
      goodTreeChunkCertificate_449 goodTreeChunkCertificate_450)

theorem goodTreeTopCertificate_0445 :
    treeCertificate goodLookup goodTreeTop_0445 := by
  simpa [goodTreeTop_0445] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20934)
      goodTreeChunkCertificate_452 goodTreeChunkCertificate_453)

theorem goodTreeTopCertificate_0446 :
    treeCertificate goodLookup goodTreeTop_0446 := by
  simpa [goodTreeTop_0446] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20894)
      goodTreeChunkCertificate_451 goodTreeTopCertificate_0445)

theorem goodTreeTopCertificate_0447 :
    treeCertificate goodLookup goodTreeTop_0447 := by
  simpa [goodTreeTop_0447] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20857)
      goodTreeTopCertificate_0444 goodTreeTopCertificate_0446)

theorem goodTreeTopCertificate_0448 :
    treeCertificate goodLookup goodTreeTop_0448 := by
  simpa [goodTreeTop_0448] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20781)
      goodTreeTopCertificate_0443 goodTreeTopCertificate_0447)

theorem goodTreeTopCertificate_0449 :
    treeCertificate goodLookup goodTreeTop_0449 := by
  simpa [goodTreeTop_0449] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20514)
      goodTreeTopCertificate_0439 goodTreeTopCertificate_0448)

theorem goodTreeTopCertificate_0450 :
    treeCertificate goodLookup goodTreeTop_0450 := by
  simpa [goodTreeTop_0450] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21011)
      goodTreeChunkCertificate_454 goodTreeChunkCertificate_455)

theorem goodTreeTopCertificate_0451 :
    treeCertificate goodLookup goodTreeTop_0451 := by
  simpa [goodTreeTop_0451] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21126)
      goodTreeChunkCertificate_457 goodTreeChunkCertificate_458)

theorem goodTreeTopCertificate_0452 :
    treeCertificate goodLookup goodTreeTop_0452 := by
  simpa [goodTreeTop_0452] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21089)
      goodTreeChunkCertificate_456 goodTreeTopCertificate_0451)

theorem goodTreeTopCertificate_0453 :
    treeCertificate goodLookup goodTreeTop_0453 := by
  simpa [goodTreeTop_0453] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21051)
      goodTreeTopCertificate_0450 goodTreeTopCertificate_0452)

theorem goodTreeTopCertificate_0454 :
    treeCertificate goodLookup goodTreeTop_0454 := by
  simpa [goodTreeTop_0454] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21203)
      goodTreeChunkCertificate_459 goodTreeChunkCertificate_460)

theorem goodTreeTopCertificate_0455 :
    treeCertificate goodLookup goodTreeTop_0455 := by
  simpa [goodTreeTop_0455] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21330)
      goodTreeChunkCertificate_462 goodTreeChunkCertificate_463)

theorem goodTreeTopCertificate_0456 :
    treeCertificate goodLookup goodTreeTop_0456 := by
  simpa [goodTreeTop_0456] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21288)
      goodTreeChunkCertificate_461 goodTreeTopCertificate_0455)

theorem goodTreeTopCertificate_0457 :
    treeCertificate goodLookup goodTreeTop_0457 := by
  simpa [goodTreeTop_0457] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21241)
      goodTreeTopCertificate_0454 goodTreeTopCertificate_0456)

theorem goodTreeTopCertificate_0458 :
    treeCertificate goodLookup goodTreeTop_0458 := by
  simpa [goodTreeTop_0458] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21166)
      goodTreeTopCertificate_0453 goodTreeTopCertificate_0457)

theorem goodTreeTopCertificate_0459 :
    treeCertificate goodLookup goodTreeTop_0459 := by
  simpa [goodTreeTop_0459] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21414)
      goodTreeChunkCertificate_464 goodTreeChunkCertificate_465)

theorem goodTreeTopCertificate_0460 :
    treeCertificate goodLookup goodTreeTop_0460 := by
  simpa [goodTreeTop_0460] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21541)
      goodTreeChunkCertificate_467 goodTreeChunkCertificate_468)

theorem goodTreeTopCertificate_0461 :
    treeCertificate goodLookup goodTreeTop_0461 := by
  simpa [goodTreeTop_0461] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21502)
      goodTreeChunkCertificate_466 goodTreeTopCertificate_0460)

theorem goodTreeTopCertificate_0462 :
    treeCertificate goodLookup goodTreeTop_0462 := by
  simpa [goodTreeTop_0462] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21453)
      goodTreeTopCertificate_0459 goodTreeTopCertificate_0461)

theorem goodTreeTopCertificate_0463 :
    treeCertificate goodLookup goodTreeTop_0463 := by
  simpa [goodTreeTop_0463] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21625)
      goodTreeChunkCertificate_469 goodTreeChunkCertificate_470)

theorem goodTreeTopCertificate_0464 :
    treeCertificate goodLookup goodTreeTop_0464 := by
  simpa [goodTreeTop_0464] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21740)
      goodTreeChunkCertificate_472 goodTreeChunkCertificate_473)

theorem goodTreeTopCertificate_0465 :
    treeCertificate goodLookup goodTreeTop_0465 := by
  simpa [goodTreeTop_0465] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21706)
      goodTreeChunkCertificate_471 goodTreeTopCertificate_0464)

theorem goodTreeTopCertificate_0466 :
    treeCertificate goodLookup goodTreeTop_0466 := by
  simpa [goodTreeTop_0466] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21666)
      goodTreeTopCertificate_0463 goodTreeTopCertificate_0465)

theorem goodTreeTopCertificate_0467 :
    treeCertificate goodLookup goodTreeTop_0467 := by
  simpa [goodTreeTop_0467] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21583)
      goodTreeTopCertificate_0462 goodTreeTopCertificate_0466)

theorem goodTreeTopCertificate_0468 :
    treeCertificate goodLookup goodTreeTop_0468 := by
  simpa [goodTreeTop_0468] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21369)
      goodTreeTopCertificate_0458 goodTreeTopCertificate_0467)

theorem goodTreeTopCertificate_0469 :
    treeCertificate goodLookup goodTreeTop_0469 := by
  simpa [goodTreeTop_0469] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20971)
      goodTreeTopCertificate_0449 goodTreeTopCertificate_0468)

theorem goodTreeTopCertificate_0470 :
    treeCertificate goodLookup goodTreeTop_0470 := by
  simpa [goodTreeTop_0470] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 20109)
      goodTreeTopCertificate_0430 goodTreeTopCertificate_0469)

theorem goodTreeTopCertificate_0471 :
    treeCertificate goodLookup goodTreeTop_0471 := by
  simpa [goodTreeTop_0471] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 18116)
      goodTreeTopCertificate_0392 goodTreeTopCertificate_0470)

theorem goodTreeTopCertificate_0472 :
    treeCertificate goodLookup goodTreeTop_0472 := by
  simpa [goodTreeTop_0472] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21804)
      goodTreeChunkCertificate_474 goodTreeChunkCertificate_475)

theorem goodTreeTopCertificate_0473 :
    treeCertificate goodLookup goodTreeTop_0473 := by
  simpa [goodTreeTop_0473] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21868)
      goodTreeChunkCertificate_476 goodTreeChunkCertificate_477)

theorem goodTreeTopCertificate_0474 :
    treeCertificate goodLookup goodTreeTop_0474 := by
  simpa [goodTreeTop_0474] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21836)
      goodTreeTopCertificate_0472 goodTreeTopCertificate_0473)

theorem goodTreeTopCertificate_0475 :
    treeCertificate goodLookup goodTreeTop_0475 := by
  simpa [goodTreeTop_0475] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21932)
      goodTreeChunkCertificate_478 goodTreeChunkCertificate_479)

theorem goodTreeTopCertificate_0476 :
    treeCertificate goodLookup goodTreeTop_0476 := by
  simpa [goodTreeTop_0476] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22166)
      goodTreeChunkCertificate_481 goodTreeChunkCertificate_482)

theorem goodTreeTopCertificate_0477 :
    treeCertificate goodLookup goodTreeTop_0477 := by
  simpa [goodTreeTop_0477] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22096)
      goodTreeChunkCertificate_480 goodTreeTopCertificate_0476)

theorem goodTreeTopCertificate_0478 :
    treeCertificate goodLookup goodTreeTop_0478 := by
  simpa [goodTreeTop_0478] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22016)
      goodTreeTopCertificate_0475 goodTreeTopCertificate_0477)

theorem goodTreeTopCertificate_0479 :
    treeCertificate goodLookup goodTreeTop_0479 := by
  simpa [goodTreeTop_0479] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21900)
      goodTreeTopCertificate_0474 goodTreeTopCertificate_0478)

theorem goodTreeTopCertificate_0480 :
    treeCertificate goodLookup goodTreeTop_0480 := by
  simpa [goodTreeTop_0480] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22350)
      goodTreeChunkCertificate_483 goodTreeChunkCertificate_484)

theorem goodTreeTopCertificate_0481 :
    treeCertificate goodLookup goodTreeTop_0481 := by
  simpa [goodTreeTop_0481] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22606)
      goodTreeChunkCertificate_486 goodTreeChunkCertificate_487)

theorem goodTreeTopCertificate_0482 :
    treeCertificate goodLookup goodTreeTop_0482 := by
  simpa [goodTreeTop_0482] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22531)
      goodTreeChunkCertificate_485 goodTreeTopCertificate_0481)

theorem goodTreeTopCertificate_0483 :
    treeCertificate goodLookup goodTreeTop_0483 := by
  simpa [goodTreeTop_0483] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22442)
      goodTreeTopCertificate_0480 goodTreeTopCertificate_0482)

theorem goodTreeTopCertificate_0484 :
    treeCertificate goodLookup goodTreeTop_0484 := by
  simpa [goodTreeTop_0484] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22788)
      goodTreeChunkCertificate_488 goodTreeChunkCertificate_489)

theorem goodTreeTopCertificate_0485 :
    treeCertificate goodLookup goodTreeTop_0485 := by
  simpa [goodTreeTop_0485] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22987)
      goodTreeChunkCertificate_491 goodTreeChunkCertificate_492)

theorem goodTreeTopCertificate_0486 :
    treeCertificate goodLookup goodTreeTop_0486 := by
  simpa [goodTreeTop_0486] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22934)
      goodTreeChunkCertificate_490 goodTreeTopCertificate_0485)

theorem goodTreeTopCertificate_0487 :
    treeCertificate goodLookup goodTreeTop_0487 := by
  simpa [goodTreeTop_0487] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22858)
      goodTreeTopCertificate_0484 goodTreeTopCertificate_0486)

theorem goodTreeTopCertificate_0488 :
    treeCertificate goodLookup goodTreeTop_0488 := by
  simpa [goodTreeTop_0488] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22702)
      goodTreeTopCertificate_0483 goodTreeTopCertificate_0487)

theorem goodTreeTopCertificate_0489 :
    treeCertificate goodLookup goodTreeTop_0489 := by
  simpa [goodTreeTop_0489] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 22271)
      goodTreeTopCertificate_0479 goodTreeTopCertificate_0488)

theorem goodTreeTopCertificate_0490 :
    treeCertificate goodLookup goodTreeTop_0490 := by
  simpa [goodTreeTop_0490] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23060)
      goodTreeChunkCertificate_493 goodTreeChunkCertificate_494)

theorem goodTreeTopCertificate_0491 :
    treeCertificate goodLookup goodTreeTop_0491 := by
  simpa [goodTreeTop_0491] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23220)
      goodTreeChunkCertificate_496 goodTreeChunkCertificate_497)

theorem goodTreeTopCertificate_0492 :
    treeCertificate goodLookup goodTreeTop_0492 := by
  simpa [goodTreeTop_0492] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23164)
      goodTreeChunkCertificate_495 goodTreeTopCertificate_0491)

theorem goodTreeTopCertificate_0493 :
    treeCertificate goodLookup goodTreeTop_0493 := by
  simpa [goodTreeTop_0493] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23107)
      goodTreeTopCertificate_0490 goodTreeTopCertificate_0492)

theorem goodTreeTopCertificate_0494 :
    treeCertificate goodLookup goodTreeTop_0494 := by
  simpa [goodTreeTop_0494] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23292)
      goodTreeChunkCertificate_498 goodTreeChunkCertificate_499)

theorem goodTreeTopCertificate_0495 :
    treeCertificate goodLookup goodTreeTop_0495 := by
  simpa [goodTreeTop_0495] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23451)
      goodTreeChunkCertificate_501 goodTreeChunkCertificate_502)

theorem goodTreeTopCertificate_0496 :
    treeCertificate goodLookup goodTreeTop_0496 := by
  simpa [goodTreeTop_0496] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23394)
      goodTreeChunkCertificate_500 goodTreeTopCertificate_0495)

theorem goodTreeTopCertificate_0497 :
    treeCertificate goodLookup goodTreeTop_0497 := by
  simpa [goodTreeTop_0497] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23337)
      goodTreeTopCertificate_0494 goodTreeTopCertificate_0496)

theorem goodTreeTopCertificate_0498 :
    treeCertificate goodLookup goodTreeTop_0498 := by
  simpa [goodTreeTop_0498] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23255)
      goodTreeTopCertificate_0493 goodTreeTopCertificate_0497)

theorem goodTreeTopCertificate_0499 :
    treeCertificate goodLookup goodTreeTop_0499 := by
  simpa [goodTreeTop_0499] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23525)
      goodTreeChunkCertificate_503 goodTreeChunkCertificate_504)

theorem goodTreeTopCertificate_0500 :
    treeCertificate goodLookup goodTreeTop_0500 := by
  simpa [goodTreeTop_0500] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23680)
      goodTreeChunkCertificate_506 goodTreeChunkCertificate_507)

theorem goodTreeTopCertificate_0501 :
    treeCertificate goodLookup goodTreeTop_0501 := by
  simpa [goodTreeTop_0501] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23627)
      goodTreeChunkCertificate_505 goodTreeTopCertificate_0500)

theorem goodTreeTopCertificate_0502 :
    treeCertificate goodLookup goodTreeTop_0502 := by
  simpa [goodTreeTop_0502] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23570)
      goodTreeTopCertificate_0499 goodTreeTopCertificate_0501)

theorem goodTreeTopCertificate_0503 :
    treeCertificate goodLookup goodTreeTop_0503 := by
  simpa [goodTreeTop_0503] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23758)
      goodTreeChunkCertificate_508 goodTreeChunkCertificate_509)

theorem goodTreeTopCertificate_0504 :
    treeCertificate goodLookup goodTreeTop_0504 := by
  simpa [goodTreeTop_0504] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23911)
      goodTreeChunkCertificate_511 goodTreeChunkCertificate_512)

theorem goodTreeTopCertificate_0505 :
    treeCertificate goodLookup goodTreeTop_0505 := by
  simpa [goodTreeTop_0505] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23860)
      goodTreeChunkCertificate_510 goodTreeTopCertificate_0504)

theorem goodTreeTopCertificate_0506 :
    treeCertificate goodLookup goodTreeTop_0506 := by
  simpa [goodTreeTop_0506] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23802)
      goodTreeTopCertificate_0503 goodTreeTopCertificate_0505)

theorem goodTreeTopCertificate_0507 :
    treeCertificate goodLookup goodTreeTop_0507 := by
  simpa [goodTreeTop_0507] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23721)
      goodTreeTopCertificate_0502 goodTreeTopCertificate_0506)

theorem goodTreeTopCertificate_0508 :
    treeCertificate goodLookup goodTreeTop_0508 := by
  simpa [goodTreeTop_0508] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23488)
      goodTreeTopCertificate_0498 goodTreeTopCertificate_0507)

theorem goodTreeTopCertificate_0509 :
    treeCertificate goodLookup goodTreeTop_0509 := by
  simpa [goodTreeTop_0509] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23022)
      goodTreeTopCertificate_0489 goodTreeTopCertificate_0508)

theorem goodTreeTopCertificate_0510 :
    treeCertificate goodLookup goodTreeTop_0510 := by
  simpa [goodTreeTop_0510] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23991)
      goodTreeChunkCertificate_513 goodTreeChunkCertificate_514)

theorem goodTreeTopCertificate_0511 :
    treeCertificate goodLookup goodTreeTop_0511 := by
  simpa [goodTreeTop_0511] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24140)
      goodTreeChunkCertificate_516 goodTreeChunkCertificate_517)

theorem goodTreeTopCertificate_0512 :
    treeCertificate goodLookup goodTreeTop_0512 := by
  simpa [goodTreeTop_0512] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24087)
      goodTreeChunkCertificate_515 goodTreeTopCertificate_0511)

theorem goodTreeTopCertificate_0513 :
    treeCertificate goodLookup goodTreeTop_0513 := by
  simpa [goodTreeTop_0513] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24035)
      goodTreeTopCertificate_0510 goodTreeTopCertificate_0512)

theorem goodTreeTopCertificate_0514 :
    treeCertificate goodLookup goodTreeTop_0514 := by
  simpa [goodTreeTop_0514] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24223)
      goodTreeChunkCertificate_518 goodTreeChunkCertificate_519)

theorem goodTreeTopCertificate_0515 :
    treeCertificate goodLookup goodTreeTop_0515 := by
  simpa [goodTreeTop_0515] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24373)
      goodTreeChunkCertificate_521 goodTreeChunkCertificate_522)

theorem goodTreeTopCertificate_0516 :
    treeCertificate goodLookup goodTreeTop_0516 := by
  simpa [goodTreeTop_0516] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24306)
      goodTreeChunkCertificate_520 goodTreeTopCertificate_0515)

theorem goodTreeTopCertificate_0517 :
    treeCertificate goodLookup goodTreeTop_0517 := by
  simpa [goodTreeTop_0517] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24263)
      goodTreeTopCertificate_0514 goodTreeTopCertificate_0516)

theorem goodTreeTopCertificate_0518 :
    treeCertificate goodLookup goodTreeTop_0518 := by
  simpa [goodTreeTop_0518] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24187)
      goodTreeTopCertificate_0513 goodTreeTopCertificate_0517)

theorem goodTreeTopCertificate_0519 :
    treeCertificate goodLookup goodTreeTop_0519 := by
  simpa [goodTreeTop_0519] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24472)
      goodTreeChunkCertificate_523 goodTreeChunkCertificate_524)

theorem goodTreeTopCertificate_0520 :
    treeCertificate goodLookup goodTreeTop_0520 := by
  simpa [goodTreeTop_0520] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24632)
      goodTreeChunkCertificate_526 goodTreeChunkCertificate_527)

theorem goodTreeTopCertificate_0521 :
    treeCertificate goodLookup goodTreeTop_0521 := by
  simpa [goodTreeTop_0521] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24581)
      goodTreeChunkCertificate_525 goodTreeTopCertificate_0520)

theorem goodTreeTopCertificate_0522 :
    treeCertificate goodLookup goodTreeTop_0522 := by
  simpa [goodTreeTop_0522] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24517)
      goodTreeTopCertificate_0519 goodTreeTopCertificate_0521)

theorem goodTreeTopCertificate_0523 :
    treeCertificate goodLookup goodTreeTop_0523 := by
  simpa [goodTreeTop_0523] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24729)
      goodTreeChunkCertificate_528 goodTreeChunkCertificate_529)

theorem goodTreeTopCertificate_0524 :
    treeCertificate goodLookup goodTreeTop_0524 := by
  simpa [goodTreeTop_0524] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24891)
      goodTreeChunkCertificate_531 goodTreeChunkCertificate_532)

theorem goodTreeTopCertificate_0525 :
    treeCertificate goodLookup goodTreeTop_0525 := by
  simpa [goodTreeTop_0525] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24841)
      goodTreeChunkCertificate_530 goodTreeTopCertificate_0524)

theorem goodTreeTopCertificate_0526 :
    treeCertificate goodLookup goodTreeTop_0526 := by
  simpa [goodTreeTop_0526] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24775)
      goodTreeTopCertificate_0523 goodTreeTopCertificate_0525)

theorem goodTreeTopCertificate_0527 :
    treeCertificate goodLookup goodTreeTop_0527 := by
  simpa [goodTreeTop_0527] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24677)
      goodTreeTopCertificate_0522 goodTreeTopCertificate_0526)

theorem goodTreeTopCertificate_0528 :
    treeCertificate goodLookup goodTreeTop_0528 := by
  simpa [goodTreeTop_0528] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24421)
      goodTreeTopCertificate_0518 goodTreeTopCertificate_0527)

theorem goodTreeTopCertificate_0529 :
    treeCertificate goodLookup goodTreeTop_0529 := by
  simpa [goodTreeTop_0529] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24987)
      goodTreeChunkCertificate_533 goodTreeChunkCertificate_534)

theorem goodTreeTopCertificate_0530 :
    treeCertificate goodLookup goodTreeTop_0530 := by
  simpa [goodTreeTop_0530] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25201)
      goodTreeChunkCertificate_536 goodTreeChunkCertificate_537)

theorem goodTreeTopCertificate_0531 :
    treeCertificate goodLookup goodTreeTop_0531 := by
  simpa [goodTreeTop_0531] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25129)
      goodTreeChunkCertificate_535 goodTreeTopCertificate_0530)

theorem goodTreeTopCertificate_0532 :
    treeCertificate goodLookup goodTreeTop_0532 := by
  simpa [goodTreeTop_0532] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25061)
      goodTreeTopCertificate_0529 goodTreeTopCertificate_0531)

theorem goodTreeTopCertificate_0533 :
    treeCertificate goodLookup goodTreeTop_0533 := by
  simpa [goodTreeTop_0533] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25366)
      goodTreeChunkCertificate_538 goodTreeChunkCertificate_539)

theorem goodTreeTopCertificate_0534 :
    treeCertificate goodLookup goodTreeTop_0534 := by
  simpa [goodTreeTop_0534] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25605)
      goodTreeChunkCertificate_541 goodTreeChunkCertificate_542)

theorem goodTreeTopCertificate_0535 :
    treeCertificate goodLookup goodTreeTop_0535 := by
  simpa [goodTreeTop_0535] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25535)
      goodTreeChunkCertificate_540 goodTreeTopCertificate_0534)

theorem goodTreeTopCertificate_0536 :
    treeCertificate goodLookup goodTreeTop_0536 := by
  simpa [goodTreeTop_0536] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25438)
      goodTreeTopCertificate_0533 goodTreeTopCertificate_0535)

theorem goodTreeTopCertificate_0537 :
    treeCertificate goodLookup goodTreeTop_0537 := by
  simpa [goodTreeTop_0537] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25298)
      goodTreeTopCertificate_0532 goodTreeTopCertificate_0536)

theorem goodTreeTopCertificate_0538 :
    treeCertificate goodLookup goodTreeTop_0538 := by
  simpa [goodTreeTop_0538] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25772)
      goodTreeChunkCertificate_543 goodTreeChunkCertificate_544)

theorem goodTreeTopCertificate_0539 :
    treeCertificate goodLookup goodTreeTop_0539 := by
  simpa [goodTreeTop_0539] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26011)
      goodTreeChunkCertificate_546 goodTreeChunkCertificate_547)

theorem goodTreeTopCertificate_0540 :
    treeCertificate goodLookup goodTreeTop_0540 := by
  simpa [goodTreeTop_0540] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25916)
      goodTreeChunkCertificate_545 goodTreeTopCertificate_0539)

theorem goodTreeTopCertificate_0541 :
    treeCertificate goodLookup goodTreeTop_0541 := by
  simpa [goodTreeTop_0541] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25842)
      goodTreeTopCertificate_0538 goodTreeTopCertificate_0540)

theorem goodTreeTopCertificate_0542 :
    treeCertificate goodLookup goodTreeTop_0542 := by
  simpa [goodTreeTop_0542] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26159)
      goodTreeChunkCertificate_548 goodTreeChunkCertificate_549)

theorem goodTreeTopCertificate_0543 :
    treeCertificate goodLookup goodTreeTop_0543 := by
  simpa [goodTreeTop_0543] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26310)
      goodTreeChunkCertificate_551 goodTreeChunkCertificate_552)

theorem goodTreeTopCertificate_0544 :
    treeCertificate goodLookup goodTreeTop_0544 := by
  simpa [goodTreeTop_0544] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26277)
      goodTreeChunkCertificate_550 goodTreeTopCertificate_0543)

theorem goodTreeTopCertificate_0545 :
    treeCertificate goodLookup goodTreeTop_0545 := by
  simpa [goodTreeTop_0545] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26231)
      goodTreeTopCertificate_0542 goodTreeTopCertificate_0544)

theorem goodTreeTopCertificate_0546 :
    treeCertificate goodLookup goodTreeTop_0546 := by
  simpa [goodTreeTop_0546] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26080)
      goodTreeTopCertificate_0541 goodTreeTopCertificate_0545)

theorem goodTreeTopCertificate_0547 :
    treeCertificate goodLookup goodTreeTop_0547 := by
  simpa [goodTreeTop_0547] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 25679)
      goodTreeTopCertificate_0537 goodTreeTopCertificate_0546)

theorem goodTreeTopCertificate_0548 :
    treeCertificate goodLookup goodTreeTop_0548 := by
  simpa [goodTreeTop_0548] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 24935)
      goodTreeTopCertificate_0528 goodTreeTopCertificate_0547)

theorem goodTreeTopCertificate_0549 :
    treeCertificate goodLookup goodTreeTop_0549 := by
  simpa [goodTreeTop_0549] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 23954)
      goodTreeTopCertificate_0509 goodTreeTopCertificate_0548)

theorem goodTreeTopCertificate_0550 :
    treeCertificate goodLookup goodTreeTop_0550 := by
  simpa [goodTreeTop_0550] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26405)
      goodTreeChunkCertificate_553 goodTreeChunkCertificate_554)

theorem goodTreeTopCertificate_0551 :
    treeCertificate goodLookup goodTreeTop_0551 := by
  simpa [goodTreeTop_0551] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26541)
      goodTreeChunkCertificate_556 goodTreeChunkCertificate_557)

theorem goodTreeTopCertificate_0552 :
    treeCertificate goodLookup goodTreeTop_0552 := by
  simpa [goodTreeTop_0552] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26508)
      goodTreeChunkCertificate_555 goodTreeTopCertificate_0551)

theorem goodTreeTopCertificate_0553 :
    treeCertificate goodLookup goodTreeTop_0553 := by
  simpa [goodTreeTop_0553] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26457)
      goodTreeTopCertificate_0550 goodTreeTopCertificate_0552)

theorem goodTreeTopCertificate_0554 :
    treeCertificate goodLookup goodTreeTop_0554 := by
  simpa [goodTreeTop_0554] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26636)
      goodTreeChunkCertificate_558 goodTreeChunkCertificate_559)

theorem goodTreeTopCertificate_0555 :
    treeCertificate goodLookup goodTreeTop_0555 := by
  simpa [goodTreeTop_0555] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26796)
      goodTreeChunkCertificate_561 goodTreeChunkCertificate_562)

theorem goodTreeTopCertificate_0556 :
    treeCertificate goodLookup goodTreeTop_0556 := by
  simpa [goodTreeTop_0556] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26738)
      goodTreeChunkCertificate_560 goodTreeTopCertificate_0555)

theorem goodTreeTopCertificate_0557 :
    treeCertificate goodLookup goodTreeTop_0557 := by
  simpa [goodTreeTop_0557] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26694)
      goodTreeTopCertificate_0554 goodTreeTopCertificate_0556)

theorem goodTreeTopCertificate_0558 :
    treeCertificate goodLookup goodTreeTop_0558 := by
  simpa [goodTreeTop_0558] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26586)
      goodTreeTopCertificate_0553 goodTreeTopCertificate_0557)

theorem goodTreeTopCertificate_0559 :
    treeCertificate goodLookup goodTreeTop_0559 := by
  simpa [goodTreeTop_0559] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26883)
      goodTreeChunkCertificate_563 goodTreeChunkCertificate_564)

theorem goodTreeTopCertificate_0560 :
    treeCertificate goodLookup goodTreeTop_0560 := by
  simpa [goodTreeTop_0560] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27045)
      goodTreeChunkCertificate_566 goodTreeChunkCertificate_567)

theorem goodTreeTopCertificate_0561 :
    treeCertificate goodLookup goodTreeTop_0561 := by
  simpa [goodTreeTop_0561] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26988)
      goodTreeChunkCertificate_565 goodTreeTopCertificate_0560)

theorem goodTreeTopCertificate_0562 :
    treeCertificate goodLookup goodTreeTop_0562 := by
  simpa [goodTreeTop_0562] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26944)
      goodTreeTopCertificate_0559 goodTreeTopCertificate_0561)

theorem goodTreeTopCertificate_0563 :
    treeCertificate goodLookup goodTreeTop_0563 := by
  simpa [goodTreeTop_0563] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27131)
      goodTreeChunkCertificate_568 goodTreeChunkCertificate_569)

theorem goodTreeTopCertificate_0564 :
    treeCertificate goodLookup goodTreeTop_0564 := by
  simpa [goodTreeTop_0564] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27291)
      goodTreeChunkCertificate_571 goodTreeChunkCertificate_572)

theorem goodTreeTopCertificate_0565 :
    treeCertificate goodLookup goodTreeTop_0565 := by
  simpa [goodTreeTop_0565] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27244)
      goodTreeChunkCertificate_570 goodTreeTopCertificate_0564)

theorem goodTreeTopCertificate_0566 :
    treeCertificate goodLookup goodTreeTop_0566 := by
  simpa [goodTreeTop_0566] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27192)
      goodTreeTopCertificate_0563 goodTreeTopCertificate_0565)

theorem goodTreeTopCertificate_0567 :
    treeCertificate goodLookup goodTreeTop_0567 := by
  simpa [goodTreeTop_0567] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27089)
      goodTreeTopCertificate_0562 goodTreeTopCertificate_0566)

theorem goodTreeTopCertificate_0568 :
    treeCertificate goodLookup goodTreeTop_0568 := by
  simpa [goodTreeTop_0568] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26834)
      goodTreeTopCertificate_0558 goodTreeTopCertificate_0567)

theorem goodTreeTopCertificate_0569 :
    treeCertificate goodLookup goodTreeTop_0569 := by
  simpa [goodTreeTop_0569] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27395)
      goodTreeChunkCertificate_573 goodTreeChunkCertificate_574)

theorem goodTreeTopCertificate_0570 :
    treeCertificate goodLookup goodTreeTop_0570 := by
  simpa [goodTreeTop_0570] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27540)
      goodTreeChunkCertificate_576 goodTreeChunkCertificate_577)

theorem goodTreeTopCertificate_0571 :
    treeCertificate goodLookup goodTreeTop_0571 := by
  simpa [goodTreeTop_0571] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27498)
      goodTreeChunkCertificate_575 goodTreeTopCertificate_0570)

theorem goodTreeTopCertificate_0572 :
    treeCertificate goodLookup goodTreeTop_0572 := by
  simpa [goodTreeTop_0572] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27444)
      goodTreeTopCertificate_0569 goodTreeTopCertificate_0571)

theorem goodTreeTopCertificate_0573 :
    treeCertificate goodLookup goodTreeTop_0573 := by
  simpa [goodTreeTop_0573] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27649)
      goodTreeChunkCertificate_578 goodTreeChunkCertificate_579)

theorem goodTreeTopCertificate_0574 :
    treeCertificate goodLookup goodTreeTop_0574 := by
  simpa [goodTreeTop_0574] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27794)
      goodTreeChunkCertificate_581 goodTreeChunkCertificate_582)

theorem goodTreeTopCertificate_0575 :
    treeCertificate goodLookup goodTreeTop_0575 := by
  simpa [goodTreeTop_0575] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27750)
      goodTreeChunkCertificate_580 goodTreeTopCertificate_0574)

theorem goodTreeTopCertificate_0576 :
    treeCertificate goodLookup goodTreeTop_0576 := by
  simpa [goodTreeTop_0576] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27693)
      goodTreeTopCertificate_0573 goodTreeTopCertificate_0575)

theorem goodTreeTopCertificate_0577 :
    treeCertificate goodLookup goodTreeTop_0577 := by
  simpa [goodTreeTop_0577] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27585)
      goodTreeTopCertificate_0572 goodTreeTopCertificate_0576)

theorem goodTreeTopCertificate_0578 :
    treeCertificate goodLookup goodTreeTop_0578 := by
  simpa [goodTreeTop_0578] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27890)
      goodTreeChunkCertificate_583 goodTreeChunkCertificate_584)

theorem goodTreeTopCertificate_0579 :
    treeCertificate goodLookup goodTreeTop_0579 := by
  simpa [goodTreeTop_0579] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28006)
      goodTreeChunkCertificate_586 goodTreeChunkCertificate_587)

theorem goodTreeTopCertificate_0580 :
    treeCertificate goodLookup goodTreeTop_0580 := by
  simpa [goodTreeTop_0580] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27967)
      goodTreeChunkCertificate_585 goodTreeTopCertificate_0579)

theorem goodTreeTopCertificate_0581 :
    treeCertificate goodLookup goodTreeTop_0581 := by
  simpa [goodTreeTop_0581] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27923)
      goodTreeTopCertificate_0578 goodTreeTopCertificate_0580)

theorem goodTreeTopCertificate_0582 :
    treeCertificate goodLookup goodTreeTop_0582 := by
  simpa [goodTreeTop_0582] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28091)
      goodTreeChunkCertificate_588 goodTreeChunkCertificate_589)

theorem goodTreeTopCertificate_0583 :
    treeCertificate goodLookup goodTreeTop_0583 := by
  simpa [goodTreeTop_0583] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28215)
      goodTreeChunkCertificate_591 goodTreeChunkCertificate_592)

theorem goodTreeTopCertificate_0584 :
    treeCertificate goodLookup goodTreeTop_0584 := by
  simpa [goodTreeTop_0584] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28169)
      goodTreeChunkCertificate_590 goodTreeTopCertificate_0583)

theorem goodTreeTopCertificate_0585 :
    treeCertificate goodLookup goodTreeTop_0585 := by
  simpa [goodTreeTop_0585] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28137)
      goodTreeTopCertificate_0582 goodTreeTopCertificate_0584)

theorem goodTreeTopCertificate_0586 :
    treeCertificate goodLookup goodTreeTop_0586 := by
  simpa [goodTreeTop_0586] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28045)
      goodTreeTopCertificate_0581 goodTreeTopCertificate_0585)

theorem goodTreeTopCertificate_0587 :
    treeCertificate goodLookup goodTreeTop_0587 := by
  simpa [goodTreeTop_0587] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27837)
      goodTreeTopCertificate_0577 goodTreeTopCertificate_0586)

theorem goodTreeTopCertificate_0588 :
    treeCertificate goodLookup goodTreeTop_0588 := by
  simpa [goodTreeTop_0588] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 27336)
      goodTreeTopCertificate_0568 goodTreeTopCertificate_0587)

theorem goodTreeTopCertificate_0589 :
    treeCertificate goodLookup goodTreeTop_0589 := by
  simpa [goodTreeTop_0589] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28292)
      goodTreeChunkCertificate_593 goodTreeChunkCertificate_594)

theorem goodTreeTopCertificate_0590 :
    treeCertificate goodLookup goodTreeTop_0590 := by
  simpa [goodTreeTop_0590] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28427)
      goodTreeChunkCertificate_596 goodTreeChunkCertificate_597)

theorem goodTreeTopCertificate_0591 :
    treeCertificate goodLookup goodTreeTop_0591 := by
  simpa [goodTreeTop_0591] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28385)
      goodTreeChunkCertificate_595 goodTreeTopCertificate_0590)

theorem goodTreeTopCertificate_0592 :
    treeCertificate goodLookup goodTreeTop_0592 := by
  simpa [goodTreeTop_0592] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28346)
      goodTreeTopCertificate_0589 goodTreeTopCertificate_0591)

theorem goodTreeTopCertificate_0593 :
    treeCertificate goodLookup goodTreeTop_0593 := by
  simpa [goodTreeTop_0593] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28512)
      goodTreeChunkCertificate_598 goodTreeChunkCertificate_599)

theorem goodTreeTopCertificate_0594 :
    treeCertificate goodLookup goodTreeTop_0594 := by
  simpa [goodTreeTop_0594] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28637)
      goodTreeChunkCertificate_601 goodTreeChunkCertificate_602)

theorem goodTreeTopCertificate_0595 :
    treeCertificate goodLookup goodTreeTop_0595 := by
  simpa [goodTreeTop_0595] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28599)
      goodTreeChunkCertificate_600 goodTreeTopCertificate_0594)

theorem goodTreeTopCertificate_0596 :
    treeCertificate goodLookup goodTreeTop_0596 := by
  simpa [goodTreeTop_0596] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28553)
      goodTreeTopCertificate_0593 goodTreeTopCertificate_0595)

theorem goodTreeTopCertificate_0597 :
    treeCertificate goodLookup goodTreeTop_0597 := by
  simpa [goodTreeTop_0597] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28469)
      goodTreeTopCertificate_0592 goodTreeTopCertificate_0596)

theorem goodTreeTopCertificate_0598 :
    treeCertificate goodLookup goodTreeTop_0598 := by
  simpa [goodTreeTop_0598] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28720)
      goodTreeChunkCertificate_603 goodTreeChunkCertificate_604)

theorem goodTreeTopCertificate_0599 :
    treeCertificate goodLookup goodTreeTop_0599 := by
  simpa [goodTreeTop_0599] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28842)
      goodTreeChunkCertificate_606 goodTreeChunkCertificate_607)

theorem goodTreeTopCertificate_0600 :
    treeCertificate goodLookup goodTreeTop_0600 := by
  simpa [goodTreeTop_0600] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28801)
      goodTreeChunkCertificate_605 goodTreeTopCertificate_0599)

theorem goodTreeTopCertificate_0601 :
    treeCertificate goodLookup goodTreeTop_0601 := by
  simpa [goodTreeTop_0601] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28755)
      goodTreeTopCertificate_0598 goodTreeTopCertificate_0600)

theorem goodTreeTopCertificate_0602 :
    treeCertificate goodLookup goodTreeTop_0602 := by
  simpa [goodTreeTop_0602] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28930)
      goodTreeChunkCertificate_608 goodTreeChunkCertificate_609)

theorem goodTreeTopCertificate_0603 :
    treeCertificate goodLookup goodTreeTop_0603 := by
  simpa [goodTreeTop_0603] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29050)
      goodTreeChunkCertificate_611 goodTreeChunkCertificate_612)

theorem goodTreeTopCertificate_0604 :
    treeCertificate goodLookup goodTreeTop_0604 := by
  simpa [goodTreeTop_0604] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29000)
      goodTreeChunkCertificate_610 goodTreeTopCertificate_0603)

theorem goodTreeTopCertificate_0605 :
    treeCertificate goodLookup goodTreeTop_0605 := by
  simpa [goodTreeTop_0605] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28963)
      goodTreeTopCertificate_0602 goodTreeTopCertificate_0604)

theorem goodTreeTopCertificate_0606 :
    treeCertificate goodLookup goodTreeTop_0606 := by
  simpa [goodTreeTop_0606] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28883)
      goodTreeTopCertificate_0601 goodTreeTopCertificate_0605)

theorem goodTreeTopCertificate_0607 :
    treeCertificate goodLookup goodTreeTop_0607 := by
  simpa [goodTreeTop_0607] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28683)
      goodTreeTopCertificate_0597 goodTreeTopCertificate_0606)

theorem goodTreeTopCertificate_0608 :
    treeCertificate goodLookup goodTreeTop_0608 := by
  simpa [goodTreeTop_0608] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29129)
      goodTreeChunkCertificate_613 goodTreeChunkCertificate_614)

theorem goodTreeTopCertificate_0609 :
    treeCertificate goodLookup goodTreeTop_0609 := by
  simpa [goodTreeTop_0609] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29249)
      goodTreeChunkCertificate_616 goodTreeChunkCertificate_617)

theorem goodTreeTopCertificate_0610 :
    treeCertificate goodLookup goodTreeTop_0610 := by
  simpa [goodTreeTop_0610] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29206)
      goodTreeChunkCertificate_615 goodTreeTopCertificate_0609)

theorem goodTreeTopCertificate_0611 :
    treeCertificate goodLookup goodTreeTop_0611 := by
  simpa [goodTreeTop_0611] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29173)
      goodTreeTopCertificate_0608 goodTreeTopCertificate_0610)

theorem goodTreeTopCertificate_0612 :
    treeCertificate goodLookup goodTreeTop_0612 := by
  simpa [goodTreeTop_0612] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29331)
      goodTreeChunkCertificate_618 goodTreeChunkCertificate_619)

theorem goodTreeTopCertificate_0613 :
    treeCertificate goodLookup goodTreeTop_0613 := by
  simpa [goodTreeTop_0613] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29450)
      goodTreeChunkCertificate_621 goodTreeChunkCertificate_622)

theorem goodTreeTopCertificate_0614 :
    treeCertificate goodLookup goodTreeTop_0614 := by
  simpa [goodTreeTop_0614] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29417)
      goodTreeChunkCertificate_620 goodTreeTopCertificate_0613)

theorem goodTreeTopCertificate_0615 :
    treeCertificate goodLookup goodTreeTop_0615 := by
  simpa [goodTreeTop_0615] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29375)
      goodTreeTopCertificate_0612 goodTreeTopCertificate_0614)

theorem goodTreeTopCertificate_0616 :
    treeCertificate goodLookup goodTreeTop_0616 := by
  simpa [goodTreeTop_0616] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29296)
      goodTreeTopCertificate_0611 goodTreeTopCertificate_0615)

theorem goodTreeTopCertificate_0617 :
    treeCertificate goodLookup goodTreeTop_0617 := by
  simpa [goodTreeTop_0617] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29575)
      goodTreeChunkCertificate_623 goodTreeChunkCertificate_624)

theorem goodTreeTopCertificate_0618 :
    treeCertificate goodLookup goodTreeTop_0618 := by
  simpa [goodTreeTop_0618] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29797)
      goodTreeChunkCertificate_626 goodTreeChunkCertificate_627)

theorem goodTreeTopCertificate_0619 :
    treeCertificate goodLookup goodTreeTop_0619 := by
  simpa [goodTreeTop_0619] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29708)
      goodTreeChunkCertificate_625 goodTreeTopCertificate_0618)

theorem goodTreeTopCertificate_0620 :
    treeCertificate goodLookup goodTreeTop_0620 := by
  simpa [goodTreeTop_0620] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29643)
      goodTreeTopCertificate_0617 goodTreeTopCertificate_0619)

theorem goodTreeTopCertificate_0621 :
    treeCertificate goodLookup goodTreeTop_0621 := by
  simpa [goodTreeTop_0621] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29936)
      goodTreeChunkCertificate_628 goodTreeChunkCertificate_629)

theorem goodTreeTopCertificate_0622 :
    treeCertificate goodLookup goodTreeTop_0622 := by
  simpa [goodTreeTop_0622] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 30164)
      goodTreeChunkCertificate_631 goodTreeChunkCertificate_632)

theorem goodTreeTopCertificate_0623 :
    treeCertificate goodLookup goodTreeTop_0623 := by
  simpa [goodTreeTop_0623] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 30090)
      goodTreeChunkCertificate_630 goodTreeTopCertificate_0622)

theorem goodTreeTopCertificate_0624 :
    treeCertificate goodLookup goodTreeTop_0624 := by
  simpa [goodTreeTop_0624] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 30021)
      goodTreeTopCertificate_0621 goodTreeTopCertificate_0623)

theorem goodTreeTopCertificate_0625 :
    treeCertificate goodLookup goodTreeTop_0625 := by
  simpa [goodTreeTop_0625] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29869)
      goodTreeTopCertificate_0620 goodTreeTopCertificate_0624)

theorem goodTreeTopCertificate_0626 :
    treeCertificate goodLookup goodTreeTop_0626 := by
  simpa [goodTreeTop_0626] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29492)
      goodTreeTopCertificate_0616 goodTreeTopCertificate_0625)

theorem goodTreeTopCertificate_0627 :
    treeCertificate goodLookup goodTreeTop_0627 := by
  simpa [goodTreeTop_0627] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 29085)
      goodTreeTopCertificate_0607 goodTreeTopCertificate_0626)

theorem goodTreeTopCertificate_0628 :
    treeCertificate goodLookup goodTreeTop_0628 := by
  simpa [goodTreeTop_0628] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 28258)
      goodTreeTopCertificate_0588 goodTreeTopCertificate_0627)

theorem goodTreeTopCertificate_0629 :
    treeCertificate goodLookup goodTreeTop_0629 := by
  simpa [goodTreeTop_0629] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 26361)
      goodTreeTopCertificate_0549 goodTreeTopCertificate_0628)

theorem goodTreeTopCertificate_0630 :
    treeCertificate goodLookup goodTreeTop_0630 := by
  simpa [goodTreeTop_0630] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 21772)
      goodTreeTopCertificate_0471 goodTreeTopCertificate_0629)

theorem goodTreeTopCertificate_0631 :
    treeCertificate goodLookup goodTreeTop_0631 := by
  simpa [goodTreeTop_0631] using
    (treeCertificate_branch (lookup := goodLookup)
      (pivot := 15260)
      goodTreeTopCertificate_0314 goodTreeTopCertificate_0630)

theorem goodLookupTreeCertificate :
    treeCertificate goodLookup goodLookupTree := by
  simpa [goodLookupTree] using goodTreeTopCertificate_0631

theorem goodLookupCertificate : GoodLookupCertificate goodLookup := by
  exact goodLookupCertificate_of_treeCertificate goodLookupTree (fun _ => rfl)
    goodLookupTreeCertificate

theorem all_literal_good_leaves_found {key : ℕ} {row : GoodRow}
    (hmem : LeafPresent goodLookupTree key row) :
    goodLookup key = some row :=
  treeCertificate_self_lookup goodLookup goodLookupTree
    goodLookupTreeCertificate hmem

end RauzyN4.R148GoodLookupDataCertificate
