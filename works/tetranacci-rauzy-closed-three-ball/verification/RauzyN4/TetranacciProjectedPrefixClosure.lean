import RauzyN4.TetranacciPrefixAddresses
import RauzyN4.NoOverlap

/-! Identify the literal projected prefixes of the substitution fixed point with
the tile in both the ambient four-coordinate representation and its plane. -/
noncomputable section
open Set Filter Topology

namespace RauzyN4.TetranacciFixedWord

def projectedPrefix (n : ℕ) : stablePlane :=
  ⟨P (latticeVec (abel (wordPrefix n))), total_P _⟩

theorem projectedPrefix_mem_originalTile (n : ℕ) :
    (projectedPrefix n : R4) ∈ originalTile := by
  obtain ⟨d, hd, hz, he⟩ := block_prefix_address n n (length_lt_block n)
  rw [block_take_eq_wordPrefix n n (length_lt_block n).le] at he
  exact ⟨d, hd, (finite_word_original hz).trans (congrArg (fun z => P (latticeVec z)) he.symm)⟩

/-- Equation (1.1) in the paper's three-dimensional projection space. -/
theorem closure_projectedPrefixes_eq_planeTile :
    closure (range projectedPrefix) = planeTranslate 0 := by
  apply Subset.antisymm
  · apply closure_minimal _ (planeTranslate_isClosed 0)
    rintro x ⟨n, rfl⟩
    simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using projectedPrefix_mem_originalTile n
  · intro x hx
    have ha : (x : R4) ∈ originalTile := by
      simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hx
    obtain ⟨d, hd, he⟩ := ha
    let q (n : ℕ) := projectedPrefix (wordValue n d)
    have hq (n : ℕ) : (q n : R4) = originalPartial d n := by
      obtain ⟨hb, hp⟩ := admissible_prefix_in_block n d hd
      rw [block_take_eq_wordPrefix n (wordValue n d) hb.le] at hp
      change P (latticeVec (abel (wordPrefix (wordValue n d)))) = _
      rw [hp, projection_prefixCount]
    have ht : Tendsto q atTop (𝓝 x) := by
      apply tendsto_subtype_rng.mpr
      change Tendsto (fun n => ((q n : stablePlane) : R4)) atTop (𝓝 (x : R4))
      simpa only [hq, ← he] using partial_tendsto d
    exact mem_closure_of_tendsto ht (.of_forall fun n => ⟨wordValue n d, rfl⟩)

/-- The same closure taken directly in the four ambient coordinates. -/
theorem closure_projectedPrefixes_eq_originalTile :
    closure (range (fun n => P (latticeVec (abel (wordPrefix n))))) = originalTile := by
  apply Subset.antisymm
  · exact closure_minimal (by rintro x ⟨n, rfl⟩; exact projectedPrefix_mem_originalTile n)
      originalTile_isClosed
  · rintro x ⟨d, hd, rfl⟩
    apply mem_closure_of_tendsto (partial_tendsto d)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨hb, hp⟩ := admissible_prefix_in_block n d hd
    rw [block_take_eq_wordPrefix n (wordValue n d) hb.le] at hp
    exact ⟨wordValue n d, (congrArg (fun z => P (latticeVec z)) hp).trans (projection_prefixCount n d)⟩

end RauzyN4.TetranacciFixedWord
