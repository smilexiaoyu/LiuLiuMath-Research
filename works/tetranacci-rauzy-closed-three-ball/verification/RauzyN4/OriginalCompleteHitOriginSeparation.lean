import RauzyN4.OriginalCompleteHitOriginTable

noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
open Faces Faces.Finite
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem separatedOrigins_same {L M : Cells} (h : sameCells L M)
    (hM : separatedOrigins M) : separatedOrigins L := by
  intro c hc d hd j k hcd
  exact hM c ((same_mem h c).mp hc) d ((same_mem h d).mp hd) j k hcd

theorem separatedOrigins_shift (L : Cells) (hL : separatedOrigins L) (b : Z4) :
    separatedOrigins (shiftCells b L) := by
  intro c hc d hd j k hcd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  rw [child_shift,child_shift] at hcd
  have hi := Prod.mk.inj hcd
  have hh : child a j = child e k := Prod.ext hi.1 (add_left_cancel hi.2)
  rw [hL a ha e he j k hh]

/-- Even away from a selected point, two same-level original parents cannot
share an identical complete child. The joint is witnessed by that child. -/
theorem original_level_separated_origins (r : Fin 12) (n : ℕ) :
    separatedOrigins (level r n) := by
  intro c hc d hd j k hcd
  obtain ⟨y,hy⟩ := (placed_pathConnected (child c j)).nonempty
  have hyp : (joint [c,d]).Nonempty := by
    refine ⟨H y,H_mem_plane y,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he
    · rw [he]; exact child_point_in_parent c j hy
    · rw [he]; exact child_point_in_parent d k (hcd ▸ hy)
  obtain ⟨i,b,hi⟩ := all_level_cofaces r n [c,d] (by simp)
    (by intro e he; simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl; exact hc; exact hd) hyp
  have hs := separatedOrigins_same hi
    (separatedOrigins_shift _ (table_separated_origins i) b)
  exact hs c (by simp) d (by simp) j k hcd

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
