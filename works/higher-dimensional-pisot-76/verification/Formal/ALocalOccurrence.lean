import ATopology

/-! Local occurrence in the full legal hull.  Legality of one finite window
suffices. No global decomposition of the tiling is chosen. -/

noncomputable section
open Set
namespace Aperiodic76

/-- Every last-level tile of this translated supertile belongs to the patch. -/
def CompleteSupertile (r : Rule) (T : Patch) (m : Label) (n : ℕ) (b : P) : Prop :=
  ∀ {i d}, Path r m n i d → (i, b + d) ∈ T

theorem CompleteSupertile.descend {r : Rule} {T : Patch} {m i : Label}
    {k n : ℕ} {b u : P} (hc : CompleteSupertile r T m (k+n) b)
    (hu : Path r m k i u) :
    CompleteSupertile r T i n (b + inflate r n u) := by
  intro j d hd
  rw [add_assoc]
  exact hc (hu.append hd)

/-- Every point of a legal tiling belongs to a complete level-`n` supertile
in that same tiling. The offset `z` records its position in the unexpanded
support, so it still controls both coordinates after anisotropic rescaling. -/
theorem Input.realize_at (S : Input) {T : Patch} (hT : Legal S.toRule T)
    (n : ℕ) (w : P) :
    ∃ m b z, z ∈ S.K m ∧ w = b + inflate S.toRule n z ∧
      CompleteSupertile S.toRule T m n b := by
  obtain ⟨C, _, hb⟩ := S.bound
  obtain ⟨R, hr⟩ := S.inflated_radius n
  obtain ⟨a, ha, ha'⟩ := hT.cover w
  let F := {d ∈ T | ‖d.2 - w‖ ≤ (R + R) + C}
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr _ _ ha')
  have haF : a ∈ F := by
    refine ⟨ha, ?_⟩
    rw [norm_sub_rev]
    linarith [hb _ _ ha']
  obtain ⟨p, k, t, ht⟩ := S.occurs_deep
    (hT.language F (S.finite_patch hT _ _) (fun _ h => h.1)) n
  obtain ⟨m, u, v, hu, hv, he⟩ := (ht a haF).split
  let b := t + inflate S.toRule n u
  obtain ⟨z, hz, hz'⟩ := S.path_pull hv ha'
  have hw : w = b + inflate S.toRule n z := by
    rw [hz', show v = a.2 - t - inflate S.toRule n u by
      rw [he, add_sub_cancel_left]]
    unfold b
    abel
  refine ⟨m, b, z, hz, hw, ?_⟩
  intro i d hd
  obtain ⟨x, hx⟩ := S.inside i
  let y := b + d + x
  obtain ⟨c, hc, hcy⟩ := hT.cover y
  obtain ⟨q, hq, hq'⟩ := S.path_pull hd (interior_subset hx)
  have hcF : c ∈ F := by
    refine ⟨hc, ?_⟩
    have heq : c.2 - w = (inflate S.toRule n q - inflate S.toRule n z) - (y - c.2) := by
      rw [hq', hw]
      unfold y
      abel
    rw [heq]
    exact norm_sub_le_of_le (norm_sub_le_of_le (hr _ _ hq) (hr _ _ hz)) (hb _ _ hcy)
  have hy : y - t - (inflate S.toRule n u + d) ∈ interior (S.K i) := by
    rw [show y - t - (inflate S.toRule n u + d) = x by unfold y b; abel]
    exact hx
  obtain ⟨hi, he'⟩ := S.levels (hu.append hd) (ht c hcF) hy (by simpa using hcy)
  have eq : (i, b + d) = c := Prod.ext hi (by
    change b + d = c.2
    rw [← sub_add_cancel c.2 t, ← he']
    unfold b
    abel)
  rwa [eq]

/-- An ordinary Framework input with the specified underlying rule.
This form lets lemmas about actual paths and supports use the identical rule. -/
def HasInput (r : Rule) : Prop := ∃ S : Input, S.toRule = r

namespace HasInput
variable {r : Rule} {T : Patch} {m i : Label} {n : ℕ} {u x : P}

theorem realize_at (h : HasInput r) (hT : Legal r T) (n : ℕ) (w : P) :
    ∃ m b z, z ∈ r.K m ∧ w = b + inflate r n z ∧ CompleteSupertile r T m n b := by
  obtain ⟨S, rfl⟩ := h
  exact S.realize_at hT n w

theorem path_pull (h : HasInput r) (hu : Path r m n i u) (hx : x ∈ r.K i) :
    ∃ y ∈ r.K m, inflate r n y = u + x := by
  obtain ⟨S, rfl⟩ := h
  exact S.path_pull hu hx

theorem descendant (h : HasInput r) (n : ℕ) (hx : x ∈ r.K m) :
    ∃ i d, Path r m n i d ∧ inflate r n x - d ∈ r.K i := by
  obtain ⟨S, rfl⟩ := h
  exact S.descendant n hx

theorem forced (h : HasInput r) (hT : Legal r T) {a b : Tile}
    (ha : a ∈ T) (hb : b ∈ T) (hx : x - a.2 ∈ interior (r.K a.1))
    (hy : x - b.2 ∈ r.K b.1) : a = b := by
  obtain ⟨S, rfl⟩ := h
  exact S.forced hT ha hb hx hy

end HasInput
end Aperiodic76

#print axioms Aperiodic76.Input.realize_at
#print axioms Aperiodic76.HasInput.realize_at
