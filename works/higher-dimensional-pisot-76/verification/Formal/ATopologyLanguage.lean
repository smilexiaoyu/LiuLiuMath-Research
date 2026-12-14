/- Adapted independently from read-only planar-three-cubic 0977629191c0d639cada9054209cd03645e5d51d. Only four-label generic tiling topology; no spectral conclusion or coincidence is an input. -/
import AInputPaths
import Mathlib.Tactic.Linarith

/-! Realization of every supertile in every full legal tiling. In particular the
pointwise FLC assumption gives one finite list of bounded displacements for the
entire substitution language. -/
noncomputable section
open Set
namespace Aperiodic76
namespace Input
variable (S : Input) {T : Patch}

/-- The FLC assumption on a full tiling also bounds its number of placements
in any bounded window. -/
theorem finite_patch (hT : Legal S.toRule T) (x : P) (R : ℝ) :
    {a ∈ T | ‖a.2 - x‖ ≤ R}.Finite := by
  obtain ⟨d,hd,_⟩ := hT.cover x
  have hf := S.flc T hT (R + ‖x-d.2‖)
  refine (((finite_univ (α := Label)).prod hf).image
    (fun p : Tile => (p.1,p.2+d.2))).subset ?_
  rintro a ⟨ha,hr⟩
  refine ⟨(a.1,a.2-d.2),⟨mem_univ _,?_,d,hd,a,ha,rfl⟩,by simp⟩
  change ‖a.2-d.2‖ ≤ _
  simpa using norm_add_le_of_le hr (le_refl ‖x-d.2‖)

theorem inflated_radius (n : ℕ) :
    ∃ R : ℝ, ∀ i x, x ∈ S.K i → ‖inflate S.toRule n x‖ ≤ R := by
  obtain ⟨R,h⟩ := (isCompact_iUnion S.compact).exists_bound_of_continuousOn
    (inflate_continuous S.toRule n).continuousOn
  exact ⟨R,fun i x hx => h x (mem_iUnion.mpr ⟨i,hx⟩)⟩

/-- Legality can always be witnessed by a supertile of order at least N. -/
theorem occurs_deep {F : Patch} (hf : Occurs S.toRule F) (N : ℕ) :
    ∃ m k t, ∀ d ∈ F, Path S.toRule m (k+N) d.1 (d.2-t) := by
  obtain ⟨i,n,t,ht⟩ := hf
  obtain ⟨k,hk⟩ := S.primitive
  obtain ⟨x,hx⟩ := S.inside i
  obtain ⟨j,u,hu,_⟩ := S.descendant N (interior_subset hx)
  obtain ⟨v,hv⟩ := hk j i
  let a := inflate S.toRule k u + v
  refine ⟨i,k+n,t-inflate S.toRule n a,fun d hd => ?_⟩
  have h := (hu.append hv).append (ht d hd)
  rw [show N+k+n = k+n+N by omega] at h
  rw [show d.2 - (t-inflate S.toRule n a) = inflate S.toRule n a + (d.2-t) by abel]
  exact h

/-- At a given depth a whole supertile occurs inside any legal tiling.
A finite disk about one placement is realized at higher order. The order-n
component containing that placement is forced by coverage and separation. -/
theorem realize_some (hT : Legal S.toRule T) (n : ℕ) :
    ∃ m t, ∀ {i d}, Path S.toRule m n i d → (i,d+t) ∈ T := by
  obtain ⟨C,hC,hb⟩ := S.bound
  obtain ⟨R,hr⟩ := S.inflated_radius n
  obtain ⟨a,ha,ha'⟩ := hT.cover 0
  let F := {b ∈ T | ‖b.2 - a.2‖ ≤ (R+R)+(C+C)}
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr _ _ ha')
  have haF : a ∈ F := ⟨ha,by rw [sub_self,norm_zero]; linarith⟩
  obtain ⟨p,k,t,ht⟩ := S.occurs_deep
    (hT.language F (S.finite_patch hT _ _) (fun _ h => h.1)) n
  obtain ⟨m,u,v,hu,hv,he⟩ := (ht a haF).split
  let b := inflate S.toRule n u + t
  refine ⟨m,b,?_⟩
  intro i d hd
  obtain ⟨x,hx⟩ := S.inside i
  let y := d+b+x
  obtain ⟨c,hc,hcy⟩ := hT.cover y
  obtain ⟨w,hw,hw'⟩ := S.path_pull hd (interior_subset hx)
  obtain ⟨z,hz,hz'⟩ := S.path_pull hv ha'
  have hcF : c ∈ F := by
    refine ⟨hc,?_⟩
    have heq : c.2-a.2 = (inflate S.toRule n w - inflate S.toRule n z) +
        ((0-a.2) - (y-c.2)) := by
      rw [hw',hz',show v = (a.2-t) - inflate S.toRule n u from
        (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm))]
      unfold y b
      abel
    rw [heq]
    exact norm_add_le_of_le (norm_sub_le_of_le (hr _ _ hw) (hr _ _ hz))
      (norm_sub_le_of_le (hb _ _ ha') (hb _ _ hcy))
  have hy : y-t-(inflate S.toRule n u+d) ∈ interior (S.K i) := by
    rw [show y-t-(inflate S.toRule n u+d) = x by unfold y b; abel]
    exact hx
  obtain ⟨hi,he'⟩ := S.levels (hu.append hd) (ht c hcF) hy (by simpa using hcy)
  have eq : (i,d+b) = c := Prod.ext hi (by
    change d+b = c.2
    rw [← sub_add_cancel c.2 t, ← he']
    unfold b
    abel)
  rwa [eq]

theorem realize (hT : Legal S.toRule T) (m : Label) (n : ℕ) :
    ∃ t : P, ∀ {i d}, Path S.toRule m n i d → (i,d+t) ∈ T := by
  obtain ⟨k,hk⟩ := S.primitive
  obtain ⟨j,b,hb⟩ := S.realize_some hT (k+n)
  obtain ⟨u,hu⟩ := hk j m
  refine ⟨inflate S.toRule n u + b,?_⟩
  intro i d hd
  rw [show d + (inflate S.toRule n u+b) = inflate S.toRule n u+d+b by abel]
  exact hb (hu.append hd)

theorem realize_finite (hT : Legal S.toRule T) {F : Patch} (hf : Occurs S.toRule F) :
    ∃ t : P, ∀ d ∈ F, (d.1,d.2+t) ∈ T := by
  obtain ⟨m,n,b,hb⟩ := hf
  obtain ⟨a,ha⟩ := S.realize hT m n
  refine ⟨a-b, fun d hd => ?_⟩
  rw [show d.2+(a-b) = d.2-b+a by abel]
  exact ha (hb d hd)

theorem finite_differences (R : ℝ) :
    {z : P | ‖z‖ ≤ R ∧ ∃ U, Legal S.toRule U ∧
      ∃ a ∈ U, ∃ b ∈ U, z = b.2-a.2}.Finite := by
  obtain ⟨T,hT⟩ := S.exists_tiling
  refine (S.flc T hT R).subset ?_
  rintro z ⟨hz,U,hU,a,ha,b,hb,rfl⟩
  obtain ⟨m,n,u,h₁,h₂⟩ := hU.pair ha hb
  obtain ⟨v,hv⟩ := S.realize hT m n
  exact ⟨hz,_,hv h₁,_,hv h₂,by dsimp; abel⟩

end Input
#print axioms Input.realize
#print axioms Input.finite_differences
end Aperiodic76
