import RauzyN4.R148PhysicalNormalizedLimits
import RauzyN4.R148ArbitraryFourContacts

/-! Reflect a common point in up to four actual physical targets to their
complete Euclidean macro-three model bodies at the very same source level. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148PhysicalContactReflection

open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148NormalizedMacroRecursion
open R148PhysicalNormalizedLimits BingPhysicalColouredTileTransport R148ActualSphereCompactification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem scale_injective_on_plane (j : ℕ) : InjOn (H^[j]) stablePlane := by
  induction j with
  | zero => intro x _ y _ he; exact he
  | succ j ih =>
    intro x hx y hy he
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at he
    exact ih hx hy (H_injective_on_plane (iterate_mem_plane hx j) (iterate_mem_plane hy j) he)

theorem euclidean_scale_injective_on_plane (j : ℕ) :
    InjOn (fun x : R4 => BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) x)) stablePlane := by
  intro x hx y hy he
  let a : stablePlane := ⟨(H^[j]) x,iterate_mem_plane hx j⟩
  let b : stablePlane := ⟨(H^[j]) y,iterate_mem_plane hy j⟩
  have hQ : planeEuclideanHomeomorph a = planeEuclideanHomeomorph b :=
    (toEuclidean_on_plane a).symm.trans (he.trans (toEuclidean_on_plane b))
  exact scale_injective_on_plane j hx hy (congrArg Subtype.val (planeEuclideanHomeomorph.injective hQ))

theorem target_iff_shift (s : MacroAddress) (x : R4) :
    x ∈ target s ↔ x - proj s.1 ∈ Coloured.tile s.2 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    have eq : P (latticeVec s.1) + u - proj s.1 = u := by unfold proj; abel
    exact eq.symm ▸ hu
  · intro hx
    refine ⟨x-proj s.1,hx,?_⟩
    unfold proj
    abel

/-- Four physical targets have one *common* preimage on the stable plane,
and the raw corner witness from the original table is pushed through BOTH
normalizations: its model point is Q H^j H^3 w. -/
theorem reflect_four_targets (r : Fin 4 → MacroAddress)
    (valid : ∀ k, ValidFacet (r k).1 (r k).2) (j : ℕ) (y : E3)
    (hits : ∀ k, y ∈ physicalTarget (r k) j) :
    ∃ z : E3, ∀ k, z ∈ physicalNormalized (r k) 3 j := by
  have inverse (k : Fin 4) : ∃ x ∈ target (r k), BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) x) = y := by
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hits k
    exact ⟨x,hx,he⟩
  obtain ⟨x,hx,ex⟩ := inverse 0
  have common (k : Fin 4) : x ∈ target (r k) := by
    obtain ⟨b,hb,eb⟩ := inverse k
    have eq : b = x := euclidean_scale_injective_on_plane j
      (target_on_plane (r k) hb) (target_on_plane (r 0) hx) (eb.trans ex.symm)
    exact eq ▸ hb
  obtain ⟨w,hw⟩ := R148ArbitraryFourContacts.actual_four_roots r valid
    (fun k => (target_iff_shift (r k) x).mp (common k))
  refine ⟨BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) ((H^[3]) w)),fun k => ?_⟩
  exact ⟨_,⟨(H^[3]) w,⟨w,mem_iInter.mp hw k,rfl⟩,rfl⟩,rfl⟩

theorem reflect_at_most_four {n : ℕ} (hn : 0 < n) (h4 : n ≤ 4)
    (r : Fin n → MacroAddress) (valid : ∀ k, ValidFacet (r k).1 (r k).2)
    (j : ℕ) (y : E3) (hits : ∀ k, y ∈ physicalTarget (r k) j) :
    ∃ z : E3, ∀ k, z ∈ physicalNormalized (r k) 3 j := by
  let pick (i : Fin 4) : Fin n := if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hn⟩
  obtain ⟨z,hz⟩ := reflect_four_targets (fun k => r (pick k)) (fun k => valid (pick k)) j y
    (fun k => hits (pick k))
  refine ⟨z,fun i => ?_⟩
  let k : Fin 4 := ⟨i.val,lt_of_lt_of_le i.isLt h4⟩
  have e : pick k = i := by
    apply Fin.ext
    simp only [pick,k,dif_pos i.isLt]
  exact e ▸ hz k

theorem reflect_pair (s t : MacroAddress) (hs : ValidFacet s.1 s.2) (ht : ValidFacet t.1 t.2)
    (j : ℕ) {y : E3} (ys : y ∈ physicalTarget s j) (yt : y ∈ physicalTarget t j) :
    (physicalNormalized s 3 j ∩ physicalNormalized t 3 j).Nonempty := by
  obtain ⟨z,hz⟩ := reflect_at_most_four (n := 2) (by decide) (by decide) ![s,t]
    (by intro k; fin_cases k; exact hs; exact ht) j y
    (by intro k; fin_cases k; exact ys; exact yt)
  exact ⟨z,hz 0,hz 1⟩

/-- Pull the one simultaneous physical witness back into every indicated
source cell by the actual single stage homeomorphism. -/
theorem four_in_stage_cells {X : Type*} [TopologicalSpace X] (f : X ≃ₜ E3)
    (C : Fin 4 → Set X) (r : Fin 4 → MacroAddress) (valid : ∀ k, ValidFacet (r k).1 (r k).2)
    (j : ℕ) (images : ∀ k, f '' C k = physicalNormalized (r k) 3 j)
    (y : E3) (hits : ∀ k, y ∈ physicalTarget (r k) j) :
    ∃ z : X, ∀ k, z ∈ C k := by
  obtain ⟨w,hw⟩ := reflect_four_targets r valid j y hits
  refine ⟨f.symm w,?_⟩
  intro k
  obtain ⟨z,hz,eq⟩ := (images k).symm.subset (hw k)
  simpa only [← eq,f.symm_apply_apply] using hz

end RauzyN4.R148PhysicalContactReflection
