import RauzyN4.OriginalRecursiveExtensorAtlas
import RauzyN4.RootProperExtensorData
import RauzyN4.ClosedCarrierFiniteExtension
import RauzyN4.OriginalRootANRTarget

/-! Full ANR/absolute-extension theorem for the twelve UNCHANGED original
root contacts. The original finite atlas, full overlap extensors, exact
normal-source refinements and simultaneous strict affine extension have
all been instantiated. No unknown atlas, template, retraction, sphere
filling, contractibility or ANR assumption remains in these final statements. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.OriginalExtensor
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
universe u
set_option maxHeartbeats 8000000

def rootCover (r : Fin 12) : ClosedCarrier.Cover (V := Slot) (rootContact r) where
  sets := NativeCovers.slotSet (Faces.Finite.rootCover r).members
  closed := NativeCovers.slot_closed _
  covers := (Faces.Finite.rootCover r).original_cover.trans
    (NativeCovers.slot_covers _ (Nerves.Table.rootData r).length_bound)
  faces := (Nerves.Table.rootData r).complex
  exact_faces := NativeCovers.exact_faces (Nerves.Table.rootData r)
  collapse := (Nerves.Table.rootData r).collapse

theorem root_member_tietze (r : Fin 12) (i : Slot) (hi : ((rootCover r).sets i).Nonempty) :
    TietzeExtension.{u,0} ((rootCover r).sets i) := by
  let N := normalize (Faces.Finite.rootCover r).members (Faces.Finite.rootClassifier r) i
  change TietzeExtension (NativeCovers.slotSet (Faces.Finite.rootCover r).members i)
  rw [N.exact hi]
  letI := all_original_carriers_tietze N.state
  let e := (Homeomorph.addLeft (proj N.offset)).isEmbedding.homeomorphImage (family.K N.state)
  exact ExtensorModels.homeomorph_transfer e.symm

theorem original_roots_tietze (r : Fin 12) : TietzeExtension.{u,0} (rootContact r) :=
  (rootCover r).tietze_of_members (root_member_tietze r)
    (fun s hs hpos => NativeCovers.proper_tietze (Nerves.Table.rootData r)
      (RootProperExtensors.evidence r) s hs hpos)

/-- Arbitrary continuous maps from arbitrary closed subsets of arbitrary
normal source spaces extend exactly to the WHOLE source. -/
theorem original_root_absolute_extension (r : Fin 12)
    {Y : Type u} [TopologicalSpace Y] [NormalSpace Y]
    (A : Set Y) (hA : IsClosed A) (f : C(A,rootContact r)) :
    ∃ F : C(Y,rootContact r),F.restrict A=f := by
  letI := original_roots_tietze r
  exact f.exists_restrict_eq hA

/-- Full metric ANE, not merely two-skeleton or fixed-dimension extension. -/
theorem original_roots_metricANE (r : Fin 12) : ANR.MetricANE.{0,u} (rootContact r) := by
  intro Y _ A hA f
  obtain ⟨F,hF⟩ := original_root_absolute_extension r A hA f
  let G : C((univ : Set Y),rootContact r) :=
    F.comp ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨univ,isOpen_univ,(fun _ _ => mem_univ _),G,?_⟩
  intro a
  exact congrArg (fun q : C(A,rootContact r) => q a) hF

/-- Final unconditional original-root ANR theorem, for all metric ambient
spaces of any fixed source universe. All twelve actual roots are included. -/
theorem original_roots_ANR (r : Fin 12) : ANR.MetricANR.{0,u} (rootContact r) :=
  ANR.metricANE_implies_ANR (original_roots_metricANE r)

/-- The proof gives an actual GLOBAL retraction from the original stable
three-coordinate space. In particular its entire space is an open
neighborhood; this is stronger than the requested neighborhood retraction. -/
theorem original_root_three_space_retraction (r : Fin 12) :
    ∃ q : C(ANR.StableCoordinates,rootContact r),
      ∀ x : rootContact r,q (ANR.rootCoordinates r x)=x := by
  let E : rootContact r ≃ₜ range (ANR.rootCoordinates r) :=
    (ANR.rootCoordinates_closedEmbedding r).isEmbedding.toHomeomorph
  obtain ⟨q,hq⟩ := original_root_absolute_extension r (range (ANR.rootCoordinates r))
    (ANR.rootCoordinates_closedEmbedding r).isClosed_range (E.symm : C(range (ANR.rootCoordinates r),rootContact r))
  refine ⟨q,?_⟩
  intro x
  have hh := congrArg (fun f : C(range (ANR.rootCoordinates r),rootContact r) => f (E x)) hq
  exact hh.trans (E.symm_apply_apply x)

/-- No retraction is left as an input: the exact original R3 ANR obligation
from OriginalRootANRTarget is now discharged. -/
theorem original_root_neighborhood_retraction (r : Fin 12) :
    ANR.NeighborhoodRetraction (ANR.rootCoordinates r) :=
  (ANR.original_root_ANR_iff_three_space_retraction r).mp (original_roots_ANR r)

end RauzyN4.OriginalExtensor
