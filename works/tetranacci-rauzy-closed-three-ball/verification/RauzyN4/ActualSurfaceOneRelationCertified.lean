import RauzyN4.CompletionSurfaceOneRelation
import RauzyN4.SurfaceDiskInteriorGeometry

/-! Actual C0 surface disk extraction and exact meridian normal relation.
The punctured core is NOT asserted free; no standard polygon word or
ClosedSurfacePresentationPrinciple is asserted by this entrance. -/
noncomputable section
namespace RauzyN4.ActualSurfaceOneRelationCertified
set_option autoImplicit false
set_option Elab.async false

theorem actual_localized_disk_geometry : SurfaceDiskGoal.FrozenActualSurfaceDiskGoal :=
  ActualSurfaceDiskGeometry.original_frozen_goal

theorem actual_surface_one_normal_relation :
    SurfaceDiskRelationGoal.FrozenActualSurfaceRelationGoal :=
  ActualSurfaceOneRelation.original_frozen_goal

theorem inherited_standard_model_algebra (k : StandardSurfaceModels.Kind) :
    EndImageFillingGoal.NoPerfectSubgroups (StandardSurfaceModels.GroupOf k) :=
  SurfacePresentationCertified.all_standard_surface_models k

theorem inherited_original_M1_two_obligations :
    OriginalM1TwoObligationsGoal.FrozenOriginalM1TwoObligationsGoal :=
  SurfacePresentationCertified.inherited_original_M1_two_obligations

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  SurfacePresentationCertified.inherited_original_boundary_sphere

end RauzyN4.ActualSurfaceOneRelationCertified
