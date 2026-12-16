import RauzyN4.R148BoundaryOpenPunctureWinding

/-! Actual local nonseparation and oriented winding persist under the
specified open inclusions. This is a local geometric input to recognition,
not a planar atlas and not a Jordan-curve or disk assertion. -/
noncomputable section
open Set Filter Topology CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148BoundaryLocalWindingNaturality
open R148BoundaryOpenPunctureH0 R148BoundaryOpenPunctureWinding
open R148ActualOpenLocalHomology R148ActualBoundaryLocalLower
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- The same point is deleted in the smaller and larger open sets. -/
theorem openPairMapsTo {U V : Set BoundarySpace} (hUV : U ⊆ V) (p : U) :
    MapsTo (TopCat.ofHom (ContinuousMap.inclusion hUV))
      ({p}ᶜ : Set U) ({(⟨p.val,hUV p.property⟩ : V)}ᶜ : Set V) := by
  intro x hx he
  have hv : (ContinuousMap.inclusion hUV x : V) = ⟨p.val,hUV p.property⟩ :=
    Set.mem_singleton_iff.mp he
  have heval : x.val = p.val := congrArg (fun y : V => y.val) hv
  exact hx (Subtype.ext heval)

def deletedOpenInclusion {U V : Set BoundarySpace} (hUV : U ⊆ V) (p : U) :
    TopCat.of ({p}ᶜ : Set U) ⟶
      TopCat.of ({(⟨p.val,hUV p.property⟩ : V)}ᶜ : Set V) :=
  IntegerHomology.subspaceMap (TopCat.ofHom (ContinuousMap.inclusion hUV))
    (openPairMapsTo hUV p)

@[simp] theorem deletedOpenInclusion_val {U V : Set BoundarySpace}
    (hUV : U ⊆ V) (p : U) (x : ({p}ᶜ : Set U)) :
    (deletedOpenInclusion hUV p x).val.val = x.val.val := rfl

/-- The signed connecting square is the actual pair-sequence square. -/
@[reassoc] theorem punctureConnecting_natural {U V : Set BoundarySpace}
    (hUV : U ⊆ V) (p : U) :
    openLocalTransition hUV p 2 ≫ punctureConnecting V ⟨p.val,hUV p.property⟩ =
      punctureConnecting U p ≫ IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1 :=
  IntegerHomology.connecting_naturality
    (TopCat.ofHom (ContinuousMap.inclusion hUV)) (openPairMapsTo hUV p) 1

/-- A common global fundamental class prevents arbitrary sign choices
when the actual open neighborhood changes. -/
theorem windingClass_natural {U V : Set BoundarySpace}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (p : U) :
    IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1
        (windingClass U hU p) =
      windingClass V hV ⟨p.val,hUV p.property⟩ := by
  have h := ConcreteCategory.congr_hom (punctureConnecting_natural hUV p)
    (actualOpenLocalGenerator U hU p)
  change punctureConnecting V ⟨p.val,hUV p.property⟩
    (openLocalTransition hUV p 2 (actualOpenLocalGenerator U hU p)) =
      IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1
        (windingClass U hU p) at h
  rw [actualOpenLocalGenerator_natural hU hV hUV p] at h
  exact h.symm

/-- All integer multiples, not only the chosen unit class, are natural. -/
theorem windingMap_natural {U V : Set BoundarySpace}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (p : U) (k : ℤ) :
    IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1
        (windingMap U hU p k) =
      windingMap V hV ⟨p.val,hUV p.property⟩ k := by
  have hUmap : windingMap U hU p k = k • windingClass U hU p := by
    have h := map_zsmul (windingMap U hU p).toAddMonoidHom k (1 : ℤ)
    change windingMap U hU p (k • (1 : ℤ)) = k • windingMap U hU p 1 at h
    rw [zsmul_eq_mul, mul_one, windingMap_one] at h
    exact h
  have hVmap : windingMap V hV ⟨p.val,hUV p.property⟩ k =
      k • windingClass V hV ⟨p.val,hUV p.property⟩ := by
    have h := map_zsmul (windingMap V hV ⟨p.val,hUV p.property⟩).toAddMonoidHom k (1 : ℤ)
    change windingMap V hV ⟨p.val,hUV p.property⟩ (k • (1 : ℤ)) =
      k • windingMap V hV ⟨p.val,hUV p.property⟩ 1 at h
    rw [zsmul_eq_mul, mul_one, windingMap_one] at h
    exact h
  rw [hUmap, map_zsmul, windingClass_natural hU hV hUV p, hVmap]

/-- Inside ANY proper open neighborhood, the winding classes from a
smaller open neighborhood remain distinct. -/
theorem winding_survives_in_proper_open {U V : Set BoundarySpace}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hVp : V ≠ univ)
    (p : U) (a b : ℤ) :
    IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1
      (windingMap U hU p a) =
    IntegerHomology.homologyMap (deletedOpenInclusion hUV p) 1
      (windingMap U hU p b) ↔ a = b := by
  rw [windingMap_natural hU hV hUV p, windingMap_natural hU hV hUV p]
  exact (windingMap_injective V hV hVp ⟨p.val,hUV p.property⟩).eq_iff

/-- Arbitrarily small genuine open domains, with actual finite-obstacle
paths and a nonzero oriented punctured H1 class. No charts are parameters. -/
theorem exists_small_nonseparating_winding_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (hU : IsOpen U) (hp : p ∈ U),
      IsPathConnected U ∧ U ⊆ O ∧ U ≠ univ ∧
      (∀ F : Finset BoundarySpace, IsPathConnected (U \ (F : Set BoundarySpace))) ∧
      windingClass U hU ⟨p,hp⟩ ≠ 0 := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨q,hq⟩ := (actualBoundaryPuncture_isConnected p).nonempty
  have hpq : p ∈ ({q}ᶜ : Set BoundarySpace) := fun h => hq h.symm
  have hN : O ∩ ({q}ᶜ : Set BoundarySpace) ∈ 𝓝 p :=
    inter_mem hO (isOpen_compl_singleton.mem_nhds hpq)
  obtain ⟨U,⟨hU,hpU,hUc⟩,hUN⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp hN
  have hproper : U ≠ univ := by
    intro he
    have hqu : q ∈ U := he.symm ▸ mem_univ q
    exact (hUN hqu).2 (mem_singleton q)
  exact ⟨U,hU,hpU,hUc,hUN.trans inter_subset_left,hproper,
    openDomain_delete_finite U hU hUc.isConnected,
    windingClass_ne_zero U hU hproper ⟨p,hpU⟩⟩

end RauzyN4.R148BoundaryLocalWindingNaturality
