import RauzyN4.R148BoundaryProtectedMinimizer

/-! Two-scale protection. The compact loop carrier lies in a smaller open
set whose inclusion contracts in the larger original region. Winding is
measured in the LARGER deleted region and survives by the accepted natural
winding square. Thus later minimizers cannot choose an unrelated ambient
one-cycle in place of a genuine puncture class. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148TwoScaleProtectedSeed
open R148BoundaryProtectedMinimizer R148ProtectedFreeLoops
open R148BoundaryUniformHomotopy R148BoundaryAbsoluteHomology
open R148BoundaryOpenPunctureWinding R148BoundaryLocalWindingNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem winding_survives_set_difference {V U : Set BoundarySpace}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) (hproper : U ≠ univ) (p : V)
    (a : (V \ {p.val} : Set BoundarySpace)) (γ : Path a a)
    (hγ : integralLoopHomologyClass γ =
      integralSingularHomologyHomotopyEquiv 1 (punctureHomeomorph V p).toHomotopyEquiv
        ((integerCoefficientIso 1 ({p}ᶜ : Set V)).inv (windingClass V hV p))) :
    integralSingularHomologyMap 1
      (ContinuousMap.inclusion (show V \ {p.val} ⊆ U \ {p.val} from fun _ h => ⟨hVU h.1,h.2⟩))
        (integralLoopHomologyClass γ) ≠ 0 := by
  let q : U := ⟨p.val,hVU p.property⟩
  let AV : Set V := {p}ᶜ
  let AU : Set U := {q}ᶜ
  let j : C(AV,AU) := (deletedOpenInclusion hVU p).hom
  let eV : C(AV,(V \ {p.val} : Set BoundarySpace)) := (punctureHomeomorph V p : C(_, _))
  let eU : C(AU,(U \ {p.val} : Set BoundarySpace)) := (punctureHomeomorph U q : C(_, _))
  let k := ContinuousMap.inclusion (show V \ {p.val} ⊆ U \ {p.val} from fun _ h => ⟨hVU h.1,h.2⟩)
  let w := (integerCoefficientIso 1 AV).inv (windingClass V hV p)
  have hn : integralSingularHomologyMap 1 j w ≠ 0 := by
    intro hz
    have hn := integerCoefficientIso_naturality 1 j w
    have hw : (integerCoefficientIso 1 AV).hom w = windingClass V hV p :=
      Iso.inv_hom_id_apply _ _
    rw [hw,hz,map_zero] at hn
    change IntegerHomology.homologyMap (deletedOpenInclusion hVU p) 1
      (windingClass V hV p) = 0 at hn
    rw [windingClass_natural hV hU hVU p] at hn
    exact windingClass_ne_zero U hU hproper q hn
  have he : k.comp eV = eU.comp j := by ext x; rfl
  have hbase : integralLoopHomologyClass γ = integralSingularHomologyMap 1 eV w := hγ
  change integralSingularHomologyMap 1 k (integralLoopHomologyClass γ) ≠ 0
  rw [hbase]
  have hs := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 eV k) w
  have hs' := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 j eU) w
  rw [he] at hs
  simp only [LinearMap.comp_apply] at hs hs'
  rw [← hs,hs']
  let E := integralSingularHomologyHomotopyEquiv 1 (punctureHomeomorph U q).toHomotopyEquiv
  exact fun hz => hn (E.injective (hz.trans (map_zero E).symm))

/-- All future loops carried here are nullhomologous after the center is put
back; nonzero classes in the deleted region are therefore genuine winding. -/
theorem exists_two_scale_protected_seed (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ D : ProtectedSeed p O,
      (carrierInclusion (D.carrier_in.trans sdiff_subset) : C(D.carrier,D.region)).Nullhomotopic := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨U,hU,hp,hUc,hUO,hproper,_,_⟩ := exists_small_nonseparating_winding_domain p O hO
  obtain ⟨C⟩ := openConnector_nonempty U hU
  let N : Set BoundarySpace := {x | (p,x) ∈ C.near} ∩ U
  have hN : IsOpen N := (C.isOpen_near.preimage (continuous_const.prodMk continuous_id)).inter hU
  have hpN : p ∈ N := ⟨C.diagonal p hp,hp⟩
  obtain ⟨V,⟨hV,hpV,hVc⟩,hVN⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp (hN.mem_nhds hpN)
  have hVU : V ⊆ U := hVN.trans inter_subset_right
  have hVp : V ≠ univ := fun he => hproper (eq_univ_of_forall fun x => hVU (he.symm ▸ mem_univ x))
  obtain ⟨a,γ,hγ,_⟩ := exists_original_winding_loop V hV hVc.isConnected hVp ⟨p,hpV⟩
  let f : C(I,BoundarySpace) := (singularSubspaceInclusion (V \ {p})).comp γ.toContinuousMap
  let K := range f
  have hK : IsCompact K := isCompact_range f.continuous
  have hKV : K ⊆ V \ {p} := by rintro _ ⟨t,rfl⟩; exact (γ t).property
  have hKU : K ⊆ U \ {p} := fun x hx => ⟨hVU (hKV hx).1,(hKV hx).2⟩
  let l : ClosedLoop K := ⟨{
    toFun t := ⟨f t,⟨t,rfl⟩⟩
    continuous_toFun := f.continuous.subtype_mk _ },by
      apply Subtype.ext
      exact congrArg (fun x : (V \ {p} : Set BoundarySpace) => x.val) (γ.source.trans γ.target.symm)⟩
  let k := ContinuousMap.inclusion (show V \ {p} ⊆ U \ {p} from fun _ h => ⟨hVU h.1,h.2⟩)
  have he : map (carrierInclusion hKU) l = map k (ofPath γ) := by
    apply Subtype.ext; ext t; rfl
  have hn : realizedClass hKU l ≠ 0 := by
    change loopClass (map (carrierInclusion hKU) l) ≠ 0
    rw [he,loopClass_map,loopClass_ofPath]
    exact winding_survives_set_difference hV hU hVU hproper ⟨p,hpV⟩ a γ hγ
  let D : ProtectedSeed p O := ⟨U,hU,hp,hUO,hproper,K,hK,hKU,l,hn⟩
  let pair : C(K,C.near) := {
    toFun x := ⟨(p,x.val),(hVN (hKV x.property).1).1⟩
    continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let H : (ContinuousMap.const K (⟨p,hp⟩ : U)).Homotopy (carrierInclusion (hKU.trans sdiff_subset)) := {
    toFun z := C.join (z.1,pair z.2)
    continuous_toFun := C.join.continuous.comp (continuous_fst.prodMk (pair.continuous.comp continuous_snd))
    map_zero_left x := Subtype.ext (C.start (pair x))
    map_one_left x := Subtype.ext (C.finish (pair x)) }
  exact ⟨D,⟨⟨p,hp⟩,⟨H.symm⟩⟩⟩

end RauzyN4.R148TwoScaleProtectedSeed
