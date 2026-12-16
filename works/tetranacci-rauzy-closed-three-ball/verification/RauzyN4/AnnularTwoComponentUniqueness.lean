import RauzyN4.AnnularTwoComponentVanKampen

/-!
Uniqueness for the actual two-component van Kampen construction.
The whole-space normalization uses actual ambient path connectors.
On the right open set their transition is exactly the actual stable
loop, which gives both the edge relation and the uniqueness theorem.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u v

namespace Data

variable {X : Type u} [TopologicalSpace X] (D : Data X)
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

def ambientLeftMap : FundamentalGroup D.U (D.pointU false) →*
    FundamentalGroup X (D.point false : X) :=
  FundamentalGroup.map (subsetToAmbient D.U) (D.pointU false)

def ambientRightMap : FundamentalGroup D.V (D.pointV false) →*
    FundamentalGroup X (D.point false : X) :=
  FundamentalGroup.map (subsetToAmbient D.V) (D.pointV false)

def leftBridge : FundamentalGroupoid.mk (D.point false : X) ⟶
    FundamentalGroupoid.mk (D.point true : X) :=
  (FundamentalGroupoid.map (subsetToAmbient D.U)).map
    (X := FundamentalGroupoid.mk (D.pointU false))
    (Y := FundamentalGroupoid.mk (D.pointU true))
    (Path.Homotopic.Quotient.mk pU :
      FundamentalGroupoid.mk (D.pointU false) ⟶
        FundamentalGroupoid.mk (D.pointU true))

def rightBridge : FundamentalGroupoid.mk (D.point false : X) ⟶
    FundamentalGroupoid.mk (D.point true : X) :=
  (FundamentalGroupoid.map (subsetToAmbient D.V)).map
    (X := FundamentalGroupoid.mk (D.pointV false))
    (Y := FundamentalGroupoid.mk (D.pointV true))
    (Path.Homotopic.Quotient.mk pV :
      FundamentalGroupoid.mk (D.pointV false) ⟶
        FundamentalGroupoid.mk (D.pointV true))

theorem stableClass_eq_bridges : D.stableClass pU pV =
    D.rightBridge pV ≫ Groupoid.inv (D.leftBridge pU) := rfl

def ambientLeftConnector (x : D.U) :
    FundamentalGroupoid.mk (D.point false : X) ⟶ FundamentalGroupoid.mk (x : X) :=
  (FundamentalGroupoid.map (subsetToAmbient D.U)).map
    (X := FundamentalGroupoid.mk (D.pointU false))
    (Y := FundamentalGroupoid.mk x)
    (D.leftConnector pU x :
      FundamentalGroupoid.mk (D.pointU false) ⟶ FundamentalGroupoid.mk x)

def ambientRightConnector (x : D.V) :
    FundamentalGroupoid.mk (D.point false : X) ⟶ FundamentalGroupoid.mk (x : X) :=
  (FundamentalGroupoid.map (subsetToAmbient D.V)).map
    (X := FundamentalGroupoid.mk (D.pointV false))
    (Y := FundamentalGroupoid.mk x)
    (D.rightConnector pV x :
      FundamentalGroupoid.mk (D.pointV false) ⟶ FundamentalGroupoid.mk x)

theorem component_ambient_maps (i : Bool)
    {x y : FundamentalGroupoid (D.component i)} (p : x ⟶ y) :
    (FundamentalGroupoid.map (subsetToAmbient D.U)).map
        ((FundamentalGroupoid.map (D.componentToU i)).map p) =
      (FundamentalGroupoid.map (subsetToAmbient D.V)).map
        ((FundamentalGroupoid.map (D.componentToV i)).map p) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- The transition between the two actual connector families is the
actual stable loop on the second component and the identity on the first. -/
theorem ambientConnectors_on_component (i : Bool)
    (x : ↥(D.U ∩ D.V)) (hx : (x : X) ∈ D.component i) :
    D.ambientLeftConnector pU ⟨(x : X), x.property.1⟩ =
      Groupoid.inv (stableWeight (G := FundamentalGroup X (D.point false : X))
        (D.stableClass pU pV) i) ≫
        D.ambientRightConnector pV ⟨(x : X), x.property.2⟩ := by
  unfold ambientLeftConnector ambientRightConnector
  rw [D.leftConnector_on_component pU i _ hx,
    D.rightConnector_on_component pV i _ hx]
  change (FundamentalGroupoid.map (subsetToAmbient D.U)).map
      (X := FundamentalGroupoid.mk (D.pointU false))
      (Y := FundamentalGroupoid.mk (⟨(x : X), x.property.1⟩ : D.U))
      (D.leftSpoke pU i ≫ (FundamentalGroupoid.map (D.componentToU i)).map
        (X := FundamentalGroupoid.mk (D.point i))
        (Y := FundamentalGroupoid.mk (⟨(x : X), hx⟩ : D.component i))
        (D.componentConnector i ⟨(x : X), hx⟩)) =
    Groupoid.inv (stableWeight (G := FundamentalGroup X (D.point false : X))
      (D.stableClass pU pV) i) ≫
      (FundamentalGroupoid.map (subsetToAmbient D.V)).map
        (X := FundamentalGroupoid.mk (D.pointV false))
        (Y := FundamentalGroupoid.mk (⟨(x : X), x.property.2⟩ : D.V))
        (D.rightSpoke pV i ≫ (FundamentalGroupoid.map (D.componentToV i)).map
          (X := FundamentalGroupoid.mk (D.point i))
          (Y := FundamentalGroupoid.mk (⟨(x : X), hx⟩ : D.component i))
          (D.componentConnector i ⟨(x : X), hx⟩))
  rw [Functor.map_comp, Functor.map_comp,
    D.component_ambient_maps i (D.componentConnector i ⟨(x : X), hx⟩)]
  cases i with
  | false =>
      change 𝟙 _ ≫ _ = Groupoid.inv (𝟙 _) ≫ 𝟙 _ ≫ _
      simp
  | true =>
      change D.leftBridge pU ≫ _ =
        Groupoid.inv (D.rightBridge pV ≫ Groupoid.inv (D.leftBridge pU)) ≫
          D.rightBridge pV ≫ _
      simp [Category.assoc]

def globalConnector (x : FundamentalGroupoid X) :
    FundamentalGroupoid.mk (D.point false : X) ⟶ x := by
  classical
  exact if hx : x.as ∈ D.U then D.ambientLeftConnector pU ⟨x.as, hx⟩ else
    D.ambientRightConnector pV ⟨x.as, by
      have h : x.as ∈ D.U ∪ D.V := by rw [D.cover]; trivial
      exact h.resolve_left hx⟩

theorem globalConnector_on_U (x : D.U) :
    D.globalConnector pU pV (FundamentalGroupoid.mk (x : X)) =
      D.ambientLeftConnector pU x := by
  simp only [globalConnector, dif_pos x.property]

theorem globalConnector_on_V (x : D.V) :
    D.globalConnector pU pV (FundamentalGroupoid.mk (x : X)) =
      Groupoid.inv (D.rightWeight (G := FundamentalGroup X (D.point false : X))
        (D.stableClass pU pV) (FundamentalGroupoid.mk x)) ≫
        D.ambientRightConnector pV x := by
  by_cases hxU : (x : X) ∈ D.U
  · have hx : (x : X) ∈ D.component false ∪ D.component true := by
      rw [← D.overlap]
      exact ⟨hxU, x.property⟩
    rw [globalConnector, dif_pos hxU]
    rcases hx with hx | hx
    · have hw := D.rightWeight_on_component
        (G := FundamentalGroup X (D.point false : X))
        (D.stableClass pU pV) false (FundamentalGroupoid.mk x) hx
      have hc := D.ambientConnectors_on_component pU pV false
        ⟨(x : X), hxU, x.property⟩ hx
      exact hc.trans (congrArg
        (fun w : FundamentalGroup X (D.point false : X) =>
          Groupoid.inv w ≫ D.ambientRightConnector pV x) hw).symm
    · have hw := D.rightWeight_on_component
        (G := FundamentalGroup X (D.point false : X))
        (D.stableClass pU pV) true (FundamentalGroupoid.mk x) hx
      have hc := D.ambientConnectors_on_component pU pV true
        ⟨(x : X), hxU, x.property⟩ hx
      exact hc.trans (congrArg
        (fun w : FundamentalGroup X (D.point false : X) =>
          Groupoid.inv w ≫ D.ambientRightConnector pV x) hw).symm
  · have hnot : (x : X) ∉ D.component true :=
      fun h => hxU (D.component_subset_U true h)
    rw [globalConnector, dif_neg hxU]
    simp only [rightWeight, if_neg hnot]
    change D.ambientRightConnector pV x = Groupoid.inv (𝟙 _) ≫ D.ambientRightConnector pV x
    simp

theorem globalConnector_base :
    D.globalConnector pU pV (FundamentalGroupoid.mk (D.point false : X)) = 𝟙 _ := by
  change D.globalConnector pU pV (FundamentalGroupoid.mk (D.pointU false : X)) = 𝟙 _
  rw [D.globalConnector_on_U pU pV (D.pointU false)]
  change (FundamentalGroupoid.map (subsetToAmbient D.U)).map
    (X := FundamentalGroupoid.mk (D.pointU false))
    (Y := FundamentalGroupoid.mk (D.pointU false))
    (D.leftConnector pU (D.pointU false)) = 𝟙 _
  rw [D.leftConnector_point pU false]
  rfl

def wholeNormalization : FundamentalGroupoid X ⥤
    SingleObj (FundamentalGroup X (D.point false : X)) :=
  conjugationFunctor (FundamentalGroupoid.mk (D.point false : X)) (D.globalConnector pU pV)

theorem wholeNormalization_left {x y : FundamentalGroupoid D.U} (p : x ⟶ y) :
    (D.wholeNormalization pU pV).map
        ((FundamentalGroupoid.map (subsetToAmbient D.U)).map p) =
      D.ambientLeftMap ((D.leftNormalization pU).map p) := by
  change D.globalConnector pU pV (FundamentalGroupoid.mk (x.as : X)) ≫
      (FundamentalGroupoid.map (subsetToAmbient D.U)).map p ≫
      Groupoid.inv (D.globalConnector pU pV (FundamentalGroupoid.mk (y.as : X))) =
    (FundamentalGroupoid.map (subsetToAmbient D.U)).map
      (X := FundamentalGroupoid.mk (D.pointU false))
      (Y := FundamentalGroupoid.mk (D.pointU false))
      (D.leftConnector pU x.as ≫ p ≫ Groupoid.inv (D.leftConnector pU y.as))
  rw [D.globalConnector_on_U pU pV, D.globalConnector_on_U pU pV]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Groupoid.inv_eq_inv, Functor.map_inv]
  all_goals rfl

theorem wholeNormalization_right {x y : FundamentalGroupoid D.V} (p : x ⟶ y) :
    (D.wholeNormalization pU pV).map
        ((FundamentalGroupoid.map (subsetToAmbient D.V)).map p) =
      D.rightWeight (G := FundamentalGroup X (D.point false : X)) (D.stableClass pU pV) y *
        D.ambientRightMap ((D.rightNormalization pV).map p) *
        (D.rightWeight (G := FundamentalGroup X (D.point false : X))
          (D.stableClass pU pV) x)⁻¹ := by
  change D.globalConnector pU pV (FundamentalGroupoid.mk (x.as : X)) ≫
      (FundamentalGroupoid.map (subsetToAmbient D.V)).map p ≫
      Groupoid.inv (D.globalConnector pU pV (FundamentalGroupoid.mk (y.as : X))) =
    Groupoid.inv (D.rightWeight (G := FundamentalGroup X (D.point false : X))
      (D.stableClass pU pV) x) ≫
      ((FundamentalGroupoid.map (subsetToAmbient D.V)).map
        (X := FundamentalGroupoid.mk (D.pointV false))
        (Y := FundamentalGroupoid.mk (D.pointV false))
        (D.rightConnector pV x.as ≫ p ≫ Groupoid.inv (D.rightConnector pV y.as)) :
          FundamentalGroup X (D.point false : X)) ≫
      D.rightWeight (G := FundamentalGroup X (D.point false : X)) (D.stableClass pU pV) y
  rw [D.globalConnector_on_V pU pV, D.globalConnector_on_V pU pV]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Groupoid.inv_eq_inv, Functor.map_inv]
  all_goals simp [ambientRightConnector, Category.assoc]

theorem leftNormalization_component_loop (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    (D.leftNormalization pU).map
      ((FundamentalGroupoid.map (D.componentToU i)).map g) = D.leftEdgeMap pU i g := by
  change D.leftConnector pU (D.pointU i) ≫
      (FundamentalGroupoid.map (D.componentToU i)).map g ≫
      Groupoid.inv (D.leftConnector pU (D.pointU i)) =
    D.leftSpoke pU i ≫ (FundamentalGroupoid.map (D.componentToU i)).map g ≫
      Groupoid.inv (D.leftSpoke pU i)
  rw [D.leftConnector_point pU i]

theorem rightNormalization_component_loop (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    (D.rightNormalization pV).map
      ((FundamentalGroupoid.map (D.componentToV i)).map g) = D.rightEdgeMap pV i g := by
  change D.rightConnector pV (D.pointV i) ≫
      (FundamentalGroupoid.map (D.componentToV i)).map g ≫
      Groupoid.inv (D.rightConnector pV (D.pointV i)) =
    D.rightSpoke pV i ≫ (FundamentalGroupoid.map (D.componentToV i)).map g ≫
      Groupoid.inv (D.rightSpoke pV i)
  rw [D.rightConnector_point pV i]

/-- The relation is proved in the actual whole fundamental group from
the actual overlap and the two actual bridge paths. -/
theorem ambient_edge_relation (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    D.ambientLeftMap (D.leftEdgeMap pU i g) =
      stableWeight (D.stableClass pU pV) i *
        D.ambientRightMap (D.rightEdgeMap pV i g) *
        (stableWeight (D.stableClass pU pV) i)⁻¹ := by
  have hL := D.wholeNormalization_left pU pV
    ((FundamentalGroupoid.map (D.componentToU i)).map g)
  have hR := D.wholeNormalization_right pU pV
    ((FundamentalGroupoid.map (D.componentToV i)).map g)
  have hw := D.rightWeight_on_component (D.stableClass pU pV) i
    ((FundamentalGroupoid.map (D.componentToV i)).obj
      (FundamentalGroupoid.mk (D.point i))) (D.point i).property
  rw [hw] at hR
  rw [D.leftNormalization_component_loop pU i g] at hL
  rw [D.rightNormalization_component_loop pV i g] at hR
  exact hL.symm.trans ((congrArg (fun q => (D.wholeNormalization pU pV).map q)
    (D.component_ambient_maps i g)).trans hR)

theorem map_rightWeight {G : Type v} [Group G]
    (h : FundamentalGroup X (D.point false : X) →* G) (t : G)
    (ht : h (D.stableClass pU pV) = t) (x : FundamentalGroupoid D.V) :
    h (D.rightWeight (D.stableClass pU pV) x) = D.rightWeight t x := by
  unfold rightWeight
  split <;> simp only [ht, map_one]

/-- An actual whole-space homomorphism is uniquely determined by its
two piece restrictions and its value on the actual stable path. -/
theorem extensionHom_unique {G : Type v} [Group G]
    (fU : FundamentalGroup D.U (D.pointU false) →* G)
    (fV : FundamentalGroup D.V (D.pointV false) →* G) (t : G)
    (hrel : ∀ (i : Bool) (g : FundamentalGroup (D.component i) (D.point i)),
      fU (D.leftEdgeMap pU i g) =
        stableWeight t i * fV (D.rightEdgeMap pV i g) * (stableWeight t i)⁻¹)
    (h : FundamentalGroup X (D.point false : X) →* G)
    (hU : h.comp D.ambientLeftMap = fU)
    (hV : h.comp D.ambientRightMap = fV)
    (ht : h (D.stableClass pU pV) = t) :
    h = D.extensionHom pU pV fU fV t hrel := by
  let F := D.localData pU pV fU fV t hrel
  let L := D.wholeNormalization pU pV ⋙ h.toFunctor
  have hleft : FundamentalGroupoid.map (subsetToAmbient D.U) ⋙ L = F.left := by
    apply Functor.hext
    · intro x; rfl
    · intro x y p
      apply heq_of_eq
      change h ((D.wholeNormalization pU pV).map
        ((FundamentalGroupoid.map (subsetToAmbient D.U)).map p)) =
        fU ((D.leftNormalization pU).map p)
      rw [D.wholeNormalization_left pU pV p]
      exact DFunLike.congr_fun hU ((D.leftNormalization pU).map p)
  have hright : FundamentalGroupoid.map (subsetToAmbient D.V) ⋙ L = F.right := by
    apply Functor.hext
    · intro x; rfl
    · intro x y p
      apply heq_of_eq
      change h ((D.wholeNormalization pU pV).map
        ((FundamentalGroupoid.map (subsetToAmbient D.V)).map p)) =
        D.rightWeight t y * fV ((D.rightNormalization pV).map p) * (D.rightWeight t x)⁻¹
      rw [D.wholeNormalization_right pU pV p, map_mul, map_mul, map_inv,
        D.map_rightWeight pU pV h t ht y, D.map_rightWeight pU pV h t ht x]
      rw [show h (D.ambientRightMap ((D.rightNormalization pV).map p)) =
        fV ((D.rightNormalization pV).map p) from
          DFunLike.congr_fun hV ((D.rightNormalization pV).map p)]
  have heq := F.extension_unique D.openU D.openV D.cover L hleft hright
  apply MonoidHom.ext
  intro g
  have hmap := eq_of_heq (Functor.hcongr_hom heq g)
  change h (D.globalConnector pU pV (FundamentalGroupoid.mk (D.point false : X)) ≫
      g ≫ Groupoid.inv
        (D.globalConnector pU pV (FundamentalGroupoid.mk (D.point false : X)))) =
    D.extensionHom pU pV fU fV t hrel g at hmap
  rw [D.globalConnector_base pU pV] at hmap
  simpa using hmap

end Data
end RauzyN4.AnnularTwoComponentCover
