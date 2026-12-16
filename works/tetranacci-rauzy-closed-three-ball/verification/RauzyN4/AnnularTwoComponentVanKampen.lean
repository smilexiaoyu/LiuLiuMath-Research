import RauzyN4.AnnularTwoComponentCover

/-!
Actual van Kampen gluing with two intersection components.  Arbitrary
edge groups are retained.  Two homomorphisms on the actual open pieces
and a stable-letter value satisfying the two edge relations give an
actual homomorphism on the fundamental group of the whole space.

The local groupoid functors, all component connectors, and compatibility
are constructed here; no HNN identification or cut-group isomorphism is
assumed.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u v w

def conjugationHom {C : Type u} [Groupoid C] {a b : C} (p : a ⟶ b) : End b →* End a where
  toFun f := p ≫ f ≫ Groupoid.inv p
  map_one' := by change p ≫ 𝟙 b ≫ Groupoid.inv p = 𝟙 a; simp
  map_mul' f g := by
    change p ≫ (g ≫ f) ≫ Groupoid.inv p =
      (p ≫ g ≫ Groupoid.inv p) ≫ (p ≫ f ≫ Groupoid.inv p)
    simp [Category.assoc]

theorem normalize_mapped_piece
    {C : Type u} [Groupoid C] {B : Type v} [Groupoid B]
    (F : C ⥤ B) {c x y : C} {b : B} (s : b ⟶ F.obj c)
    (kx : c ⟶ x) (ky : c ⟶ y) (p : x ⟶ y) :
    (s ≫ F.map kx) ≫ F.map p ≫ Groupoid.inv (s ≫ F.map ky) =
      s ≫ F.map (kx ≫ p ≫ Groupoid.inv ky) ≫ Groupoid.inv s := by
  simp [Category.assoc]

def stableWeight {G : Type v} [Group G] (t : G) : Bool → G
  | false => 1
  | true => t


/-- Evaluate the abstract extension before specializing the potentially
large local-data expression.  This keeps definitional equality from
unfolding the construction of the extension functor. -/
theorem extension_map_left
    {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
    (U V : Set X) (F : LocalFunctorData U V (SingleObj G))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {x y : FundamentalGroupoid U} (p : x ⟶ y) :
    (F.extension hU hV hcover).map
      ((FundamentalGroupoid.map (subsetToAmbient U)).map p) = F.left.map p :=
  eq_of_heq (Functor.hcongr_hom (F.extension_comp_left hU hV hcover) p)

theorem extension_map_right
    {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
    (U V : Set X) (F : LocalFunctorData U V (SingleObj G))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {x y : FundamentalGroupoid V} (p : x ⟶ y) :
    (F.extension hU hV hcover).map
      ((FundamentalGroupoid.map (subsetToAmbient V)).map p) = F.right.map p :=
  eq_of_heq (Functor.hcongr_hom (F.extension_comp_right hU hV hcover) p)

theorem homOfFunctor_extension_left
    {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
    (U V : Set X) (F : LocalFunctorData U V (SingleObj G))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : U) (p : FundamentalGroup U x) :
    homOfFunctor (F.extension hU hV hcover) (x : X)
      (FundamentalGroup.map (subsetToAmbient U) x p) = F.left.map p :=
  extension_map_left U V F hU hV hcover p

theorem homOfFunctor_extension_right
    {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
    (U V : Set X) (F : LocalFunctorData U V (SingleObj G))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : V) (p : FundamentalGroup V x) :
    homOfFunctor (F.extension hU hV hcover) (x : X)
      (FundamentalGroup.map (subsetToAmbient V) x p) = F.right.map p :=
  extension_map_right U V F hU hV hcover p

theorem homOfFunctor_trans_inv
    {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
    (F : FundamentalGroupoid X ⥤ SingleObj G) {x y : X}
    (p q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    homOfFunctor F x (p ≫ Groupoid.inv q) = (F.map q)⁻¹ * F.map p := by
  change F.map (p ≫ Groupoid.inv q) = _
  simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    SingleObj.comp_as_mul, SingleObj.inv_as_inv]

namespace Data

variable {X : Type u} [TopologicalSpace X] (D : Data X)
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

def leftNormalization : FundamentalGroupoid D.U ⥤
    SingleObj (FundamentalGroup D.U (D.pointU false)) :=
  conjugationFunctor (FundamentalGroupoid.mk (D.pointU false))
    (fun x => D.leftConnector pU x.as)

def rightNormalization : FundamentalGroupoid D.V ⥤
    SingleObj (FundamentalGroup D.V (D.pointV false)) :=
  conjugationFunctor (FundamentalGroupoid.mk (D.pointV false))
    (fun x => D.rightConnector pV x.as)

def leftEdgeMap (i : Bool) :
    FundamentalGroup (D.component i) (D.point i) →*
      FundamentalGroup D.U (D.pointU false) :=
  (conjugationHom (C := FundamentalGroupoid D.U) (D.leftSpoke pU i)).comp
    (FundamentalGroup.map (D.componentToU i) (D.point i))

def rightEdgeMap (i : Bool) :
    FundamentalGroup (D.component i) (D.point i) →*
      FundamentalGroup D.V (D.pointV false) :=
  (conjugationHom (C := FundamentalGroupoid D.V) (D.rightSpoke pV i)).comp
    (FundamentalGroup.map (D.componentToV i) (D.point i))

/-- Both normalizations of an actual overlap arrow come from the same
actual loop in its actual intersection component. -/
theorem simultaneous_normalization_of_component
    (i : Bool) {x y : ↥(D.U ∩ D.V)}
    (p : Path x y) (hx : (x : X) ∈ D.component i) :
    ∃ (hy : (y : X) ∈ D.component i)
      (g : FundamentalGroup (D.component i) (D.point i)),
      (D.leftNormalization pU).map
          ((FundamentalGroupoid.map (interToLeft D.U D.V)).map
            (Path.Homotopic.Quotient.mk p)) = D.leftEdgeMap pU i g ∧
      (D.rightNormalization pV).map
          ((FundamentalGroupoid.map (interToRight D.U D.V)).map
            (Path.Homotopic.Quotient.mk p)) = D.rightEdgeMap pV i g := by
  obtain ⟨hy, q, hq⟩ := D.exists_path_in_component i p hx
  let a : D.component i := ⟨(x : X), hx⟩
  let b : D.component i := ⟨(y : X), hy⟩
  let kx := D.componentConnector i a
  let ky := D.componentConnector i b
  let g : FundamentalGroup (D.component i) (D.point i) :=
    (kx.trans (Path.Homotopic.Quotient.mk q)).trans ky.symm
  have hpU : (FundamentalGroupoid.map (interToLeft D.U D.V)).map
      (Path.Homotopic.Quotient.mk p) =
      (FundamentalGroupoid.map (D.componentToU i)).map
        (Path.Homotopic.Quotient.mk q) := by
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (congrArg (fun r : Path (x : X) (y : X) => r t) hq).symm
  have hpV : (FundamentalGroupoid.map (interToRight D.U D.V)).map
      (Path.Homotopic.Quotient.mk p) =
      (FundamentalGroupoid.map (D.componentToV i)).map
        (Path.Homotopic.Quotient.mk q) := by
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (congrArg (fun r : Path (x : X) (y : X) => r t) hq).symm
  refine ⟨hy, g, ?_, ?_⟩
  · change (D.leftConnector pU ⟨(x : X), x.property.1⟩).trans
        (((FundamentalGroupoid.map (interToLeft D.U D.V)).map
          (Path.Homotopic.Quotient.mk p)).trans
          (D.leftConnector pU ⟨(y : X), y.property.1⟩).symm) = _
    rw [D.leftConnector_on_component pU i _ hx,
      D.leftConnector_on_component pU i _ hy, hpU]
    change ((D.leftSpoke pU i) ≫
        (FundamentalGroupoid.map (D.componentToU i)).map kx) ≫
        (FundamentalGroupoid.map (D.componentToU i)).map (Path.Homotopic.Quotient.mk q) ≫
        Groupoid.inv ((D.leftSpoke pU i) ≫
          (FundamentalGroupoid.map (D.componentToU i)).map ky) =
      (D.leftSpoke pU i) ≫
        (FundamentalGroupoid.map (D.componentToU i)).map
          ((kx ≫ Path.Homotopic.Quotient.mk q) ≫ Groupoid.inv ky) ≫
        Groupoid.inv (D.leftSpoke pU i)
    simpa only [Category.assoc] using normalize_mapped_piece
      (FundamentalGroupoid.map (D.componentToU i)) (D.leftSpoke pU i) kx ky
      (Path.Homotopic.Quotient.mk q)
  · change (D.rightConnector pV ⟨(x : X), x.property.2⟩).trans
        (((FundamentalGroupoid.map (interToRight D.U D.V)).map
          (Path.Homotopic.Quotient.mk p)).trans
          (D.rightConnector pV ⟨(y : X), y.property.2⟩).symm) = _
    rw [D.rightConnector_on_component pV i _ hx,
      D.rightConnector_on_component pV i _ hy, hpV]
    change ((D.rightSpoke pV i) ≫
        (FundamentalGroupoid.map (D.componentToV i)).map kx) ≫
        (FundamentalGroupoid.map (D.componentToV i)).map (Path.Homotopic.Quotient.mk q) ≫
        Groupoid.inv ((D.rightSpoke pV i) ≫
          (FundamentalGroupoid.map (D.componentToV i)).map ky) =
      (D.rightSpoke pV i) ≫
        (FundamentalGroupoid.map (D.componentToV i)).map
          ((kx ≫ Path.Homotopic.Quotient.mk q) ≫ Groupoid.inv ky) ≫
        Groupoid.inv (D.rightSpoke pV i)
    simpa only [Category.assoc] using normalize_mapped_piece
      (FundamentalGroupoid.map (D.componentToV i)) (D.rightSpoke pV i) kx ky
      (Path.Homotopic.Quotient.mk q)

theorem simultaneous_normalization
    {x y : FundamentalGroupoid ↥(D.U ∩ D.V)} (p : x ⟶ y) :
    ∃ (i : Bool) (g : FundamentalGroup (D.component i) (D.point i)),
      (x.as : X) ∈ D.component i ∧ (y.as : X) ∈ D.component i ∧
      (D.leftNormalization pU).map
          ((FundamentalGroupoid.map (interToLeft D.U D.V)).map p) = D.leftEdgeMap pU i g ∧
      (D.rightNormalization pV).map
          ((FundamentalGroupoid.map (interToRight D.U D.V)).map p) = D.rightEdgeMap pV i g := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
      have hx : (x.as : X) ∈ D.component false ∪ D.component true := by
        rw [← D.overlap]
        exact x.as.property
      rcases hx with hx | hx
      · obtain ⟨hy, g, hU, hV⟩ := D.simultaneous_normalization_of_component pU pV false p hx
        exact ⟨false, g, hx, hy, hU, hV⟩
      · obtain ⟨hy, g, hU, hV⟩ := D.simultaneous_normalization_of_component pU pV true p hx
        exact ⟨true, g, hx, hy, hU, hV⟩

def rightWeight {G : Type v} [Group G] (t : G) (x : FundamentalGroupoid D.V) : G :=
  if (x.as : X) ∈ D.component true then t else 1

theorem rightWeight_on_component {G : Type v} [Group G] (t : G)
    (i : Bool) (x : FundamentalGroupoid D.V) (hx : (x.as : X) ∈ D.component i) :
    D.rightWeight t x = stableWeight t i := by
  cases i with
  | false =>
      have hnot : (x.as : X) ∉ D.component true :=
        fun h => Set.disjoint_left.mp D.disjoint hx h
      simp only [rightWeight, if_neg hnot, stableWeight]
  | true => simp only [rightWeight, if_pos hx, stableWeight]

variable {G : Type v} [Group G]
  (fU : FundamentalGroup D.U (D.pointU false) →* G)
  (fV : FundamentalGroup D.V (D.pointV false) →* G)
  (t : G)
  (hrel : ∀ (i : Bool) (g : FundamentalGroup (D.component i) (D.point i)),
    fU (D.leftEdgeMap pU i g) =
      stableWeight t i * fV (D.rightEdgeMap pV i g) * (stableWeight t i)⁻¹)

/-- The actual two-component edge relations produce the actual local
functor compatibility required by full groupoid van Kampen. -/
def localData : LocalFunctorData D.U D.V (SingleObj G) :=
  ⟨D.leftNormalization pU ⋙ fU.toFunctor,
    gaugeFunctor (D.rightNormalization pV ⋙ fV.toFunctor) (D.rightWeight t), by
      apply Functor.hext
      · intro z; rfl
      · intro x y p
        apply heq_of_eq
        obtain ⟨i, g, hx, hy, hU, hV⟩ := D.simultaneous_normalization pU pV p
        change fU ((D.leftNormalization pU).map
            ((FundamentalGroupoid.map (interToLeft D.U D.V)).map p)) =
          D.rightWeight t ((FundamentalGroupoid.map (interToRight D.U D.V)).obj y) *
            fV ((D.rightNormalization pV).map
              ((FundamentalGroupoid.map (interToRight D.U D.V)).map p)) *
            (D.rightWeight t ((FundamentalGroupoid.map (interToRight D.U D.V)).obj x))⁻¹
        rw [hU, hV, D.rightWeight_on_component t i _ hy,
          D.rightWeight_on_component t i _ hx]
        exact hrel i g⟩

def extensionHom : FundamentalGroup X (D.point false : X) →* G :=
  homOfFunctor ((D.localData pU pV fU fV t hrel).extension D.openU D.openV D.cover)
    (D.point false : X)

theorem extensionHom_left (g : FundamentalGroup D.U (D.pointU false)) :
    D.extensionHom pU pV fU fV t hrel
      (FundamentalGroup.map (subsetToAmbient D.U) (D.pointU false) g) = fU g := by
  calc
    D.extensionHom pU pV fU fV t hrel
        (FundamentalGroup.map (subsetToAmbient D.U) (D.pointU false) g) =
        (D.localData pU pV fU fV t hrel).left.map g :=
      homOfFunctor_extension_left D.U D.V (D.localData pU pV fU fV t hrel)
        D.openU D.openV D.cover (D.pointU false) g
    _ = fU g := by
      change fU (D.leftConnector pU (D.pointU false) ≫ g ≫
        Groupoid.inv (D.leftConnector pU (D.pointU false))) = fU g
      rw [D.leftConnector_point pU false]
      change fU (𝟙 _ ≫ g ≫ Groupoid.inv (𝟙 _)) = fU g
      simp

theorem extensionHom_right (g : FundamentalGroup D.V (D.pointV false)) :
    D.extensionHom pU pV fU fV t hrel
      (FundamentalGroup.map (subsetToAmbient D.V) (D.pointV false) g) = fV g := by
  calc
    D.extensionHom pU pV fU fV t hrel
        (FundamentalGroup.map (subsetToAmbient D.V) (D.pointV false) g) =
        (D.localData pU pV fU fV t hrel).right.map g :=
      homOfFunctor_extension_right D.U D.V (D.localData pU pV fU fV t hrel)
        D.openU D.openV D.cover (D.pointV false) g
    _ = fV g := by
      change D.rightWeight t (FundamentalGroupoid.mk (D.pointV false)) *
        fV (D.rightConnector pV (D.pointV false) ≫ g ≫
          Groupoid.inv (D.rightConnector pV (D.pointV false))) *
        (D.rightWeight t (FundamentalGroupoid.mk (D.pointV false)))⁻¹ = fV g
      have hw : D.rightWeight t (FundamentalGroupoid.mk (D.pointV false)) = 1 :=
        D.rightWeight_on_component t false
          (FundamentalGroupoid.mk (D.pointV false)) (D.point false).property
      rw [hw, D.rightConnector_point pV false]
      change 1 * fV (𝟙 _ ≫ g ≫ Groupoid.inv (𝟙 _)) * (1 : G)⁻¹ = fV g
      simp

/-- The stable path traverses the actual right bridge and returns
along the actual left bridge. -/
def stablePath : Path (D.point false : X) (D.point false : X) :=
  (pV.map continuous_subtype_val).trans (pU.map continuous_subtype_val).symm

def stableClass : FundamentalGroup X (D.point false : X) :=
  Path.Homotopic.Quotient.mk (D.stablePath pU pV)

theorem extension_left_bridge :
    ((D.localData pU pV fU fV t hrel).extension D.openU D.openV D.cover).map
      ((FundamentalGroupoid.map (subsetToAmbient D.U)).map
        (Path.Homotopic.Quotient.mk pU)) = (1 : G) := by
  calc
    ((D.localData pU pV fU fV t hrel).extension D.openU D.openV D.cover).map
        ((FundamentalGroupoid.map (subsetToAmbient D.U)).map
          (Path.Homotopic.Quotient.mk pU)) =
        (D.localData pU pV fU fV t hrel).left.map (Path.Homotopic.Quotient.mk pU) :=
      extension_map_left D.U D.V (D.localData pU pV fU fV t hrel)
        D.openU D.openV D.cover (Path.Homotopic.Quotient.mk pU)
    _ = 1 := by
      change fU (D.leftConnector pU (D.pointU false) ≫ Path.Homotopic.Quotient.mk pU ≫
        Groupoid.inv (D.leftConnector pU (D.pointU true))) = 1
      rw [D.leftConnector_point pU false, D.leftConnector_point pU true]
      change fU (𝟙 _ ≫ Path.Homotopic.Quotient.mk pU ≫
        Groupoid.inv (Path.Homotopic.Quotient.mk pU)) = 1
      have hunit : fU (𝟙 (FundamentalGroupoid.mk (D.pointU false))) = 1 := fU.map_one
      simp [hunit]

theorem extension_right_bridge :
    ((D.localData pU pV fU fV t hrel).extension D.openU D.openV D.cover).map
      ((FundamentalGroupoid.map (subsetToAmbient D.V)).map
        (Path.Homotopic.Quotient.mk pV)) = t := by
  calc
    ((D.localData pU pV fU fV t hrel).extension D.openU D.openV D.cover).map
        ((FundamentalGroupoid.map (subsetToAmbient D.V)).map
          (Path.Homotopic.Quotient.mk pV)) =
        (D.localData pU pV fU fV t hrel).right.map (Path.Homotopic.Quotient.mk pV) :=
      extension_map_right D.U D.V (D.localData pU pV fU fV t hrel)
        D.openU D.openV D.cover (Path.Homotopic.Quotient.mk pV)
    _ = t := by
      change D.rightWeight t (FundamentalGroupoid.mk (D.pointV true)) *
        fV (D.rightConnector pV (D.pointV false) ≫ Path.Homotopic.Quotient.mk pV ≫
          Groupoid.inv (D.rightConnector pV (D.pointV true))) *
        (D.rightWeight t (FundamentalGroupoid.mk (D.pointV false)))⁻¹ = t
      have hw₀ : D.rightWeight t (FundamentalGroupoid.mk (D.pointV false)) = 1 :=
        D.rightWeight_on_component t false
          (FundamentalGroupoid.mk (D.pointV false)) (D.point false).property
      have hw₁ : D.rightWeight t (FundamentalGroupoid.mk (D.pointV true)) = t :=
        D.rightWeight_on_component t true
          (FundamentalGroupoid.mk (D.pointV true)) (D.point true).property
      rw [hw₀, hw₁, D.rightConnector_point pV false, D.rightConnector_point pV true]
      change t * fV (𝟙 _ ≫ Path.Homotopic.Quotient.mk pV ≫
        Groupoid.inv (Path.Homotopic.Quotient.mk pV)) * (1 : G)⁻¹ = t
      have hunit : fV (𝟙 (FundamentalGroupoid.mk (D.pointV false))) = 1 := fV.map_one
      simp [hunit]

theorem stableClass_expansion :
    D.stableClass pU pV =
      ((FundamentalGroupoid.map (subsetToAmbient D.V)).map
        (X := FundamentalGroupoid.mk (D.pointV false))
        (Y := FundamentalGroupoid.mk (D.pointV true))
        (Path.Homotopic.Quotient.mk pV :
          FundamentalGroupoid.mk (D.pointV false) ⟶
            FundamentalGroupoid.mk (D.pointV true)) :
          FundamentalGroupoid.mk (D.point false : X) ⟶
            FundamentalGroupoid.mk (D.point true : X)) ≫
        Groupoid.inv (((FundamentalGroupoid.map (subsetToAmbient D.U)).map
          (X := FundamentalGroupoid.mk (D.pointU false))
          (Y := FundamentalGroupoid.mk (D.pointU true))
          (Path.Homotopic.Quotient.mk pU :
            FundamentalGroupoid.mk (D.pointU false) ⟶
              FundamentalGroupoid.mk (D.pointU true))) :
            FundamentalGroupoid.mk (D.point false : X) ⟶
              FundamentalGroupoid.mk (D.point true : X)) := rfl

theorem extensionHom_stable :
    D.extensionHom pU pV fU fV t hrel (D.stableClass pU pV) = t := by
  unfold extensionHom
  rw [D.stableClass_expansion pU pV, homOfFunctor_trans_inv,
    D.extension_left_bridge pU pV fU fV t hrel,
    D.extension_right_bridge pU pV fU fV t hrel]
  simp
  rfl

end Data
end RauzyN4.AnnularTwoComponentCover
