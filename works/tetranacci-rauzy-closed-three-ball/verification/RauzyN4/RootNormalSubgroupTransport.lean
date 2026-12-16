import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A normally root-generated subgroup of an actual carrier group is
transported by a literal carrier inclusion.  Its new subgroup is the
actual image of the old subgroup.  No injectivity of either carrier map
to the ambient space is assumed or concluded. -/

noncomputable section
open Set
open scoped ContinuousMap

namespace RauzyN4.RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u v w

private theorem normal_range_comp
    {H : Type u} {G : Type v} {K : Type w}
    [Group H] [Group G] [Group K]
    (r : H →* G) (hn : Subgroup.normalClosure (Set.range r) = ⊤)
    (f : G →* K) (hf : Function.Surjective f) :
    Subgroup.normalClosure (Set.range (f.comp r)) = ⊤ := by
  change Subgroup.normalClosure (Set.range (f ∘ r)) = ⊤
  rw [Set.range_comp, ← Subgroup.map_normalClosure _ _ hf, hn]
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  exact Subgroup.mem_map.mpr ⟨x, by trivial, rfl⟩

variable {X : Type u} [TopologicalSpace X] {S C D U : Set X}

/-- All fields use the same actual root, carrier, ambient set and basepoint. -/
structure Data (hSC : S ⊆ C) (hCU : C ⊆ U) (b : S) where
  subgroup : Subgroup (FundamentalGroup C (Set.inclusion hSC b))
  [fg : Group.FG subgroup]
  root : FundamentalGroup S b →* subgroup
  root_exact : subgroup.subtype.comp root =
    FundamentalGroup.map (ContinuousMap.inclusion hSC) b
  normally_generated : Subgroup.normalClosure (Set.range root) = ⊤
  onto_end : Function.Surjective
    ((FundamentalGroup.map (ContinuousMap.inclusion hCU)
      (Set.inclusion hSC b)).domRestrict subgroup)
  root_in_end : Function.Injective
    (FundamentalGroup.map (ContinuousMap.inclusion (hSC.trans hCU)) b)

attribute [instance] Data.fg

theorem Data.end_triangle {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) :
    ((FundamentalGroup.map (ContinuousMap.inclusion hCU)
      (Set.inclusion hSC b)).domRestrict d.subgroup).comp d.root =
        FundamentalGroup.map (ContinuousMap.inclusion (hSC.trans hCU)) b := by
  change (FundamentalGroup.map (ContinuousMap.inclusion hCU)
    (Set.inclusion hSC b)).comp (d.subgroup.subtype.comp d.root) = _
  rw [d.root_exact]
  apply MonoidHom.ext
  intro a
  induction a using Path.Homotopic.Quotient.ind with
  | mk q => rfl

theorem Data.root_injective {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) : Function.Injective d.root := by
  intro a a' haa'
  apply d.root_in_end
  let q := (FundamentalGroup.map (ContinuousMap.inclusion hCU)
    (Set.inclusion hSC b)).domRestrict d.subgroup
  calc
    FundamentalGroup.map (ContinuousMap.inclusion (hSC.trans hCU)) b a =
        q (d.root a) := (DFunLike.congr_fun d.end_triangle a).symm
    _ = q (d.root a') := congrArg q haa'
    _ = FundamentalGroup.map (ContinuousMap.inclusion (hSC.trans hCU)) b a' :=
      DFunLike.congr_fun d.end_triangle a'

/-- Enlarge the actual carrier and take the actual image subgroup.
The entire old root subgroup is retained through the literal inclusion. -/
def Data.enlarge {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) (hCD : C ⊆ D) (hDU : D ⊆ U) :
    Data (hSC.trans hCD) hDU b := by
  let j := FundamentalGroup.map (ContinuousMap.inclusion hCD) (Set.inclusion hSC b)
  let p : d.subgroup →* FundamentalGroup D (Set.inclusion (hSC.trans hCD) b) :=
    j.comp d.subgroup.subtype
  let qC := FundamentalGroup.map (ContinuousMap.inclusion hCU) (Set.inclusion hSC b)
  let qD := FundamentalGroup.map (ContinuousMap.inclusion hDU)
    (Set.inclusion (hSC.trans hCD) b)
  have hroot : j.comp (FundamentalGroup.map (ContinuousMap.inclusion hSC) b) =
      FundamentalGroup.map (ContinuousMap.inclusion (hSC.trans hCD)) b := by
    apply MonoidHom.ext
    intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  have hend : qD.comp j = qC := by
    apply MonoidHom.ext
    intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  refine {
    subgroup := p.range
    fg := Group.fg_of_surjective p.rangeRestrict_surjective
    root := p.rangeRestrict.comp d.root
    root_exact := ?_
    normally_generated := normal_range_comp d.root d.normally_generated
      p.rangeRestrict p.rangeRestrict_surjective
    onto_end := ?_
    root_in_end := d.root_in_end
  }
  · change j.comp (d.subgroup.subtype.comp d.root) = _
    rw [d.root_exact]
    exact hroot
  · intro y
    obtain ⟨a, ha⟩ := d.onto_end y
    refine ⟨p.rangeRestrict a, ?_⟩
    change qD (j a.val) = y
    exact (DFunLike.congr_fun hend a.val).trans ha

/-- The subgroup chosen by `enlarge` is literally the image of the old one. -/
theorem Data.enlarge_subgroup {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) (hCD : C ⊆ D) (hDU : D ⊆ U) :
    (d.enlarge hCD hDU).subgroup =
      ((FundamentalGroup.map (ContinuousMap.inclusion hCD)
        (Set.inclusion hSC b)).comp d.subgroup.subtype).range := rfl

end RauzyN4.RootNormalSubgroupTransport
