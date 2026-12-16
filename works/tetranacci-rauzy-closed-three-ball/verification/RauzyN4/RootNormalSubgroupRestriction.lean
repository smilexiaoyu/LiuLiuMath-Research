import RauzyN4.RootNormalSubgroupTransport

/-! Pull the same root-normal subgroup back through an injective actual
carrier inclusion once its support in that carrier has been proved.
The resulting subgroup is literally a comap, not an unrelated choice.
The support and injectivity hypotheses are explicit here; the intended
geometric consumer must pay them using its actual compression maps. -/

noncomputable section
open Set
open scoped ContinuousMap

namespace RauzyN4.RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u v w

private theorem normal_range_comp_surjective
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

/-- Restrict the carrier while retaining the actual original subgroup.
The required support is in the literal inclusion map's range. -/
def Data.restrict {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) (hSD : S ⊆ D) (hDC : D ⊆ C)
    (hinj : Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)))
    (hsupport : d.subgroup ≤
      (FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)).range) :
    Data hSD (hDC.trans hCU) b := by
  let j := FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)
  let K := d.subgroup.comap j
  let f : K →* d.subgroup := {
    toFun := fun x => ⟨j x.val, x.property⟩
    map_one' := Subtype.ext (map_one j)
    map_mul' := fun x y => Subtype.ext (map_mul j x.val y.val)
  }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hinj
      exact congrArg Subtype.val hxy
    · intro y
      obtain ⟨x, hx⟩ := hsupport y.property
      have hxK : x ∈ K := by
        change j x ∈ d.subgroup
        exact hx.symm ▸ y.property
      exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
  let e : K ≃* d.subgroup := MulEquiv.ofBijective f hf
  let qC := FundamentalGroup.map (ContinuousMap.inclusion hCU) (Set.inclusion hSC b)
  let qD := FundamentalGroup.map (ContinuousMap.inclusion (hDC.trans hCU))
    (Set.inclusion hSD b)
  have hend : qC.comp j = qD := by
    apply MonoidHom.ext
    intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  have hback (a : d.subgroup) : j (e.symm a).val = a.val :=
    congrArg Subtype.val (e.apply_symm_apply a)
  refine {
    subgroup := K
    fg := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    root := e.symm.toMonoidHom.comp d.root
    root_exact := ?_
    normally_generated := normal_range_comp_surjective d.root d.normally_generated
      e.symm.toMonoidHom e.symm.surjective
    onto_end := ?_
    root_in_end := d.root_in_end
  }
  · apply MonoidHom.ext
    intro a
    apply hinj
    change j (e.symm (d.root a)).val =
      j (FundamentalGroup.map (ContinuousMap.inclusion hSD) b a)
    calc
      _ = (d.root a).val := hback (d.root a)
      _ = FundamentalGroup.map (ContinuousMap.inclusion hSC) b a :=
        DFunLike.congr_fun d.root_exact a
      _ = _ := by
        induction a using Path.Homotopic.Quotient.ind with
        | mk q => rfl
  · intro y
    obtain ⟨a, ha⟩ := d.onto_end y
    refine ⟨e.symm a, ?_⟩
    change qD (e.symm a).val = y
    calc
      _ = qC (j (e.symm a).val) :=
        (DFunLike.congr_fun hend (e.symm a).val).symm
      _ = qC a.val := congrArg qC (hback a)
      _ = y := ha

/-- The carrier restriction keeps precisely the actual preimage subgroup. -/
theorem Data.restrict_subgroup {hSC : S ⊆ C} {hCU : C ⊆ U} {b : S}
    (d : Data hSC hCU b) (hSD : S ⊆ D) (hDC : D ⊆ C)
    (hinj : Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)))
    (hsupport : d.subgroup ≤
      (FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)).range) :
    (d.restrict hSD hDC hinj hsupport).subgroup = d.subgroup.comap
      (FundamentalGroup.map (ContinuousMap.inclusion hDC) (Set.inclusion hSD b)) := rfl

end RauzyN4.RootNormalSubgroupTransport
