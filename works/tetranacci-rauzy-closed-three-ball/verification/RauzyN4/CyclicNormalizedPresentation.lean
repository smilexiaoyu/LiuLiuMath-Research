import RauzyN4.OrdinarySourcePresentation

/-! Normalize only the supplementary cyclic factors by their ACTUAL image
subgroups. Original terminal groups are not quotiented or replaced. The
canonical map from the paid raw source and its evaluation commute exactly. -/
noncomputable section
open Set Monoid
namespace RauzyN4.CyclicNormalizedPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {I G:Type}[Group G](A:I→Type)[∀i,Group (A i)]
variable {m:ℕ}(f:∀i,A i→*G)(ell:Fin m→G)

def Factor:I⊕Fin m→Type
  | .inl i=>A i
  | .inr j=>(OrdinarySourcePresentation.cyclicMap (ell j)).range

instance factorGroup(j:I⊕Fin m):Group (Factor A ell j):=by
  cases j with
  | inl i=>exact inferInstanceAs (Group (A i))
  | inr j=>exact inferInstanceAs (Group (OrdinarySourcePresentation.cyclicMap (ell j)).range)

def factorMap:∀j,Factor A ell j→*G
  | .inl i=>f i
  | .inr j=>(OrdinarySourcePresentation.cyclicMap (ell j)).range.subtype

abbrev Source:=CoprodI (Factor A ell)

def evaluation:Source A ell→*G:=CoprodI.lift (factorMap A f ell)

def factorNormalization:∀j,OrdinarySourcePresentation.Factor A m j→*Factor A ell j
  | .inl i=>MonoidHom.id (A i)
  | .inr j=>(OrdinarySourcePresentation.cyclicMap (ell j)).rangeRestrict

def normalize:OrdinarySourcePresentation.Source A m→*Source A ell:=
  CoprodI.lift (fun j=>(CoprodI.of (i:=j)).comp (factorNormalization A ell j))

theorem evaluation_normalize (x:OrdinarySourcePresentation.Source A m):
    evaluation A f ell (normalize A ell x)=OrdinarySourcePresentation.evaluation A f ell x := by
  have he:(evaluation A f ell).comp (normalize A ell)=OrdinarySourcePresentation.evaluation A f ell:=by
    ext j x
    cases j <;> rfl
  exact DFunLike.congr_fun he x

theorem normalize_surjective:Function.Surjective (normalize A ell) := by
  intro y
  induction y using CoprodI.induction_on with
  | one=>exact ⟨1,map_one _⟩
  | of j x=>
    cases j with
    | inl i=>exact ⟨OrdinarySourcePresentation.componentOf A m i x,rfl⟩
    | inr j=>
      obtain ⟨z,hz⟩:=x.property
      refine ⟨OrdinarySourcePresentation.cyclicOf A m j z,?_⟩
      change CoprodI.of (i:=Sum.inr j) ((OrdinarySourcePresentation.cyclicMap (ell j)).rangeRestrict z)=
        CoprodI.of (i:=Sum.inr j) x
      exact congrArg (CoprodI.of (M:=Factor A ell) (i:=Sum.inr j)) (Subtype.ext hz)
  | mul x y hx hy=>
    obtain ⟨a,rfl⟩:=hx;obtain ⟨b,rfl⟩:=hy
    exact ⟨a*b,map_mul _ _ _⟩

theorem factorMap_injective (hf:∀i,Function.Injective (f i))(j:I⊕Fin m):
    Function.Injective (factorMap A f ell j) := by
  cases j with
  | inl i=>exact hf i
  | inr j=>exact Subtype.val_injective

theorem evaluation_surjective
    (hgen:Subgroup.closure (OrdinarySourcePresentation.generators A f ell)=⊤):
    Function.Surjective (evaluation A f ell) := by
  intro g
  obtain ⟨x,hx⟩:=OrdinarySourcePresentation.evaluation_surjective A f ell hgen g
  exact ⟨normalize A ell x,(evaluation_normalize A f ell x).trans hx⟩

theorem raw_kernel_exact_comap :
    (OrdinarySourcePresentation.evaluation A f ell).ker=
      (evaluation A f ell).ker.comap (normalize A ell) := by
  ext x
  change OrdinarySourcePresentation.evaluation A f ell x=1 ↔
    evaluation A f ell (normalize A ell x)=1
  rw [evaluation_normalize]

def relationNormalization:(OrdinarySourcePresentation.evaluation A f ell).ker→*
    (evaluation A f ell).ker where
  toFun x:=⟨normalize A ell x.val,(evaluation_normalize A f ell x.val).trans x.property⟩
  map_one':=Subtype.ext (map_one _)
  map_mul' x y:=Subtype.ext (map_mul _ _ _)

theorem relationNormalization_surjective:Function.Surjective (relationNormalization A f ell) := by
  intro y
  obtain ⟨x,hx⟩:=normalize_surjective A ell y.val
  have hker:OrdinarySourcePresentation.evaluation A f ell x=1:=by
    rw [←evaluation_normalize,hx];exact y.property
  exact ⟨⟨x,hker⟩,Subtype.ext hx⟩

end RauzyN4.CyclicNormalizedPresentation
