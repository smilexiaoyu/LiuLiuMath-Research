import RauzyN4.OriginalAllLoopTemplates
import RauzyN4.OriginalRootCofaceNeighborhoods

/-! Contractions transport to arbitrary original affine scales by an actual
homeomorphism of complete carriers. No inverse-image regularity of individual
loops is assumed, and every homotopy point stays in the scaled carrier. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
open Cofaces Cofaces.Faces
set_option maxHeartbeats 5000000

variable (E : ∀ i : CoId,Expanded i)

include E in
theorem coface_loops_null (i : CoId) {x : K i} (p : Path x x) : p.Homotopic (Path.refl x) := by
  let s : LoopIndex := ⟨i,x,p⟩
  obtain ⟨H,hH⟩ := all_original_coface_loops_fill E s
  refine ⟨{toFun := fun t => ⟨H t,hH t⟩
           continuous_toFun := H.continuous.subtype_mk _
           map_zero_left := fun t => Subtype.ext (H.apply_zero t)
           map_one_left := fun t => Subtype.ext (H.apply_one t)
           prop' := fun t y hy => Subtype.ext (H.prop' t y hy)}⟩

variable (i : CoId) (n : ℕ) (b : Z4)

def affineValue (x : R4) : R4 := (H^[n]) (proj b+x)
def affineCarrier : Set R4 := affineValue n b '' K i

theorem affineValue_continuous : Continuous (affineValue n b) :=
  (continuous_H.iterate n).comp (continuous_const.add continuous_id)

theorem affineValue_injective {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane)
    (he : affineValue n b x=affineValue n b y) : x=y := by
  have hxp : proj b+x ∈ stablePlane := by
    change total (proj b+x)=0
    have hp : total (proj b)=0 := total_P _
    have hx0 : total x=0 := hx
    rw [total_add,hp,hx0,add_zero]
  have hyp : proj b+y ∈ stablePlane := by
    change total (proj b+y)=0
    have hp : total (proj b)=0 := total_P _
    have hy0 : total y=0 := hy
    rw [total_add,hp,hy0,add_zero]
  exact add_left_cancel (H_iterate_injective n hxp hyp he)

def affineMap : C(K i,affineCarrier i n b) where
  toFun x := ⟨affineValue n b x.val,x.val,x.property,rfl⟩
  continuous_toFun := ((affineValue_continuous n b).comp continuous_subtype_val).subtype_mk _

theorem affineMap_bijective : Function.Bijective (affineMap i n b) := by
  constructor
  · intro x y he
    apply Subtype.ext
    exact affineValue_injective n b (carrier_plane _ x.property) (carrier_plane _ y.property)
      (congrArg Subtype.val he)
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

def affineHomeomorph : K i ≃ₜ affineCarrier i n b := by
  letI : CompactSpace (K i) := isCompact_iff_compactSpace.mp (K_compact i)
  exact Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (affineMap i n b) (affineMap_bijective i n b))
    (affineMap i n b).continuous (affineMap i n b).continuous.isClosedMap

include E in
theorem affine_loops_null {x : affineCarrier i n b} (p : Path x x) : p.Homotopic (Path.refl x) := by
  let e := affineHomeomorph i n b
  have h := coface_loops_null E i (p.map e.symm.continuous)
  have hh := PathWords.homotopic_cast (h.map (e : C(K i,affineCarrier i n b)))
    (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm
  have hp : ((p.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=p := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)
  have hr : ((Path.refl (e.symm x)).map e.continuous).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=Path.refl x := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply x
  rwa [hp,hr] at hh

end RauzyN4.Coloured.Common.OriginalLC1
