import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import RauzyN4.BrownRadialSqueeze
import RauzyN4.BrownConjugate

/-! Actual local cell engulfing by ambient homeomorphisms. Compact
protected points are fixed exactly, not approximately; support lies in a
finite open cell. No annulus, Schoenflies or Brown theorem is an input. -/
noncomputable section
open Set Metric Topology Classical
namespace RauzyN4.BrownLocalEngulfing
open BrownRadialSqueeze BrownConjugate
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {X E:Type*}[TopologicalSpace X][T2Space X]
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

/-- A full Euclidean chart with exact open source and total Euclidean target. -/
structure Cell where
  coord:OpenPartialHomeomorph X E
  full:coord.target=univ

def Cell.region (c:Cell (X:=X) (E:=E)):Set X:=c.coord.source

theorem Cell.center_mem (c:Cell (X:=X) (E:=E)):c.coord.symm 0∈c.region:=
  c.coord.map_target (c.full.symm.subset (mem_univ _))

theorem shrink_to_neighborhood (c:Cell (X:=X) (E:=E))
    (K:Set X) (hK:IsCompact K) (hKC:K⊆c.region)
    (V:Set X) (hV:IsOpen V) (hz:c.coord.symm 0∈V):
    ∃h:X≃ₜX,EqOn h id c.regionᶜ ∧ h '' K⊆V:=by
  have hcK:IsCompact (c.coord '' K):=hK.image_of_continuousOn (c.coord.continuousOn.mono hKC)
  have hpre:IsOpen (c.coord.symm ⁻¹' V):=by
    have hc:Continuous c.coord.symm:=continuousOn_univ.mp (c.full ▸ c.coord.continuousOn_symm)
    exact hV.preimage hc
  obtain ⟨r,hr,hrV⟩:=Metric.isOpen_iff.mp hpre 0 hz
  obtain ⟨g,A,hA,hfix,_,hshrink⟩:=exists_squeeze (c.coord '' K) hcK (r/2) r (by linarith) (by linarith)
  let h:=conjugateHomeomorph c.coord g hA (by rw [c.full];exact subset_univ _) hfix
  refine ⟨h,?_,?_⟩
  · intro x hx
    exact conjugateMap_of_notMem c.coord g hx
  · rintro y ⟨x,hx,rfl⟩
    change conjugateMap c.coord g x∈V
    rw [conjugateMap_of_mem c.coord g (hKC hx)]
    exact hrV (hshrink ⟨c.coord x,⟨x,hx,rfl⟩,rfl⟩)

/-- Shrink a compact set into an open neighborhood, fixing a prescribed
compact subset of the small cell. The larger chart contains the small one. -/
theorem relative_engulf (small large:Cell (X:=X) (E:=E))
    (hSL:small.region⊆large.region)
    (P K:Set X) (hP:IsCompact P) (hPS:P⊆small.region)
    (hK:IsCompact K) (hKL:K⊆large.region):
    ∃h:X≃ₜX,EqOn h id P ∧ h '' K⊆small.region:=by
  let z:=small.coord.symm 0
  have hzS:z∈small.region:=small.center_mem
  have hzL:z∈large.region:=hSL hzS
  let t:E≃ₜE:=Homeomorph.addRight (-(large.coord z))
  let large0:Cell (X:=X) (E:=E):={
    coord:=large.coord.transHomeomorph t
    full:=by change t.symm ⁻¹' large.coord.target=univ;rw [large.full,preimage_univ] }
  have hreg:large0.region=large.region:=rfl
  have hzero:large0.coord.symm 0=z:=by
    change large.coord.symm (t.symm 0)=z
    have ht:t.symm 0=large.coord z:=by
      apply t.injective
      rw [t.apply_symm_apply]
      change (0:E)=large.coord z+(-large.coord z)
      simp
    rw [ht,large.coord.left_inv hzL]
  have hpre:IsOpen (large0.coord.symm ⁻¹' small.region):=by
    have hc:Continuous large0.coord.symm:=continuousOn_univ.mp
      (large0.full ▸ large0.coord.continuousOn_symm)
    exact small.coord.open_source.preimage hc
  obtain ⟨r,hr,hrS⟩:=Metric.isOpen_iff.mp hpre 0 (by change large0.coord.symm 0∈small.region;rw [hzero];exact hzS)
  let V:Set X:=large0.region∩large0.coord ⁻¹' ball (0:E) (r/2)
  have hV:IsOpen V:=large0.coord.isOpen_inter_preimage isOpen_ball
  have hzV:z∈V:=by
    refine ⟨hzL,?_⟩
    have he:large0.coord z=0:=by rw [←hzero,large0.coord.right_inv (large0.full.symm.subset (mem_univ _))]
    change large0.coord z∈ball (0:E) (r/2)
    rw [he,mem_ball_zero_iff,norm_zero];linarith
  obtain ⟨a,haFix,haP⟩:=shrink_to_neighborhood small P hP hPS V hV hzV
  have haL:MapsTo a large.region large.region:=by
    intro x hx
    by_contra hn
    have hns:a x∉small.region:=fun hs=>hn (hSL hs)
    have he:a (a x)=a x:=haFix hns
    have he':a x=x:=a.injective he
    exact hn (he'.symm ▸ hx)
  have hKa:IsCompact (large0.coord '' (a '' K)):=
    (hK.image a.continuous).image_of_continuousOn
      (large0.coord.continuousOn.mono (by rintro x ⟨y,hy,rfl⟩;exact haL (hKL hy)))
  obtain ⟨g,A,hA,hgFix,hgInner,hgK⟩:=exists_squeeze (large0.coord '' (a '' K)) hKa
    (r/2) r (by linarith) (by linarith)
  let b:=conjugateHomeomorph large0.coord g hA (by rw [large0.full];exact subset_univ _) hgFix
  let h:=a.trans (b.trans a.symm)
  refine ⟨h,?_,?_⟩
  · intro x hx
    have hp:=haP ⟨x,hx,rfl⟩
    have hb:b (a x)=a x:=by
      change conjugateMap large0.coord g (a x)=a x
      rw [conjugateMap_of_mem large0.coord g hp.1,hgInner (ball_subset_closedBall hp.2),id_eq,
        large0.coord.left_inv hp.1]
    change a.symm (b (a x))=x
    rw [hb,a.symm_apply_apply]
  · rintro y ⟨x,hx,rfl⟩
    have hb:b (a x)∈small.region:=by
      change conjugateMap large0.coord g (a x)∈small.region
      rw [conjugateMap_of_mem large0.coord g (haL (hKL hx))]
      exact hrS (hgK ⟨large0.coord (a x),⟨a x,⟨x,hx,rfl⟩,rfl⟩,rfl⟩)
    change a.symm (b (a x))∈small.region
    by_contra hn
    have he:a (a.symm (b (a x)))=a.symm (b (a x)):=haFix hn
    rw [a.apply_symm_apply] at he
    exact hn (he ▸ hb)

end RauzyN4.BrownLocalEngulfing
