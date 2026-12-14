import LiuLiuMath.CRC.VTileBase

/-! # Persistence of a tile near a point of the suspension -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

/-- Nearby suspension points have a nearby vertex with the same symbol.
The two alternatives in U handle the two representatives of the seam. -/
lemma near_origin (hv : S.Physical v) (x : Subshift S.σ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (S.origin x), ∃ s, S.At v p s (x.val 0) ∧ |s| < ε := by
  let D := (symbolic S.σ).shift
  let F (q : Subshift S.σ × unitInterval) := arc D S.physicalRoof q.1 q.2
  let L (q : Subshift S.σ × unitInterval) := S.ℓ (q.1.val 0)
  let d (q : Subshift S.σ × unitInterval) := q.2.val * L q
  let U : Set (Subshift S.σ × unitInterval) :=
    {q | q.1.val 0 = x.val 0 ∧ d q < ε} ∪
    {q | (D q.1).val 0 = x.val 0 ∧ L q - d q < ε}
  have cF : Continuous F := continuous_arc _ _
  have cL : Continuous L := S.physicalRoof.cont.comp continuous_fst
  have cd : Continuous d := (continuous_subtype_val.comp continuous_snd).mul cL
  have ho : IsOpen U := by
    have hos := isOpen_discrete ({x.val 0} : Set A)
    exact ((hos.preimage ((coord 0).comp continuous_fst)).inter
      (isOpen_lt cd continuous_const)).union
      ((hos.preimage ((coord 0).comp ((continuous_shift S.σ).comp continuous_fst))).inter
        (isOpen_lt (cL.sub cd) continuous_const))
  have fiber : ∀ q, F q = S.origin x → q ∈ U := by
    rintro ⟨z,t⟩ h
    change arc D S.physicalRoof z t = S.origin x at h
    rcases t.property.2.eq_or_lt with ht|ht
    · have e : t = 1 := Subtype.ext ht
      rw [e,seam] at h
      have hz : D z = x := origin_injective S h
      right
      exact ⟨by change (D z).val 0 = _; rw [hz],by simpa [d,L,e] using he⟩
    · have h' := (hv z t).trans h
      obtain ⟨ez,hz⟩ := no_return hv (mul_nonneg t.property.1 (S.pos _).le)
        (mul_lt_of_lt_one_left (S.pos _) ht) h'
      left
      exact ⟨by change z.val 0 = _; rw [hz],ez.trans_lt he⟩
  have hn : S.origin x ∈ (F '' Uᶜ)ᶜ := by
    rintro ⟨q,hq,heq⟩
    exact hq (fiber q heq)
  filter_upwards [(cF.isClosedMap _ ho.isClosed_compl).isOpen_compl.mem_nhds hn] with p hp
  obtain ⟨z,t,rfl⟩ := arc_surjective D S.physicalRoof p
  have hu : (z,t) ∈ U := by
    by_contra hn'
    exact hp ⟨(z,t),hn',rfl⟩
  change ∃ s, S.At v (arc (symbolic S.σ).shift S.physicalRoof z t) s _ ∧ _
  rw [← hv z t]
  have hle := mul_le_of_le_one_left (S.pos (z.val 0)).le t.property.2
  have hnn := mul_nonneg t.property.1 (S.pos (z.val 0)).le
  rcases hu with ⟨hz,hd⟩|⟨hz,hd⟩
  · refine ⟨-(t.val * S.ℓ (z.val 0)),⟨z,?_,hz⟩,?_⟩
    · rw [← v.map_add,neg_add_cancel,v.map_zero_apply]
    · rw [abs_neg,abs_of_nonneg hnn]
      exact hd
  · refine ⟨S.ℓ (z.val 0) - t.val * S.ℓ (z.val 0),⟨D z,?_,hz⟩,?_⟩
    · rw [← v.map_add,sub_add_cancel,step hv]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hd

theorem localMatch (hv : S.Physical v) {p : S.hull} {u : ℝ} {a : A}
    (hu : S.At v p u a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 p, ∃ w, S.At v y w a ∧ |w-u| < ε := by
  obtain ⟨x,hx,rfl⟩ := hu
  have ht : Tendsto (v u) (𝓝 p) (𝓝 (S.origin x)) := hx ▸ (v.continuous_toFun u).tendsto p
  filter_upwards [ht.eventually (near_origin hv x ε he)] with y hy
  obtain ⟨s,⟨z,hz,ha⟩,hs⟩ := hy
  exact ⟨s+u,⟨z,by rw [v.map_add,hz],ha⟩,by rwa [add_sub_cancel_right]⟩

end LiuLiuMath.CRC.RealSubstitution.VTile
