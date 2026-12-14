import LiuLiuMath.CRC.VTileCumulative

/-! # Minimality from recurrence in the substitution language -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [Finite A] {S : RealSubstitution A}

lemma match_window (prim : Primitive S.σ) (x y : Subshift S.σ) (k : ℕ) :
    ∃ n : ℤ, ∀ j : ℤ, -(k:ℤ) ≤ j → j < k → (translate x n).val j = y.val j := by
  let w := List.ofFn (fun i : Fin (k+k) => y.val (-(k:ℤ) + i.val))
  have hw : Spells y.val (-(k:ℤ)) w := by intro i _; simp [w]
  obtain ⟨N,hN⟩ := recurrence prim (y.property _ _ hw)
  let r := List.ofFn (fun i : Fin N => x.val i.val)
  have hr : Spells x.val 0 r := by intro i _; simp [r]
  obtain ⟨l,s,e⟩ := hN r (x.property _ _ hr) (by simp [r])
  have hr' : (symbolic S.σ).Reads x (l ++ (w ++ s)) := by
    rw [← List.append_assoc,e]
    exact reads_of_spells x r hr
  have hread := ((symbolic S.σ).reads_append _ _ _).mp hr'
  have h := spells_of_reads _ _ (((symbolic S.σ).reads_append _ _ _).mp hread.2).1
  refine ⟨(l.length : ℤ) + k,?_⟩
  intro j hj hj'
  let i := (j + k).toNat
  have hi : i < w.length := by rw [show w.length = k+k from List.length_ofFn]; unfold i; omega
  have hx := h i hi
  have hy := hw i hi
  rw [iterate_val] at hx
  change x.val (j + (l.length + (k:ℤ))) = _
  rw [show j + (l.length + (k:ℤ)) = 0 + i + l.length by unfold i; omega,hx,← hy]
  exact congrArg y.val (by unfold i; omega)

variable [TopologicalSpace A] [DiscreteTopology A] {v : Flow ℝ S.hull}

omit [DiscreteTopology A] in
lemma translates_tendsto (prim : Primitive S.σ) (x y : Subshift S.σ) :
    ∃ n : ℕ → ℤ, Tendsto (fun k => translate x (n k)) atTop (𝓝 y) := by
  choose n hn using match_window prim x y
  have hi : IsInducing (fun z : Subshift S.σ => z.val) := ⟨rfl⟩
  refine ⟨n,hi.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ?_)⟩
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (j.natAbs+1)] with k hk
  exact (hn k j (by omega) (by omega)).symm

theorem minimal (hv : S.Physical v) (prim : Primitive S.σ) (p : S.hull) :
    DenseRange (fun t => v t p) := by
  obtain ⟨u,_,⟨x,hx,_⟩,_⟩ := center hv p
  intro q
  obtain ⟨y,t,rfl⟩ := arc_surjective (symbolic S.σ).shift S.physicalRoof q
  obtain ⟨n,hn⟩ := translates_tendsto prim x y
  have hc : Continuous (fun z => arc (symbolic S.σ).shift S.physicalRoof z t) :=
    (continuous_arc _ _).comp (continuous_id.prodMk continuous_const)
  apply mem_closure_of_tendsto ((hc.tendsto y).comp hn)
  refine Eventually.of_forall fun k => ?_
  refine ⟨t.val * S.ℓ ((translate x (n k)).val 0) + (cumulative S x (n k) + u),?_⟩
  simp only [Function.comp_apply,v.map_add,hx,move_cumulative hv]
  exact hv _ _

end LiuLiuMath.CRC.RealSubstitution.VTile
