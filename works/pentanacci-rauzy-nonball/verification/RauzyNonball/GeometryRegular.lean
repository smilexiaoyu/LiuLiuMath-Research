import RauzyNonball.GeometryTiling
import RauzyNonball.ModelCylinders

/-! Standard cylinders are closures of their ambient interiors. -/

open scoped BigOperators Topology

namespace RauzyNonball.Geometry
open Set Filter Function

noncomputable section
variable {n : ℕ}

theorem cylinder_regular_of_interior (hn : 0 < n) (hI : (interior (fullTile n)).Nonempty)
    (w : List Bool) : cylinder n w ⊆ closure (interior (cylinder n w)) := by
  obtain ⟨q,hq⟩ := hI
  rintro _ ⟨a,⟨ha,hw⟩,rfl⟩
  let F (k : ℕ) (x : Plane n) := (∑ j ∈ Finset.range k, digitTerm n a j) + (H n ^ (k+1)) x
  have hF (k : ℕ) (hk : w.length ≤ k) : F k '' fullTile n ⊆ cylinder n w := by
    change (fun x => (∑ j ∈ Finset.range k, digitTerm n a j) + (H n^(k+1)) x) '' fullTile n ⊆ _
    rw [← cylinder_reset_affine hn ha k]
    exact reset_cylinder_subset hw k hk
  have hop (k : ℕ) : IsOpenMap (F k) :=
    (Homeomorph.addLeft _).isOpenMap.comp (H_pow_open n (k+1))
  have interiorF (k : ℕ) (hk : w.length ≤ k) : F k q ∈ interior (cylinder n w) :=
    interior_mono (hF k hk) ((hop k).image_interior_subset _ ⟨q,hq,rfl⟩)
  have hs : Tendsto (fun k => F k q) atTop (𝓝 (address n a)) := by
    have hpow := (summable_norm_orbit hn q).tendsto_atTop_zero
    have h0 : Tendsto (fun k => (H n ^ k) q) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hpow
    simpa [F] using (hasSum_address hn a).tendsto_sum_nat.add (h0.comp (tendsto_add_atTop_nat 1))
  exact mem_closure_of_tendsto hs (eventually_atTop.mpr ⟨w.length,interiorF⟩)

theorem closure_interior_cylinder {p : ℕ} (hp : 0 < p) (w : List Bool) :
    closure (interior (cylinder (p+1) w)) = cylinder (p+1) w :=
  Subset.antisymm (closure_minimal interior_subset (isClosed_cylinder (Nat.succ_pos p) w))
    (cylinder_regular_of_interior (Nat.succ_pos p) (interior_fullTile_nonempty hp) w)

#print axioms closure_interior_cylinder
end
end RauzyNonball.Geometry
