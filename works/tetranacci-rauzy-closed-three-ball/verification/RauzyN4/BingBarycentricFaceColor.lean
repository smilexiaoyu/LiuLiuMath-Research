import DifferentialGeometry.Topology.PiecewiseLinear.Derived

/-!
Research candidate; native elaboration and foundation audit are pending.

The original faces represented by vertices in one barycentric simplex
form an actual inclusion chain. Equal face cardinality therefore forces
the same original face. This pays the combinatorial separation used by
dimension coloring; no pre-existing coloring is supplied as an input.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBarycentricFaceColor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Two equal-dimensional original faces cannot supply distinct vertices
to the same actual barycentric simplex. -/
theorem eq_of_same_card_centroids_mem_barycentric_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hu : u ∈ (barycentricSubdivision K).faces)
    (hsu : s.centroid ℝ id ∈ u) (htu : t.centroid ℝ id ∈ u)
    (hcard : s.card = t.card) : s = t := by
  classical
  obtain ⟨d, hd, _hne, huEq⟩ := hu
  rw [huEq] at hsu htu
  obtain ⟨s', hs', hcs⟩ := Finset.mem_image.mp hsu
  obtain ⟨t', ht', hct⟩ := Finset.mem_image.mp htu
  have hsinj : s' = s :=
    injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
      (hd.mem_faces hs') hs hcs
  have htinj : t' = t :=
    injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
      (hd.mem_faces ht') ht hct
  subst s'
  subst t'
  rcases hd.subset_or_subset hs' ht' with hst | hts
  · exact Finset.eq_of_subset_of_card_le hst hcard.ge
  · exact (Finset.eq_of_subset_of_card_le hts hcard.le).symm

end RauzyN4.BingBarycentricFaceColor
