import RauzyN4.R148ActualSingletonIncidence
import RauzyN4.RootComplementTopology

/-!
Every actual incident-tile graph remains root-edge connected after deleting
its central tile.  If an edge difference is balanced, the real point is a
translated singleton point, so its complete incidence is one of the six
certified stars.  The deleted-star routes then apply to the actual labels.
No topological disk, sphere, homology, or M0 premise occurs in this proof.
-/
noncomputable section
namespace RauzyN4.R148ActualExteriorIncidentConnectivity
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

open R148CarryCoordinates R148ExteriorSingletonStars R148ActualSingletonIncidence

theorem mem_tile_sub_translation (x : R4) (t q : Z4) :
    x - latticeVec t ∈ translatedTile (q-t) ↔ x ∈ translatedTile q := by
  change (x-latticeVec t)-latticeVec (q-t) ∈ originalTile ↔
    x-latticeVec q ∈ originalTile
  rw [latticeVec_sub]
  have he : (x-latticeVec t)-(latticeVec q-latticeVec t) =
      x-latticeVec q := by abel
  rw [he]

theorem translated_singleton_incident_iff
    {x : R4} {t : Z4} {s : Fin 6} (ht : IsA3 t)
    (hp : x-latticeVec t = singletonPoint s) (q : Z4) :
    actualIncident x q ↔ q-t ∈ nativeStar s := by
  constructor
  · rintro ⟨hq, hx⟩
    apply (singletonPoint_mem_tile_iff s (IsA3_sub hq ht)).mp
    rw [← hp]
    exact (mem_tile_sub_translation x t q).mpr hx
  · intro hq
    have ha : IsA3 q := by
      have he : q-t+t = q := sub_add_cancel q t
      rw [← he]
      exact a3_add (nativeStar_a3 hq) ht
    refine ⟨ha, (mem_tile_sub_translation x t q).mp ?_⟩
    rw [hp]
    exact (singletonPoint_mem_tile_iff s (IsA3_sub ha ht)).mpr hq

theorem translated_star_label_incident
    {x : R4} {t : Z4} {s : Fin 6} (ht : IsA3 t)
    (hp : x-latticeVec t = singletonPoint s) (i : Fin 6) :
    actualIncident x (t+toNative (starLabel s i)) := by
  apply (translated_singleton_incident_iff ht hp _).mpr
  have he : t+toNative (starLabel s i)-t = toNative (starLabel s i) := by abel
  rw [he]
  exact (nativeStar_mem_iff s _).mpr ⟨i, rfl⟩

/-- An edge is a genuine root face between two noncentral incident tiles. -/
def actualExteriorAdj (central : Z4) (x : R4) (q r : Z4) : Prop :=
  actualIncident x q ∧ actualIncident x r ∧ q ≠ central ∧ r ≠ central ∧
    r-q ∈ twelveRoots

theorem deleted_member_edge_actual
    {x : R4} {t central : Z4} {s d : Fin 6}
    (ht : IsA3 t) (hp : x-latticeVec t = singletonPoint s)
    (hd : t+toNative (starLabel s d) = central)
    {a b : Z4} (hab : deletedMemberAdj s d a b) :
    actualExteriorAdj central x (t+toNative a) (t+toNative b) := by
  obtain ⟨i, j, rfl, rfl, hi, hj, hij⟩ := hab
  refine ⟨translated_star_label_incident ht hp i,
    translated_star_label_incident ht hp j, ?_, ?_, ?_⟩
  · intro he
    apply hi
    apply starLabel_injective s
    apply toNative_injective
    exact add_left_cancel (he.trans hd.symm)
  · intro he
    apply hj
    apply starLabel_injective s
    apply toNative_injective
    exact add_left_cancel (he.trans hd.symm)
  · have hr := ((nonSingletonAdj_symm s i j).mp hij).2
    change toNative (starLabel s j-starLabel s i) ∈ twelveRoots at hr
    rw [toNative_sub] at hr
    have he : (t+toNative (starLabel s j))-(t+toNative (starLabel s i)) =
        toNative (starLabel s j)-toNative (starLabel s i) := by abel
    rwa [he]

theorem deleted_star_actual_route
    {x : R4} {t central : Z4} {s d i j : Fin 6}
    (ht : IsA3 t) (hp : x-latticeVec t = singletonPoint s)
    (hd : t+toNative (starLabel s d) = central)
    (hi : i ≠ d) (hj : j ≠ d) :
    Relation.ReflTransGen (actualExteriorAdj central x)
      (t+toNative (starLabel s i)) (t+toNative (starLabel s j)) := by
  exact Relation.ReflTransGen.lift (fun a : Z4 => t+toNative a)
    (fun _ _ hab => deleted_member_edge_actual ht hp hd hab)
    (starLabel s i) (starLabel s j)
    (all36_deleted_member_route hi hj)

theorem incident_difference_neighbor
    {x : R4} {u v : Z4} (hu : actualIncident x u)
    (hv : actualIncident x v) (hne : u ≠ v) : Neighbor (v-u) := by
  refine ⟨IsA3_sub hv.1 hu.1, sub_ne_zero.mpr hne.symm, ?_⟩
  apply (contact_iff_intersection (v-u)).mpr
  exact ⟨x-latticeVec u, hu.2,
    (mem_tile_sub_translation x u v).mpr hv.2⟩

/-- A translated complete singleton star supplies all actual routes after
deleting whichever member happens to be the central tile. -/
theorem translated_singleton_actual_route
    {x : R4} {t central u v : Z4} {s : Fin 6}
    (ht : IsA3 t) (hp : x-latticeVec t = singletonPoint s)
    (hc : actualIncident x central) (hu : actualIncident x u)
    (hv : actualIncident x v) (hu0 : u ≠ central) (hv0 : v ≠ central) :
    Relation.ReflTransGen (actualExteriorAdj central x) u v := by
  obtain ⟨d, hd⟩ := (nativeStar_mem_iff s (central-t)).mp
    ((translated_singleton_incident_iff ht hp central).mp hc)
  obtain ⟨i, hi⟩ := (nativeStar_mem_iff s (u-t)).mp
    ((translated_singleton_incident_iff ht hp u).mp hu)
  obtain ⟨j, hj⟩ := (nativeStar_mem_iff s (v-t)).mp
    ((translated_singleton_incident_iff ht hp v).mp hv)
  have hd' : t+toNative (starLabel s d) = central := by rw [hd]; abel
  have hi' : t+toNative (starLabel s i) = u := by rw [hi]; abel
  have hj' : t+toNative (starLabel s j) = v := by rw [hj]; abel
  have hid : i ≠ d := by
    intro h
    subst i
    exact hu0 (hi'.symm.trans hd')
  have hjd : j ≠ d := by
    intro h
    subst j
    exact hv0 (hj'.symm.trans hd')
  have hroute := deleted_star_actual_route ht hp hd' hid hjd
  rwa [hi', hj'] at hroute

/-- All actual points, all incident central tiles, and all noncentral
incident sources: the route uses only genuine twelve-root face edges. -/
theorem actual_noncentral_incident_route
    {x : R4} {central u v : Z4}
    (hc : actualIncident x central) (hu : actualIncident x u)
    (hv : actualIncident x v) (hu0 : u ≠ central) (hv0 : v ≠ central) :
    Relation.ReflTransGen (actualExteriorAdj central x) u v := by
  by_cases huv : u = v
  · subst v
    exact Relation.ReflTransGen.refl
  have hn := neighbor_mem_eighteen (incident_difference_neighbor hu hv huv)
  rw [shifts_split.1, Finset.mem_union] at hn
  rcases hn with hr | hb
  · exact Relation.ReflTransGen.single ⟨hu, hv, hu0, hv0, hr⟩
  · have hx : x-latticeVec u ∈ originalTile ∩ translatedTile (v-u) :=
      ⟨hu.2, (mem_tile_sub_translation x u v).mpr hv.2⟩
    rw [balanced_contact_eq_singleton hb] at hx
    have he : x-latticeVec u = balancedPoint (v-u) := Set.mem_singleton_iff.mp hx
    rw [← singletonRoot_native_range] at hb
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hb
    have hp : x-latticeVec u = singletonPoint s := by
      change x-latticeVec u = balancedPoint (toNative (singletonRoot s))
      rw [hs]
      exact he
    exact translated_singleton_actual_route hu.1 hp hc hu hv hu0 hv0

/-- A concrete finite carrier for all noncentral incident A3 sources. -/
def incidentSources (central : Z4) (x : R4) : Finset Z4 := by
  classical
  exact (eighteenShifts.image (fun d => central+d)).filter (actualIncident x)

theorem mem_incidentSources_iff
    {x : R4} {central q : Z4} (hc : actualIncident x central) :
    q ∈ incidentSources central x ↔ actualIncident x q ∧ q ≠ central := by
  classical
  constructor
  · intro hq
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨d, hd, hq⟩ := Finset.mem_image.mp hm
    refine ⟨hi, ?_⟩
    intro he
    have hz : central+d = central+0 := by simpa using hq.trans he
    exact (eighteen_a3_ne_zero hd).2 (add_left_cancel hz)
  · rintro ⟨hq, hne⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hq⟩
    apply Finset.mem_image.mpr
    refine ⟨q-central,
      neighbor_mem_eighteen (incident_difference_neighbor hc hq hne.symm), ?_⟩
    abel

def finiteRootEdge (C : Finset Z4) (u v : Z4) : Prop :=
  u ∈ C ∧ v ∈ C ∧ v-u ∈ twelveRoots

theorem finite_incident_source_route
    {x : R4} {central u v : Z4} (hc : actualIncident x central)
    (hu : u ∈ incidentSources central x) (hv : v ∈ incidentSources central x) :
    Relation.ReflTransGen (finiteRootEdge (incidentSources central x)) u v := by
  obtain ⟨hu, hu0⟩ := (mem_incidentSources_iff hc).mp hu
  obtain ⟨hv, hv0⟩ := (mem_incidentSources_iff hc).mp hv
  apply Relation.ReflTransGen.mono (fun a b hab => ?_)
    u v (actual_noncentral_incident_route hc hu hv hu0 hv0)
  exact ⟨(mem_incidentSources_iff hc).mpr ⟨hab.1, hab.2.2.1⟩,
    (mem_incidentSources_iff hc).mpr ⟨hab.2.1, hab.2.2.2.1⟩, hab.2.2.2.2⟩

/-- Stable-plane interface for the finite M0 gluing consumer. -/
theorem plane_finite_incident_source_route
    {x : stablePlane} {central u v : Z4} (hc : IsA3 central)
    (hxc : x ∈ planeTranslate central)
    (hu : u ∈ incidentSources central (x : R4))
    (hv : v ∈ incidentSources central (x : R4)) :
    Relation.ReflTransGen
      (finiteRootEdge (incidentSources central (x : R4))) u v :=
  finite_incident_source_route ⟨hc, hxc⟩ hu hv

end RauzyN4.R148ActualExteriorIncidentConnectivity
