import RauzyN4.MaximumNerveRegions

/-! Global ambient homotopies for a dominated nerve vertex. The formulas
are defined on ALL coordinate vectors, not just on the allowed region. This
extra fact is what later permits a genuine all-source extension via Urysohn. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.MaxNerve
set_option maxHeartbeats 3000000
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private theorem raise_without_a (a b : V) (t : unitInterval) (x : Weights (V := V))
    (s : Finset V) (ha : a∉s) (hs : ∀ v,v∉s → x v<top x) :
    ∀ v,v∉s → raise a b t x v<top (raise a b t x) := by
  intro v hv
  rw [top_raise]
  by_cases hb : v=b
  · subst v
    simp only [raise,ite_true]
    exact mix_lt t (hs b hv) (max_lt (hs a ha) (hs b hv))
  · simpa only [raise,if_neg hb] using hs v hv

private theorem fall_without_a {a b : V} (hab : a≠b) (t : unitInterval)
    (x : Weights (V := V)) (s : Finset V) (ha : a∉s) (hs : ∀ v,v∉s → x v<top x) :
    ∀ v,v∉s → fall a b t x v<top (fall a b t x) := by
  intro v hv
  rw [top_fall hab]
  by_cases hva : v=a
  · subst v
    simp only [fall,ite_true]
    exact mix_lt t (hs a ha) ((low_lt x a).trans (hs a ha))
  · simp only [fall,if_neg hva]
    simpa only [top_raise] using raise_without_a a b 1 x s ha hs v hv

theorem raise_region {F : NerveCollapse.Faces V} {a b : V} (h : NerveCollapse.StepOK F a b)
    (t : unitInterval) {x : Weights (V := V)} (hx : x∈region F) : raise a b t x∈region F := by
  obtain ⟨s,hs,hx⟩ := hx
  by_cases ha : a∈s
  · refine ⟨insert b s,(h.2 s hs ha).1,?_⟩
    intro v hv
    have hb : v≠b := by intro he;subst v;exact hv (Finset.mem_insert_self _ _)
    have hvs : v∉s := fun hh => hv (Finset.mem_insert_of_mem hh)
    simpa only [top_raise,raise,if_neg hb] using hx v hvs
  · exact ⟨s,hs,raise_without_a a b t x s ha hx⟩

theorem fall_region {F : NerveCollapse.Faces V} {a b : V} (h : NerveCollapse.StepOK F a b)
    (t : unitInterval) {x : Weights (V := V)} (hx : x∈region F) : fall a b t x∈region F := by
  obtain ⟨s,hs,hx⟩ := hx
  by_cases ha : a∈s
  · refine ⟨insert b s,(h.2 s hs ha).1,?_⟩
    intro v hv
    have hb : v≠b := by intro he;subst v;exact hv (Finset.mem_insert_self _ _)
    have hvs : v∉s := fun hh => hv (Finset.mem_insert_of_mem hh)
    have hva : v≠a := by intro he;subst v;exact hvs ha
    simpa only [top_fall h.1,fall,if_neg hva,raise,if_neg hb] using hx v hvs
  · exact ⟨s,hs,fall_without_a h.1 t x s ha hx⟩

theorem fall_one_removed {F : NerveCollapse.Faces V} {a b : V} (h : NerveCollapse.StepOK F a b)
    {x : Weights (V := V)} (hx : x∈region F) : fall a b 1 x∈region (NerveCollapse.remove F a) := by
  obtain ⟨s,hs,hx⟩ := hx
  by_cases ha : a∈s
  · refine ⟨(insert b s).erase a,Finset.mem_filter.mpr ⟨(h.2 s hs ha).2,by simp⟩,?_⟩
    intro v hv
    rw [top_fall h.1]
    by_cases hva : v=a
    · subst v
      simp only [fall,ite_true,mix_one]
      exact (low_lt x a).trans_le (le_top x a)
    · have hnot : v∉insert b s := by intro hh;exact hv (Finset.mem_erase.mpr ⟨hva,hh⟩)
      have hvb : v≠b := by intro he;subst v;exact hnot (Finset.mem_insert_self _ _)
      have hvs : v∉s := fun hh => hnot (Finset.mem_insert_of_mem hh)
      simpa only [fall,if_neg hva,raise,if_neg hvb] using hx v hvs
  · exact ⟨s,Finset.mem_filter.mpr ⟨hs,ha⟩,fall_without_a h.1 1 x s ha hx⟩

theorem region_remove_subset (F : NerveCollapse.Faces V) (a : V) :
    region (NerveCollapse.remove F a) ⊆ region F := by
  rintro x ⟨s,hs,hx⟩
  exact ⟨s,(Finset.mem_filter.mp hs).1,hx⟩

theorem continuous_raise (a b : V) : Continuous (fun tx : unitInterval × Weights (V := V) => raise a b tx.1 tx.2) := by
  apply continuous_pi
  intro v
  have hc (w : V) : Continuous (fun tx : unitInterval × Weights (V := V) => tx.2 w) :=
    (continuous_apply w).comp continuous_snd
  have ht : Continuous (fun tx : unitInterval × Weights (V := V) => (tx.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  by_cases hv : v=b
  · subst v
    simp only [raise,ite_true,mix]
    exact ((continuous_const.sub ht).mul (hc b)).add (ht.mul ((hc a).max (hc b)))
  · simpa only [raise,if_neg hv] using hc v

def raisedMap (a b : V) : C(Weights (V := V),Weights (V := V)) :=
  ⟨raise a b 1,(continuous_raise a b).comp (continuous_const.prodMk continuous_id)⟩

def raisingHomotopy (a b : V) :
    (ContinuousMap.id (Weights (V := V))).Homotopy (raisedMap a b) where
  toFun tx := raise a b tx.1 tx.2
  continuous_toFun := continuous_raise a b
  map_zero_left := by
    intro x;funext v
    by_cases hv : v=b
    · subst v;simp [raise,mix]
    · simp [raise,hv]
  map_one_left := fun _ => rfl

theorem continuous_fall (a b : V) : Continuous (fun tx : unitInterval × Weights (V := V) => fall a b tx.1 tx.2) := by
  apply continuous_pi
  intro v
  have hc : Continuous (fun tx : unitInterval × Weights (V := V) => tx.2 a) :=
    (continuous_apply a).comp continuous_snd
  have ht : Continuous (fun tx : unitInterval × Weights (V := V) => (tx.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  by_cases hv : v=a
  · subst v
    simp only [fall,ite_true,mix]
    exact ((continuous_const.sub ht).mul hc).add (ht.mul (continuous_low.comp continuous_snd))
  · simp only [fall,if_neg hv]
    exact (continuous_apply v).comp ((raisedMap a b).continuous.comp continuous_snd)

def foldedMap (a b : V) : C(Weights (V := V),Weights (V := V)) :=
  ⟨fall a b 1,(continuous_fall a b).comp (continuous_const.prodMk continuous_id)⟩

def fallingHomotopy {a b : V} (hab : a≠b) : (raisedMap a b).Homotopy (foldedMap a b) where
  toFun tx := fall a b tx.1 tx.2
  continuous_toFun := continuous_fall a b
  map_zero_left := by
    intro x;funext v
    by_cases hv : v=a
    · subst v;simp [fall,raisedMap,raise,hab,mix]
    · simp [fall,raisedMap,hv]
  map_one_left := fun _ => rfl

def foldingHomotopy {F : NerveCollapse.Faces V} {a b : V} (h : NerveCollapse.StepOK F a b) :
    (ContinuousMap.id (Weights (V := V))).Homotopy (foldedMap a b) :=
  (raisingHomotopy a b).trans (fallingHomotopy h.1)

theorem folding_preserves {F : NerveCollapse.Faces V} {a b : V} (h : NerveCollapse.StepOK F a b)
    {x : Weights (V := V)} (hx : x∈region F) (t : unitInterval) : foldingHomotopy h (t,x)∈region F := by
  rw [foldingHomotopy,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact raise_region h _ hx
  · exact fall_region h _ hx

end RauzyN4.MaxNerve
