import RauzyN4.R148CubicalCellSemantics

/-! Paths between points of chosen relatively open integer cubical cells.
A selected higher-dimensional cell connects to every selected incident cell,
even when the chosen family is the complement of a closed subcomplex. -/

noncomputable section
namespace RauzyN4.R148CubicalAtomPaths
open Set R148CubicalCellSemantics
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem andTrueParts {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

def centre (d : Z4) : R4 := fun k => (d k : ℝ)/2
def locus (S : Set Z4) : Set R4 := {x | atom x∈S}

private theorem even_atom {x : ℝ} {m : ℤ} (h : x=(m:ℝ)) : axisAtom x=2*m := by
  subst x
  simp [axisAtom]

private theorem odd_atom {x : ℝ} {m : ℤ} (lo : (m:ℝ)<x) (hi : x<(m:ℝ)+1) :
    axisAtom x=2*m+1 := by
  have hfloor : ⌊x⌋=m := Int.floor_eq_iff.mpr ⟨lo.le,hi⟩
  have hn : x≠(⌊x⌋:ℝ) := by rw [hfloor]; exact ne_of_gt lo
  rw [axisAtom,if_neg hn,hfloor]

private theorem positive_coordinate {u : ℤ} {x t : ℝ}
    (hx : ((u/2:ℤ):ℝ)≤x ∧ x≤(((u+1)/2:ℤ):ℝ))
    (ht : 0<t) (hu : t≤1) : axisAtom ((1-t)*x+t*((u:ℝ)/2))=u := by
  obtain ⟨m,h|h⟩ : ∃ m : ℤ, u=2*m ∨ u=2*m+1 := ⟨u/2,by omega⟩
  · subst u
    have lo : (2*m)/2=m := by omega
    have hi : (2*m+1)/2=m := by omega
    rw [lo,hi] at hx
    have e : x=(m:ℝ) := le_antisymm hx.2 hx.1
    apply even_atom
    rw [e]
    push_cast
    ring
  · subst u
    have lo : (2*m+1)/2=m := by omega
    have hi : (2*m+1+1)/2=m+1 := by omega
    rw [lo,hi] at hx
    push_cast at hx ⊢
    apply odd_atom
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx.2)]

theorem atom_centre (u : Z4) : atom (centre u)=u := by
  funext k
  have e := positive_coordinate (u := u k) (x := ((u k/2 : ℤ):ℝ)) (t := 1)
    ⟨le_rfl,by exact_mod_cast (show u k/2≤(u k+1)/2 by omega)⟩ (by norm_num) le_rfl
  simpa [atom,centre] using e

private def seg (x y : R4) : Path x y where
  toFun t := fun k => (1-(t:ℝ))*x k+(t:ℝ)*y k
  continuous_toFun := by fun_prop
  source' := by ext k; simp
  target' := by ext k; simp

theorem joined_to_cell {S : Set Z4} {x : R4} {u : Z4}
    (hx : atom x∈S) (hu : u∈S) (hi : subcell (atom x) u) : JoinedIn (locus S) x (centre u) := by
  refine ⟨seg x (centre u),?_⟩
  intro t
  by_cases h0 : (t:ℝ)=0
  · have eq : seg x (centre u) t=x := by ext k; simp [seg,h0]
    change atom (seg x (centre u) t)∈S
    rwa [eq]
  · have hp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm h0)
    have eq : atom (seg x (centre u) t)=u := by
      funext k
      apply positive_coordinate ((mem_closedCell x u).mpr hi k) hp t.property.2
    change atom (seg x (centre u) t)∈S
    rwa [eq]

theorem self_subcell (d : Z4) : subcell d d := by intro k; constructor <;> omega

def adjacent (u v : Z4) : Prop := subcell u v ∨ subcell v u
instance (u v : Z4) : Decidable (adjacent u v) := by unfold adjacent; infer_instance

theorem joined_centres {S : Set Z4} {u v : Z4}
    (hu : u∈S) (hv : v∈S) (h : adjacent u v) : JoinedIn (locus S) (centre u) (centre v) := by
  rcases h with a | a
  · exact joined_to_cell (by simpa only [atom_centre] using hu) hv (by simpa only [atom_centre] using a)
  · exact (joined_to_cell (by simpa only [atom_centre] using hv) hu
      (by simpa only [atom_centre] using a)).symm

noncomputable def walkOK (u : Z4) : List Z4 → Bool
  | [] => true
  | v::vs => decide (adjacent u v) && walkOK v vs

private theorem walk_joined (S : Set Z4) (L : List Z4) (u : Z4)
    (incl : ∀ x∈u::L, x∈S) (hok : walkOK u L=true) :
    ∀ v∈u::L, JoinedIn (locus S) (centre u) (centre v) := by
  induction L generalizing u with
  | nil =>
    intro v hv
    have eq : v=u := List.mem_singleton.mp hv
    subst v
    exact JoinedIn.refl (show atom (centre u)∈S by rw [atom_centre]; exact incl _ (by simp))
  | cons w ws ih =>
    obtain ⟨adj,ok⟩ := andTrueParts hok
    intro v hv
    rcases List.mem_cons.mp hv with eq | hv
    · subst v
      exact JoinedIn.refl (show atom (centre u)∈S by rw [atom_centre]; exact incl _ (by simp))
    · have step := joined_centres (incl u (by simp)) (incl w (by simp)) (of_decide_eq_true adj)
      exact step.trans (ih w (fun x hx => incl x (List.mem_cons_of_mem _ hx)) ok v hv)

/-- A certified incidence walk realizes an actual path through every point
of its open cubical locus, with endpoints inside the same locus. -/
theorem locus_pathConnected {S : Set Z4} {u : Z4} {L : List Z4}
    (members : ∀ v, v∈u::L ↔ v∈S) (ok : walkOK u L=true) : IsPathConnected (locus S) := by
  have hu : u∈S := (members u).mp (by simp)
  refine ⟨centre u,show atom (centre u)∈S by rwa [atom_centre],?_⟩
  intro x hx
  have hx' : atom x∈S := hx
  have hpath := walk_joined S L u (fun v hv => (members v).mp hv) ok (atom x) ((members _).mpr hx')
  exact hpath.trans (joined_to_cell hx' hx' (self_subcell (atom x))).symm

end RauzyN4.R148CubicalAtomPaths

