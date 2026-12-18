import RBWordLanguage
import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact

open Topology Set Filter
namespace RationalBase

def WindowHull {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A) : Set (I→A) :=
  { y | ∀ (k : Nat) (a : I), ∃ b : Nat,∀ j : Fin k,y (a+(j.val:I))=x (b+j.val) }

def finiteWindows (I : Type*) [AddCommMonoidWithOne I] : Prop :=
  ∀ S : Finset I,∃ (a : I) (k : Nat),∀ i∈S,∃ j : Fin k,i=a+(j.val:I)

theorem finiteWindows_nat : finiteWindows Nat := by
  classical
  intro S
  let k := (S.sup id)+1
  refine ⟨0,k,fun i hi=>?_⟩
  have h : i≤S.sup id := Finset.le_sup (f:=id) hi
  exact ⟨⟨i,by unfold k; omega⟩,by simp⟩

theorem finiteWindows_int : finiteWindows Int := by
  classical
  intro S
  let N := S.sup Int.natAbs
  refine ⟨-(N:Int),2*N+1,fun i hi=>?_⟩
  have h : i.natAbs≤N := Finset.le_sup (f:=Int.natAbs) hi
  let j := (i+(N:Int)).toNat
  have hj : 0≤i+(N:Int) := by omega
  have he : (j:Int)=i+(N:Int) := Int.toNat_of_nonneg hj
  exact ⟨⟨j,by omega⟩,by change _=-(N:Int)+(j:Int); omega⟩

theorem isClosed_windowHull {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] [DiscreteTopology A] (x : Nat→A) :
    IsClosed (WindowHull (I:=I) x) := by
  classical
  rw [←isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  change ¬ (∀ (k : Nat) (a : I),∃ b : Nat,∀ j : Fin k,y (a+(j.val:I))=x (b+j.val)) at hy
  push_neg at hy
  obtain ⟨k,a,hy⟩ := hy
  let U := (Finset.univ : Finset (Fin k)).image (fun j => a+(j.val:I))
  refine ⟨SymbolicDynamics.FullShift.cylinder U y, ?_, SymbolicDynamics.FullShift.isOpen_cylinder U y,?_⟩
  · intro z hz hz'
    obtain ⟨b,hb⟩ := hz' k a
    obtain ⟨j,hj⟩ := hy b
    exact hj ((hz _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).symm.trans (hb j))
  · exact fun _ _=>rfl

theorem windowHull_shift {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A)
    (v : I) (y : WindowHull (I:=I) x) :
    (fun a : I => y.val (v+a)) ∈ WindowHull (I:=I) x := by
  intro k a
  exact (by simpa only [add_assoc] using y.property k (v+a))

def hullStep {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A) :
    WindowHull (I:=I) x→WindowHull (I:=I) x :=
  fun y=>⟨fun a=>y.val (1+a),windowHull_shift x 1 y⟩

theorem hullStep_iterate {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A) (j : Nat)
    (y : WindowHull (I:=I) x) (a : I) :
    ((hullStep x)^[j] y).val a=y.val (a+(j:I)) := by
  induction j generalizing y a with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih]
    change y.val (1+(a+(j:I)))=y.val (a+((j+1:Nat):I))
    rw [Nat.cast_succ]
    congr 1
    ac_rfl

theorem hullStep_continuous {A I : Type*} [AddCommMonoidWithOne I] [TopologicalSpace A]
    (x : Nat→A) : Continuous (@hullStep A I _ x) := by
  have h : Continuous (fun (y : WindowHull (I:=I) x) (a : I) => y.val (1+a)) :=
    continuous_pi (fun a => (continuous_apply (1+a)).comp continuous_subtype_val)
  exact h.subtype_mk _

theorem windowHull_nat_nonempty {A : Type*} (x : Nat→A) : Nonempty (WindowHull (I:=Nat) x) :=
  ⟨⟨x,fun _ a=>⟨a,fun _=>rfl⟩⟩⟩

theorem windowHull_int_nonempty {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [CompactSpace A] (x : Nat→A) : Nonempty (WindowHull (I:=Int) x) := by
  classical
  let v (n : Nat) (j : Int) : A := x ((n:Int)+j).toNat
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_mapClusterPt (u:=v) (f:=atTop) (by simp)
  refine ⟨⟨y,fun k a=>?_⟩⟩
  let U := (Finset.univ : Finset (Fin k)).image (fun j=>a+(j.val:Int))
  have hu : SymbolicDynamics.FullShift.cylinder U y ∈ 𝓝 y :=
    (SymbolicDynamics.FullShift.isOpen_cylinder U y).mem_nhds (fun _ _=>rfl)
  have hf : ∃ᶠ n in atTop, v n ∈ SymbolicDynamics.FullShift.cylinder U y :=
    (mapClusterPt_iff_frequently.mp hy) _ hu
  have he : ∀ᶠ n : Nat in atTop, a.natAbs≤n := eventually_ge_atTop _
  obtain ⟨n,hn,ha⟩ := (hf.and_eventually he).exists
  refine ⟨((n:Int)+a).toNat,fun j=>?_⟩
  have hn' := hn _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  change x ((n:Int)+(a+(j.val:Int))).toNat=y (a+(j.val:Int)) at hn'
  have E : ((n:Int)+(a+(j.val:Int))).toNat=((n:Int)+a).toNat+j.val := by omega
  rw [E] at hn'
  exact hn'.symm

theorem windowHull_capture_cylinder {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] (x : Nat→A) {V : Set (WindowHull (I:=I) x)}
    (hV : IsOpen V) (z : WindowHull (I:=I) x) (hz : z∈V) :
    ∃ S : Finset I, (Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder S z.val)⊆V := by
  classical
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  have hz' : z.val∈U := hz
  obtain ⟨S,K,hK,hsub⟩ := isOpen_pi_iff.mp hU z.val hz'
  exact ⟨S,fun y hy=>hsub (fun i hi=> (hy i hi).symm ▸ (hK i hi).2)⟩

theorem windowHull_minimal {A I : Type*} [AddCommMonoidWithOne I] (hI : finiteWindows I)
    [TopologicalSpace A] (x : Nat→A)
    (recurrent : ∀ (k : Nat) (w : Fin k→A), (∃ b, occursAtNat x w b) →
      ∃ L : Nat,∀ b : Nat,∃ j<L, occursAtNat x w (b+j))
    (y : WindowHull (I:=I) x) :
    DenseRange (fun j : Nat => (hullStep x)^[j] y) := by
  rw [DenseRange,dense_iff_inter_open]
  intro V hV
  rintro ⟨z,hz⟩
  obtain ⟨S,hS⟩ := windowHull_capture_cylinder x hV z hz
  obtain ⟨a,k,hcover⟩ := hI S
  let w : Fin k→A := fun j=>z.val (a+(j.val:I))
  obtain ⟨b,hb⟩ := z.property k a
  obtain ⟨L,hL⟩ := recurrent k w ⟨b,fun j=>(hb j).symm⟩
  obtain ⟨b',hb'⟩ := y.property (L+k) a
  obtain ⟨d,hd,hw⟩ := hL b'
  let Y := (hullStep x)^[d] y
  have hc : Y ∈ Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder S z.val := by
    intro i hi
    obtain ⟨j,rfl⟩ := hcover i hi
    let u : Fin (L+k) := ⟨d+j.val,by have := j.isLt; omega⟩
    have equality : (a+(j.val:I))+(d:I)=a+(u.val:I) := by
      change _=a+((d+j.val:Nat):I)
      rw [Nat.cast_add]
      ac_rfl
    change Y.val (a+(j.val:I))=z.val (a+(j.val:I))
    rw [show Y.val (a+(j.val:I))=y.val ((a+(j.val:I))+(d:I)) from hullStep_iterate x d y _,
      equality,hb' u]
    simpa only [u,Nat.add_assoc] using hw j
  exact ⟨Y,hS hc,mem_range_self d⟩

#print axioms windowHull_minimal
#print axioms windowHull_int_nonempty
end RationalBase
