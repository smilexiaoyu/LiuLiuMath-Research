import RauzyN4.UniformCirclePaths
import RauzyN4.CanonicalRimStandard
import Mathlib.Topology.Instances.AddCircle.Defs

/-! A literal free-boundary witness in the raw benchmark disk. Every generating
identification lies in a fixed compact support, and the midpoint of the first
unpaired boundary arc is outside that support, for ALL positive n. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.PositiveBoundarySupport
open CanonicalRim UniformCirclePaths
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def point (D : ℝ) : C(ℝ,Disk) :=
  ⟨fun u => Complex.ClosedUnitDisc.bdyPtOfReal (u/D),by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.div_const D))⟩

theorem point_inj_window (D : ℝ) (hD : 0<D) (lo a b : ℝ)
    (ha : lo ≤ a ∧ a < lo+D) (hb : lo ≤ b ∧ b < lo+D)
    (he : point D a = point D b) : a=b := by
  have hcircle : Real.fourierChar (a/D) = Real.fourierChar (b/D) :=
    Circle.ext (congrArg (fun z : Disk => (z:ℂ)) he)
  have heq : ((a/D:ℝ):AddCircle (1:ℝ)) = ((b/D:ℝ):AddCircle (1:ℝ)) := by
    apply circleCoordinate.injective
    simpa only [coordinate_real] using hcircle
  have ha' : a/D ∈ Ico (lo/D) (lo/D+1) := by
    constructor
    · exact (div_le_div_iff_of_pos_right hD).mpr ha.1
    · rw [← div_self (ne_of_gt hD),← add_div]
      exact (div_lt_div_iff_of_pos_right hD).mpr ha.2
  have hb' : b/D ∈ Ico (lo/D) (lo/D+1) := by
    constructor
    · exact (div_le_div_iff_of_pos_right hD).mpr hb.1
    · rw [← div_self (ne_of_gt hD),← add_div]
      exact (div_lt_div_iff_of_pos_right hD).mpr hb.2
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha' hb').mp heq
  exact (div_left_inj' (ne_of_gt hD)).mp h

def size (L n : ℕ) : ℝ := (L:ℝ)+3*(n:ℝ)
theorem size_pos (L n : ℕ) (hn : 0<n) : 0<size L n := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  dsimp [size]
  positivity

def headArc (L n : ℕ) : C(Icc (0:ℝ) (L:ℝ),Disk) :=
  (point (size L n)).comp ⟨Subtype.val,continuous_subtype_val⟩
def leftArc (L n : ℕ) : C(Fin n × unitInterval,Disk) :=
  (point (size L n)).comp ⟨fun a => -(3*(a.1:ℝ)+(a.2:ℝ)),by
    have hi : Continuous (fun i : Fin n => (i:ℝ)) := continuous_of_discreteTopology
    exact ((continuous_const.mul (hi.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)).neg⟩
def rightArc (L n : ℕ) : C(Fin n × unitInterval,Disk) :=
  (point (size L n)).comp ⟨fun a => -(3*(a.1:ℝ)+3-(a.2:ℝ)),by
    have hi : Continuous (fun i : Fin n => (i:ℝ)) := continuous_of_discreteTopology
    exact (((continuous_const.mul (hi.comp continuous_fst)).add continuous_const).sub
      (continuous_subtype_val.comp continuous_snd)).neg⟩

def support (L n : ℕ) : Set Disk := range (headArc L n) ∪ range (leftArc L n) ∪ range (rightArc L n)
theorem support_closed (L n : ℕ) : IsClosed (support L n) :=
  (((isCompact_range (headArc L n).continuous).union
    (isCompact_range (leftArc L n).continuous)).union (isCompact_range (rightArc L n).continuous)).isClosed
def witness (L n : ℕ) : Disk := point (size L n) (-3/2)
theorem witness_on_circle (L n : ℕ) : ‖(witness L n:ℂ)‖=1 := Circle.norm_coe _

theorem witness_not_head (L n : ℕ) (hn : 0<n) : witness L n ∉ range (headArc L n) := by
  rintro ⟨u,hu⟩
  have hnn : (1:ℝ)≤n := by exact_mod_cast hn
  have hD := size_pos L n hn
  have he := point_inj_window (size L n) hD (-3/2) u.val (-3/2)
    ⟨by linarith [u.property.1],by dsimp [size];linarith [u.property.2]⟩
    ⟨le_rfl,by linarith⟩ hu
  linarith [u.property.1]

theorem witness_not_left (L n : ℕ) (hn : 0<n) : witness L n ∉ range (leftArc L n) := by
  rintro ⟨⟨i,t⟩,he⟩
  have hD := size_pos L n hn
  have hnn : (1:ℝ)≤n := by exact_mod_cast hn
  have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
  have hin : (i:ℝ)+1≤n := by exact_mod_cast i.isLt
  by_cases h : i.val=0
  · have hz : (i:ℝ)=0 := by exact_mod_cast h
    have heq := point_inj_window (size L n) hD (-3/2) (-(3*(i:ℝ)+(t:ℝ))) (-3/2)
      ⟨by rw [hz];linarith [t.property.2],by dsimp [size];rw [hz];linarith [t.property.1,(show (0:ℝ)≤L from Nat.cast_nonneg L)]⟩
      ⟨le_rfl,by linarith⟩ he
    rw [hz] at heq
    linarith [t.property.2]
  · have hip : (1:ℝ)≤(i:ℝ) := by
      have hiNat : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr h
      exact_mod_cast hiNat
    have heq := point_inj_window (size L n) hD (-(size L n)) (-(3*(i:ℝ)+(t:ℝ))) (-3/2)
      ⟨by dsimp [size];linarith [t.property.2,(show (0:ℝ)≤L from Nat.cast_nonneg L)],by linarith [t.property.1]⟩
      ⟨by dsimp [size];linarith [(show (0:ℝ)≤L from Nat.cast_nonneg L)],by linarith⟩ he
    linarith [t.property.1]

theorem witness_not_right (L n : ℕ) (hn : 0<n) : witness L n ∉ range (rightArc L n) := by
  rintro ⟨⟨i,t⟩,he⟩
  have hD := size_pos L n hn
  have hnn : (1:ℝ)≤n := by exact_mod_cast hn
  have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
  have hin : (i:ℝ)+1≤n := by exact_mod_cast i.isLt
  have heq := point_inj_window (size L n) hD (-(size L n)) (-(3*(i:ℝ)+3-(t:ℝ))) (-3/2)
    ⟨by dsimp [size];linarith [t.property.1,(show (0:ℝ)≤L from Nat.cast_nonneg L)],by linarith [t.property.2]⟩
    ⟨by dsimp [size];linarith [(show (0:ℝ)≤L from Nat.cast_nonneg L)],by linarith⟩ he
  linarith [t.property.2]

theorem witness_outside_support (L n : ℕ) (hn : 0<n) : witness L n ∉ support L n := by
  rintro ((h|h)|h)
  · exact witness_not_head L n hn h
  · exact witness_not_left L n hn h
  · exact witness_not_right L n hn h

theorem orientable_support (p n : ℕ) :
    ∀ x y, OrientableRel p n x y → x ∈ support (4*p) n ∧ y ∈ support (4*p) n := by
  intro x y h
  have hs : size (4*p) n=4*(p:ℝ)+3*(n:ℝ) := by simp [size]
  cases h with
  | a t i =>
    have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
    have hin : (i:ℝ)+1≤p := by exact_mod_cast i.isLt
    constructor
    · exact Or.inl (Or.inl ⟨⟨4*(i:ℝ)+(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
    · exact Or.inl (Or.inl ⟨⟨4*(i:ℝ)+3-(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
  | b t i =>
    have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
    have hin : (i:ℝ)+1≤p := by exact_mod_cast i.isLt
    constructor
    · exact Or.inl (Or.inl ⟨⟨4*(i:ℝ)+1+(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
    · exact Or.inl (Or.inl ⟨⟨4*(i:ℝ)+4-(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
  | c t i =>
    exact ⟨Or.inl (Or.inr ⟨(i,t),by simp [leftArc,point,hs]⟩),
      Or.inr ⟨(i,t),by simp [rightArc,point,hs]⟩⟩

theorem nonorientable_support (p n : ℕ) :
    ∀ x y, NonOrientableRel p n x y → x ∈ support (2*p) n ∧ y ∈ support (2*p) n := by
  intro x y h
  have hs : size (2*p) n=2*(p:ℝ)+3*(n:ℝ) := by simp [size]
  cases h with
  | a t i =>
    have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
    have hin : (i:ℝ)+1≤p := by exact_mod_cast i.isLt
    constructor
    · exact Or.inl (Or.inl ⟨⟨2*(i:ℝ)+(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
    · exact Or.inl (Or.inl ⟨⟨2*(i:ℝ)+1+(t:ℝ),by constructor <;> push_cast <;> linarith [t.property.1,t.property.2]⟩,by simp [headArc,point,hs]⟩)
  | c t i =>
    exact ⟨Or.inl (Or.inr ⟨(i,t),by simp [leftArc,point,hs]⟩),
      Or.inr ⟨(i,t),by simp [rightArc,point,hs]⟩⟩

end RauzyN4.PositiveBoundarySupport
